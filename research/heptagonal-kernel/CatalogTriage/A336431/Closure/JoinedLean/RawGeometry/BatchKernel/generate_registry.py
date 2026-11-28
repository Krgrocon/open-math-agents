"""Bind the 500 windows of the physical schedule to verified aperture tapes."""
from hashlib import sha256
import json
from pathlib import Path
import struct

root = Path(__file__).resolve().parent
raw = root.parent
lean = 'CatalogTriage.A336431.Closure.JoinedLean.RawGeometry'
namespace = 'HeptagonalBatch.Registry'
group_size = 10


def put(name, lines):
    path = root.joinpath(*name.split('.')).with_suffix('.lean')
    path.parent.mkdir(exist_ok=True, parents=True)
    data = ('\n'.join(lines)+'\n').encode('utf8')
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def tape_intervals(row):
    data = (raw.parent/row['tape']).read_bytes()
    assert sha256(data).hexdigest() == row['sha256']
    magic, low, high = struct.unpack_from('<4sII', data)
    assert magic == b'DEP1' and [low, high] == row['band']
    pos = 12
    layers = []
    for level in (1, 2):
        start = 0
        intervals = []
        while start < 327680000:
            stop, count = struct.unpack_from('<II', data, pos)
            pos += 8+level*count
            assert start < stop <= 327680000 and pos <= len(data)
            if count == 0:
                intervals.append((start, stop))
            start = stop
        layers.append(intervals)
    assert pos == len(data)
    return layers


def words(intervals):
    result = []
    for first in range(0, len(intervals), 12):
        chunk = intervals[first:first+12]
        word = sum((lo | (hi << 29)) << (58*i) for i,(lo,hi) in enumerate(chunk))
        decoded = [((word >> (58*i)) % 2**29, (word >> (58*i+29)) % 2**29)
                   for i in range(len(chunk))]
        assert decoded == chunk
        result.append(f'({len(chunk)},0x{word:x})')
    return '['+',\n  '.join(result)+']'


def intro(imports):
    return [*['import '+imp for imp in imports], '', 'namespace '+namespace,
            'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0','']


def certificate_line(index, label):
    r=f'window{index:03}'
    c='HeptagonalRawGeometry.Banks.'+label
    return [f'private theorem checked{index:03} : Backed {r} :=',
            f'  ⟨{c}.cert, {c}.cert_valid, rfl, rfl, by decide +kernel, by decide +kernel⟩']


def assemble(names, conclusion):
    return ['  exact '+''.join('backed_cons '+n+' (' for n in names)+conclusion+')'*len(names)]


def main():
    plan=json.loads((raw/'upper-plan.json').read_bytes())
    records=plan['banks']
    assert len(records)==500 and {tuple(t) for c in plan['pieces'] for t in c['tables']}=={tuple(r['band']) for r in records}
    receipt=json.loads((raw/'verified-linux-banks.json').read_bytes())
    accepted={r['module']:r['source_sha256'] for r in receipt['proofs']}
    assert receipt['conclusion']=='success' and receipt['normalized_tables']==505
    groups=[]
    for first in range(0,len(records),group_size):
        group=f'{first//group_size:02}'
        data_mod='RegistryBlocks.D'+group
        proof_mod='RegistryChecks.P'+group
        members=records[first:first+group_size]
        names=[r['name'] for r in members]
        data=intro([lean+'.BatchKernel.RegistryCodec'])
        proofs=intro([lean+'.BatchKernel.RegistryMatch',lean+'.BatchKernel.'+data_mod,
                      *[lean+'.Banks.'+name for name in names]])
        windows=[]
        for index, row in enumerate(members, first):
            assert sha256((raw/'Banks'/(row['name']+'.lean')).read_bytes()).hexdigest()==accepted[row['name']]
            z,o=tape_intervals(row)
            low,high=row['band']
            window=f'window{index:03}'
            windows.append(window)
            data += [f'def {window} : Radial := ⟨{low},{high},', '  arcs '+words(z)+',',
                     '  arcs '+words(o)+'⟩', '']
            proofs += certificate_line(index,row['name'])
        group_name='group'+group
        data += [f'def {group_name} : List Radial := ['+','.join(windows)+']','end '+namespace]
        proofs += [f'theorem checkedGroup{group} : ∀ r ∈ {group_name}, Backed r := by',
                   *assemble([f'checked{i:03}' for i in range(first,first+len(members))],'by simp'),
                   'end '+namespace, f'#print axioms {namespace}.checkedGroup{group}']
        put(data_mod,data)
        put(proof_mod,proofs)
        groups.append(group)
    names=['group'+g for g in groups]
    data=intro([lean+'.BatchKernel.RegistryBlocks.D'+g for g in groups])
    data += ['def groups : List (List Radial) := ['+','.join(names)+']',
             'def table : List Radial := groups.flatten',
             'def bank (i : Nat) : Radial := table[i]?.getD window000',
             'theorem table_size : table.length = 500 := by decide +kernel',
             'theorem bank_default {i : Nat} (hi : 500 ≤ i) : bank i = bank 0 := by',
             '  have outside : table.length ≤ i := by simpa only [table_size] using hi',
             '  rw [bank, List.getElem?_eq_none outside]','  rfl',
             'end '+namespace, '#print axioms '+namespace+'.bank_default']
    put('RegistryData',data)
    aggregate=intro([lean+'.BatchKernel.RegistryData',lean+'.BatchKernel.RegistryMatch'])
    aggregate += ['theorem from_groups',
                  *[f'    (h{g} : ∀ r ∈ group{g}, Backed r)' for g in groups],
                  '    (i : Nat) : Backed (bank i) := by',
                  '  have groupProof : ∀ g ∈ groups, ∀ r ∈ g, Backed r := by',
                  '    intro g hg', '    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hg',
                  '    rcases hg with '+' | '.join('rfl' for _ in names),
                  *['    · exact h'+g for g in groups],
                  '  have whole : ∀ r ∈ table, Backed r := by',
                  '    intro r hr','    obtain ⟨g,hg,inside⟩ := List.mem_flatten.mp hr',
                  '    exact groupProof g hg r inside',
                  '  unfold bank','  cases e : table[i]? with',
                  '  | none => exact whole window000 (by exact List.mem_of_getElem? (i:=0) (by rfl))',
                  '  | some r => exact whole r (List.mem_of_getElem? e)',
                  'end '+namespace,'#print axioms '+namespace+'.from_groups']
    put('RegistryAggregate',aggregate)
    proof=intro([lean+'.BatchKernel.RegistryAggregate',
                 *[lean+'.BatchKernel.RegistryChecks.P'+g for g in groups]])
    proof += ['theorem bank_backed (i : Nat) : Backed (bank i) :=',
              '  from_groups '+' '.join('checkedGroup'+g for g in groups)+' i',
              'end '+namespace,'#print axioms '+namespace+'.bank_backed']
    put('RegistryBacked',proof)
    put('Registry',intro([lean+'.BatchKernel.RegistryBacked',lean+'.BatchKernel.Sound',lean+'.WindowTransfer'])+
        ['theorem valid (i : Nat) : (bank i).window.Valid := by',
         '  obtain ⟨c,ok,lo,hi,zeros,ones⟩ := bank_backed i',
         '  exact c.transfer ok lo hi zeros ones',
         'end '+namespace,'#print axioms '+namespace+'.valid'])
    print('Generated 500 windows in 50 groups. Checked all tape and certified source hashes.',flush=True)


if __name__=='__main__':
    main()
