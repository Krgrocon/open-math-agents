"""Translate one independently replayed depth certificate into pinned Lean."""
from pathlib import Path
import struct
import sys

from coverage_probe import MASTER, arc_rows, certified_sides, replay


def write_if_changed(path, content):
    path=Path(path)
    raw=content.encode('utf-8')
    if not path.exists() or path.read_bytes().replace(b'\r\n',b'\n')!=raw:
        path.write_bytes(raw)


def words(data):
    words = []
    for offset in range(0, len(data), 48):
        block = data[offset:offset+48]
        words.append(f'({len(block)},0x{int.from_bytes(block,"little"):x})')
    return '['+','.join(words)+']'


def main(src, dst, write_geometry=True):
    data = Path(src).read_bytes()
    gaps = replay(data)
    _, lo, hi = struct.unpack_from('<4sII', data)
    text = [
        'import CatalogTriage.A336431.Closure.JoinedLean.DepthTape',
        '', f'namespace HeptagonalAnnulus.Joined.Depth.Band{lo}_{hi}', '',
        'private def octets : ℕ → ℕ → List ℕ',
        '  | 0, _ => []', '  | n+1, h => h%256 :: octets n (h/256)',
        'private def pairs : List ℕ → List (ℕ×ℕ)',
        '  | a::b::rest => (a,b)::pairs rest', '  | _ => []',
        'private def unpack (two : Bool) (words : List (ℕ×ℕ)) : List (ℕ×ℕ) :=',
        '  let bytes := words.flatMap (fun h => octets h.1 h.2)',
        '  if two then pairs bytes else bytes.map (fun i => (i,0))', '',
        'def sides : Array Side := #[']
    text.append(',\n'.join(f'  ⟨{d},{a},{b}⟩' for d,a,b in arc_rows(lo,hi)))
    text.append(']')
    pos = 12
    for k in (1,2):
        name = 'oneTape' if k == 1 else 'twoTape'
        flag = 'false' if k == 1 else 'true'
        allPieces = []
        x = 0
        while x < MASTER:
            end, count = struct.unpack_from('<II',data,pos)
            pos += 8
            if count:
                allPieces.append(f'  .covered {end} (unpack {flag} '+words(data[pos:pos+count*k])+')')
                pos += count*k
            else:
                allPieces.append(f'  .hole {end}')
            x = end
        blocks=[]
        for n in range(0,len(allPieces),80):
            decl = name+f'_{n//80}'
            text.extend(['',f'private def {decl} : List Piece := [',',\n'.join(allPieces[n:n+80]),']'])
            blocks.append(decl)
        text.extend(['',f'def {name} : List Piece := ['+', '.join(blocks)+'].flatten',
                     '', 'set_option maxRecDepth 100000 in',
                     'set_option maxHeartbeats 0 in',
                     f'theorem {name}_checked : bandCheck {flag} sides {MASTER} 0 {name}=true := by',
                     '  decide +kernel', f'#print axioms {name}_checked'])
    assert pos==len(data)
    text.extend(['#print axioms bandCheck_sound', f'end HeptagonalAnnulus.Joined.Depth.Band{lo}_{hi}'])
    write_if_changed(dst,'\n'.join(text)+'\n')
    stem=Path(dst).stem
    here=Path(__file__).resolve().parent
    try:
        module='.'.join(Path(dst).resolve().relative_to(here).with_suffix('').parts)
    except ValueError:
        module=stem
    extras=[
        f'import CatalogTriage.A336431.Closure.JoinedLean.{module}',
        'import CatalogTriage.A336431.Closure.JoinedLean.Geometry','',
        f'namespace HeptagonalAnnulus.Joined.Depth.Band{lo}_{hi}','',
        'def rows : Array SideCertificate := #[', ',\n'.join(
            f'  ⟨{e},{f},{r},{str(neg).lower()}⟩' for e,f,r,neg,_ in certified_sides(lo,hi)),']',
        f'private theorem rows_checked : rows.all (SideCertificate.checks {lo} {hi} 18 4)=true := by',
        '  decide +kernel', '',
        'deriving instance DecidableEq for Side', '',
        f'private theorem sides_eq : sides=rows.map (SideCertificate.side {lo}) := by decide +kernel','',
        'theorem bank_sound {n a b : ℕ} (s : ℕ) (hs : s=2^a*5^b)',
        f'    (lo : 5*((s:ℤ)*{lo})^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*((s:ℤ)*{hi})^2) :',
        f'    BankSound n ((s:ℤ)*{MASTER}) (fun z=>HoleAt s z 0 oneTape) (fun z=>HoleAt s z 0 twoTape) := by',
        '  have hs0 : 0<(s:ℤ) := by rw [hs]; positivity',
        '  apply bank_of_depth hs0 sides oneTape twoTape _ oneTape_checked twoTape_checked',
        '  rw [sides_eq]',
        f'  have hM : period 18 4={MASTER} := by decide',
        '  simpa only [hM] using certified_sides rows rows_checked s hs lo hi',
        '#print axioms bank_sound']
    if not gaps[0]:
        extras.extend(['', 'theorem all_scales {n a b : ℕ} (s : ℕ) (hs : s=2^a*5^b)',
            f'    (lo : 5*((s:ℤ)*{lo})^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*((s:ℤ)*{hi})^2) :',
            '    TwoPractical n := by', '  have HB := bank_sound s hs lo hi',
            f'  have hm : (s:ℤ)*{MASTER}=period (a+18) (b+4) := by',
            f'    rw [hs,←(show period 18 4={MASTER} by decide)]',
            '    exact smooth_master_period a b 18 4',
            '  rw [hm] at HB', '  apply HB.two_of_no_holes',
            '  intro z', '  change ¬False', '  exact id',
            '#print axioms all_scales'])
    extras.append(f'end HeptagonalAnnulus.Joined.Depth.Band{lo}_{hi}')
    content='\n'.join(extras)+'\n'
    if write_geometry:
        write_if_changed(Path(dst).with_name(stem+'Geometry.lean'),content)
    return content


if __name__=='__main__':
    main(*sys.argv[1:])
