"""Reconstruct the frozen registry and replay its Init-only Lean dependency graph."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic
from zipfile import ZIP_DEFLATED, ZipFile

HERE = Path(__file__).resolve().parent
RAW = HERE.parents[1]
WORK = RAW.parents[4]
RAW_MODULE = 'CatalogTriage.A336431.Closure.JoinedLean.RawGeometry'
BATCH = RAW_MODULE + '.BatchKernel'
ROOT_MODULE = BATCH + '.RegistryBacked'
PARENT = 'c108905904d8404a46fdb4b9f3138ad696b148be'
RELEASE = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
GEOMETRY = '97572fa257e818866a54b28c52e3cd4e8a259a8e67c951e72af45e8a982e1cb2'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
OUT = HERE / 'out'


def digest(blob):
    return sha256(blob).hexdigest()


def put(path, blob):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.is_file() or path.read_bytes() != blob:
        path.write_bytes(blob)


def jsonify(data):
    return (json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n').encode()


def source(name):
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', name):
        raise ValueError(name)
    return WORK.joinpath(*name.split('.')).with_suffix('.lean')


def modulespec(name):
    blob = source(name).read_bytes()
    code = blob.decode('utf-8-sig')
    imports = [m for row in re.findall(r'^import\s+([^\r\n]+)', code, re.M)
               for m in row.split() if m != 'Init']
    assert all(m.startswith('CatalogTriage.A336431.') for m in imports), (name, imports)
    return dict(source=digest(blob), imports=imports,
                audits=re.findall(r'^#print axioms\s+([\w.]+)', code, re.M))


def closure():
    result = {}
    def visit(name):
        if name in result:
            return
        spec = modulespec(name)
        for imp in spec['imports']:
            visit(imp)
        result[name] = spec
    visit(ROOT_MODULE)
    return result


def axioms(log, expected):
    if re.search(r'\bsorryAx\b|declaration uses [\x27\x22]sorry|error:', log):
        raise ValueError(log[-3000:])
    found = {}
    for name, vals, empty in re.findall(
            r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))", log):
        items = [] if empty else [x.strip() for x in vals.split(',') if x.strip()]
        if name in found or not set(items) <= ALLOWED:
            raise ValueError((name, items))
        found[name] = items
    if set(found) != set(expected):
        raise ValueError(('axiom audit mismatch', expected, found, log[-900:]))
    return found


def graph_banks(freeze, shard):
    groups = freeze['shards'][shard]
    return [RAW_MODULE+'.Banks.'+bank for g in groups for bank in freeze['groups'][g]]


def graph_checks(freeze, shard):
    return [BATCH+'.'+block+f'{g:02d}' for g in freeze['shards'][shard]
            for block in ('RegistryBlocks.D','RegistryChecks.P')]


def verify_specs(freeze):
    specs = closure()
    assert specs == freeze['modules'] and ROOT_MODULE in specs
    assert freeze['geometry']['fingerprint'] == GEOMETRY
    assert len(freeze['geometry']['sources']) == 107
    for name, expected in freeze['geometry']['sources'].items():
        assert digest((RAW/'BatchKernel'/name).read_bytes())==expected, name
    assert specs[ROOT_MODULE]['audits'] == ['HeptagonalBatch.Registry.bank_backed']
    assert len(freeze['groups'])==50 and len({b for g in freeze['groups'] for b in g})==500
    assert sorted(g for arr in freeze['shards'] for g in arr)==list(range(50))
    return specs


def prepare_files(freeze):
    for path, expected in freeze['reconstructors'].items():
        assert digest((WORK/path).read_bytes())==expected, path
    for path, expected in freeze['fixed_sources'].items():
        assert digest((WORK/path).read_bytes())==expected, path
    assert digest((HERE/'registry-inputs.zip').read_bytes())==freeze['inputs_zip_sha256']
    with ZipFile(HERE/'registry-inputs.zip') as z:
        assert set(z.namelist())==set(freeze['inputs'])
        for name, expected in freeze['inputs'].items():
            data=z.read(name)
            assert digest(data)==expected
            put(RAW/name, data)
    sys.path.insert(0,str(RAW))
    from linux_banks import prepare
    manifest=json.loads((RAW/'bank-manifest.json').read_bytes())
    assert len(manifest)==505
    native=RAW/'bank_arcs'
    subprocess.run(['cc','-O2','-std=c11',str(RAW.parent.parent/'bank_arcs.c'),'-o',native],check=True)
    prepare(manifest,native)
    used=json.loads((RAW/'upper-plan.json').read_bytes())['banks']
    for row in used:
        blob=(RAW/'Reconstructed'/(row['name']+'.packed')).read_bytes()
        assert digest(blob)==row['sha256']
        dest=(RAW.parent/row['tape']).resolve()
        assert dest.is_relative_to(RAW.parent) and dest.suffix=='.packed'
        put(dest,blob)
    subprocess.run([sys.executable, str(RAW/'BatchKernel/generate_registry.py')], check=True)
    verify_specs(freeze)
    put(OUT/'reconstruction.json',jsonify({'signed_parent':PARENT,'geometry':GEOMETRY,
          'reconstructed':{r['name']:{'tape':r['tape_sha256'],'source':r['source_sha256']} for r in manifest}}))
    print('Reconstructed 505 signed bank sources and tapes; exactly 500 appear in the frozen registry.', flush=True)


def tc_version():
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    assert re.search(r'\bversion 4\.33\.1\b',version) and 'linux' in version.lower(),version
    return version


def compile_module(name, freeze, prior, version):
    spec=freeze['modules'][name]
    assert modulespec(name)==spec
    src=source(name)
    obj=src.with_suffix('.olean')
    deps={m:prior[m]['object'] for m in spec['imports']}
    assert all(digest(source(m).with_suffix('.olean').read_bytes())==h for m,h in deps.items())
    cmd=['lean','-j1','-s','65536','-R',str(WORK),'-o',str(obj),str(src)]
    start=monotonic()
    env={**os.environ,'LEAN_PATH':str(WORK)}
    result=subprocess.run(cmd,cwd=WORK,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          encoding='utf-8',timeout=3600)
    if result.returncode or not obj.is_file():
        raise RuntimeError(f'{name}: {result.stdout[-3500:]}')
    verified=axioms(result.stdout,spec['audits'])
    return dict(source=spec['source'],object=digest(obj.read_bytes()),imports=deps,axioms=verified,
                seconds=round(monotonic()-start,2),version=version)


def write_pack(path,freeze,records,with_sources=False):
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix('.tmp')
    with ZipFile(tmp,'w',compression=ZIP_DEFLATED,compresslevel=2) as z:
        z.writestr('bundle.json',jsonify(dict(schema=1,release=RELEASE,records=records)))
        for name,row in sorted(records.items()):
            obj=source(name).with_suffix('.olean')
            assert digest(obj.read_bytes())==row['object']
            z.write(obj,obj.relative_to(WORK).as_posix())
        if with_sources:
            for name,spec in sorted(freeze['modules'].items()):
                src=source(name)
                assert digest(src.read_bytes())==spec['source']
                z.write(src,src.relative_to(WORK).as_posix())
    tmp.replace(path)
    print(path.name,len(records),'objects',path.stat().st_size,'bytes',flush=True)


def restore(path,freeze,prior,expected,version,with_sources=False,partial=False):
    with ZipFile(path) as z:
        data=json.loads(z.read('bundle.json'))
        assert data['schema']==1 and data['release']==RELEASE
        rec=data['records']
        assert set(rec)<=set(expected) if partial else set(rec)==set(expected)
        files={'bundle.json'}
        if with_sources:
            for name,spec in freeze['modules'].items():
                p=source(name); key=p.relative_to(WORK).as_posix(); files.add(key)
                blob=z.read(key); assert digest(blob)==spec['source'],name
                put(p,blob)
        for name in expected:
            if name not in rec: continue
            row=rec[name]; spec=freeze['modules'][name]
            assert row['version']==version and row['source']==spec['source'] and modulespec(name)==spec
            assert row['imports']=={m:prior[m]['object'] for m in spec['imports']}, name
            assert set(row['axioms'])==set(spec['audits']) and all(set(a)<=ALLOWED for a in row['axioms'].values())
            p=source(name).with_suffix('.olean'); key=p.relative_to(WORK).as_posix(); files.add(key)
            obj=z.read(key); assert digest(obj)==row['object'],name
            put(p,obj); prior[name]=row
        assert len(z.namelist())==len(files) and set(z.namelist())==files


def frozen():
    f=json.loads((HERE/'registry-freeze.json').read_bytes())
    assert f['parent']==PARENT and f['release']==RELEASE
    return f


def parallel_batches(jobs, workers, fn, rows, on_finish):
    errors=[]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        work={pool.submit(fn,ls):ls for ls in jobs}
        for future in as_completed(work):
            try:
                result=future.result()
                rows.update(result)
                print('accepted',work[future][-1],flush=True)
            except Exception as err:
                errors.append(f'{work[future]}: {err}')
                print(errors[-1],flush=True)
    on_finish()
    if errors:
        raise RuntimeError('\n'.join(errors))


def run(mode,shard,workers):
    f=frozen(); version=tc_version(); prior={}; base=f['base']; final=f['final']
    if mode=='prepare':
        prepare_files(f)
        for name in base:
            prior[name]=compile_module(name,f,prior,version)
        write_pack(OUT/'prepared.zip',f,prior,True)
        return
    restore(OUT/'prepared.zip',f,prior,base,version,True)
    verify_specs(f)
    if mode=='banks':
        names=graph_banks(f,shard); rows={}
        old=OUT/f'reuse-banks-{shard}.zip'
        if old.exists():
            restore(old,f,prior,names,version,partial=True)
            rows.update({n:prior[n] for n in names if n in prior})
        def bank(batch):
            name=batch[0]
            return {name:compile_module(name,f,prior,version)}
        parallel_batches([[n] for n in names if n not in rows],workers,bank,rows,
                         lambda:write_pack(OUT/f'banks-{shard}.zip',f,rows))
        return
    selected=[shard] if mode=='checks' else range(len(f['shards']))
    for i in selected:
        restore(OUT/f'banks-{i}.zip',f,prior,graph_banks(f,i),version)
    if mode=='checks':
        names=graph_checks(f,shard);rows={}
        def check(pair):
            known=dict(prior); out={}
            for name in pair:
                known[name]=out[name]=compile_module(name,f,known,version)
            return out
        parallel_batches([names[i:i+2] for i in range(0,len(names),2)],workers,check,rows,
                         lambda:write_pack(OUT/f'checks-{shard}.zip',f,rows))
        return
    for i in selected:
        restore(OUT/f'checks-{i}.zip',f,prior,graph_checks(f,i),version)
    if mode=='join':
        rows={}
        for name in final:
            prior[name]=rows[name]=compile_module(name,f,prior,version)
        write_pack(OUT/'registry-final.zip',f,rows)
    else:
        restore(OUT/'registry-final.zip',f,prior,final,version)
    assert set(prior)==set(f['modules'])
    expected_packs=['prepared.zip',*[f'banks-{i}.zip' for i in selected],
                    *[f'checks-{i}.zip' for i in selected],'registry-final.zip']
    report=dict(schema=1,version=version,release_sha256=RELEASE,source_freeze=digest((HERE/'registry-freeze.json').read_bytes()),
                geometry=GEOMETRY,bank_count=500,group_count=50,prior_reconstructed_bank_count=505,root=ROOT_MODULE,modules=prior,
                bundles={p:digest((OUT/p).read_bytes()) for p in expected_packs})
    (OUT/'registry-verdict.json').write_bytes(jsonify(report))
    print('Checked',len(prior),'Init-only modules.',ROOT_MODULE,prior[ROOT_MODULE]['axioms'],flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=['prepare','banks','checks','join','restore'])
    cli.add_argument('--shard',type=int,default=0)
    cli.add_argument('--workers',type=int,default=2)
    args=cli.parse_args()
    run(args.mode,args.shard,args.workers)
