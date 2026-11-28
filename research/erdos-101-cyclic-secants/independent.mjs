// An independent finite-field check of the rational incidence certificates.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const prime = (1n << 61n) - 1n;
const mod = n => (n % prime + prime) % prime;
function pow(a, k) {
  let r = 1n;
  while (k) {
    if (k & 1n) r = mod(r*a);
    a = mod(a*a);
    k >>= 1n;
  }
  return r;
}
function batchInverses(xs) {
  const prefix = [1n];
  for (const x of xs) prefix.push(mod(prefix.at(-1)*(x || 1n)));
  let inv = pow(prefix.at(-1), prime-2n);
  return xs.map((_,i) => i).reverse().map(i => {
    const r = mod(inv*prefix[i]);
    inv = mod(inv*(xs[i] || 1n));
    return r;
  }).reverse();
}
function cross(p,q) {
  return [mod(p[1]*q[2]-p[2]*q[1]),mod(p[2]*q[0]-p[0]*q[2]),mod(p[0]*q[1]-p[1]*q[0])];
}
const edge = (a,b) => a < b ? a+','+b : b+','+a;
function run(row) {
  const b = row.b;
  const anchors = row.anchors.map(p => p.map(BigInt));
  const lines = new Map();
  const expected = new Map();
  for (let i=0;i<b;i++) for (let j=i+1;j<b;j++) {
    lines.set(edge(i,j),cross(anchors[i],anchors[j]));
    expected.set(edge(i,j),[i,j]);
  }
  const points = [...anchors];
  for (const [key,line] of lines) {
    const [i,j] = key.split(',').map(Number);
    const stride = ((i+1)%b===j || (j+1)%b===i) ? 2 : 1;
    const dest = edge((i+stride)%b,(j+stride)%b);
    const q = cross(line,lines.get(dest));
    assert(q[2]!==0n);
    expected.get(key).push(points.length);
    expected.get(dest).push(points.length);
    const z = pow(q[2],prime-2n);
    points.push([mod(q[0]*z),mod(q[1]*z),1n]);
  }
  assert.equal(new Set(points.map(p=>p.join(','))).size,points.length);
  let fourIncidences = 0;
  let ordinaryIncidences = 0;
  for (let k=0;k<points.length;k++) {
    const x0=points[k][0], y0=points[k][1];
    const dx=points.map(q=>mod(q[0]-x0));
    const inverses=batchInverses(dx);
    const pencils=new Map();
    for (let i=0;i<points.length;i++) if(i!==k) {
      const slope=dx[i] ? mod((points[i][1]-y0)*inverses[i]) : prime;
      pencils.set(slope,(pencils.get(slope)||0)+1);
    }
    for (const hits of pencils.values()) {
      assert(hits===1 || hits===3);
      if (hits===3) fourIncidences++;
      else ordinaryIncidences++;
    }
  }
  assert.equal(fourIncidences,4*lines.size);
  assert.equal(ordinaryIncidences,2*row.lines[2]);
  assert.equal(points.length,b*(b+1)/2);
  assert.equal(row.lines[4],b*(b-1)/2);
  assert.equal(row.lines[3],0);
  for(const [key,l] of lines.entries()) {
    const incidences=[];
    points.forEach((p,i)=>{if(mod(l[0]*p[0]+l[1]*p[1]+l[2]*p[2])===0n) incidences.push(i);});
    assert.equal(incidences.length,4);
    assert.deepEqual(incidences,expected.get(key).sort((a,b)=>a-b));
  }
  console.log(b,points.length,ordinaryIncidences/2,fourIncidences/4);
}
const cases=JSON.parse(fs.readFileSync(new URL('./all-anchors.json',import.meta.url),'utf8'));
assert.deepEqual(cases.map(r=>r.b),Array.from({length:32},(_,i)=>i+5));
for(const row of cases) run(row);
