// Independent breadth-first replay using decimal interval intersection.
const fs = require('node:fs');
const path = require('node:path');
const report = JSON.parse(fs.readFileSync(path.join(__dirname,'classified.json'),'utf8'));
const digits = ['0','1','4','7'];

function intersects(lower, upper) {
  const hi = String(upper);
  const lo = String(lower).padStart(hi.length, '0');
  for (let i = 0; i < hi.length; i++) {
    if (lo[i] === hi[i]) {
      if (!digits.includes(lo[i])) return false;
      continue;
    }
    return digits.some(d => lo[i] <= d && d <= hi[i] &&
      (d !== lo[i] || '7'.repeat(hi.length - i - 1) >= lo.slice(i+1)));
  }
  return true;
}

function replay(row) {
  let current = [[BigInt(row.prefix), [...row.prefix].filter(d => d!=='0').length]];
  let visited = 0;
  let depth = row.prefix.length;
  while (current.length) {
    if (depth > row.counts.max_depth) throw Error('surviving prefix at excessive depth');
    const next = [];
    for (const [v,k] of current) {
      visited++;
      const lo = v*v;
      if (intersects(lo,lo)) throw Error('unreported finite root ' + v);
      if (k === row.nonzero_cap) continue;
      const hi = (9n*v+7n)**2n / 81n;
      if (!intersects(lo,hi)) continue;
      for (const d of digits) next.push([v*10n+BigInt(d), k+Number(d!=='0')]);
    }
    current = next;
    depth++;
  }
  if (depth-1 !== row.counts.max_depth || visited !== row.counts.visited) throw Error('different search tree');
}

function checkPerturbation() {
  let q = ['1','4','7'];
  let visits = 0;
  const leaves = [];
  while (q.length) {
    const s=q.pop();
    const a=BigInt(s), t=10n**BigInt(s.length-1), scale=10n**BigInt(s.length+10);
    const nz=[...s].filter(d=>d!=='0').length;
    const top=nz===4 ? 9n*a : 9n*a+7n;
    const den=9n*t;
    const lo=2142n*a*scale/(1000n*t);
    const hi=(2142n*top*den*1000000n + top*top)*scale/(1000000000n*den*den);
    visits++;
    if (!intersects(lo,hi)) continue;
    if (nz===4) leaves.push(s);
    else for (const d of digits) q.push(s+d);
  }
  if (visits !== 27 || leaves.join(',') !== '47017') throw Error('different perturbation certificate');
}

for (let a=0n;a<90n;a++) for (let b=a;b<100n;b++) {
  let brute=false;
  for (let i=a;i<=b;i++) if ([...String(i)].every(c=>digits.includes(c))) {brute=true;break;}
  if (intersects(a,b)!==brute) throw Error('interval check');
}
for (const row of [report.leading4, ...report.short_prefixes]) replay(row);
checkPerturbation();
console.log('Verified leading-4 tree, '+report.short_prefixes.length+' short-prefix trees and the 27-prefix perturbation certificate.');
