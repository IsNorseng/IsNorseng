// Node.js, no dependencies. An optional argument names the output CSV.
const fs = require('node:fs');
const unit = 1000000n;
const ceilCost = (a, b) => (a * unit + b - 1n) / b;
const min = (a, b) => a < b ? a : b;
const small = [0n];
const smallParent = [0];
for (let n = 1; n <= 256; n++) {
  let best = BigInt(n) * unit;
  let parent = 1;
  for (let k = 2; k <= n; k++) {
    const cost = ceilCost(BigInt(n), BigInt(k)) + small[k-1];
    if (cost < best) { best = cost; parent = k; }
  }
  small.push(best);
  smallParent.push(parent);
}
function previousThresholds(n) {
  const reverse = [n+1n];
  while (n > 256n) {
    const k = 32n*n / 87n;
    reverse.push(k);
    n = k-1n;
  }
  while (n > 0n) {
    const k = BigInt(smallParent[Number(n)]);
    reverse.push(k);
    n = k-1n;
  }
  return reverse.reverse();
}

// Vertices are denominators. An edge h -> k costs (k-1)/h, rounded upwards.
// Explicit powers of two plus one are endpoints: D(N+1) is an upper bound
// for a hierarchy with N penultimate vertices.
const grid = new Set();
for (let k = 1; k <= 257; k++) grid.add(BigInt(k));
for (let e = 8; e <= 999; e++) {
  const n = 1n << BigInt(e);
  grid.add(n+1n);
  for (let m = 32n; m < 64n; m++) grid.add(n*m/32n);
}
const denominators = [...grid].sort((a,b) => a < b ? -1 : (a>b ? 1 : 0));
const distance = [0n];
const parent = new Map();
let first = 0;
for (let j = 1; j < denominators.length; j++) {
  const k = denominators[j];
  // Retain the direct edge even if this restricted window is empty.
  let best = (k-1n)*unit;
  let pred = 1n;
  while (5n*denominators[first] < k && k > 257n) first++;
  for (let i = first; i < j; i++) {
    const h = denominators[i];
    const cost = distance[i] + ceilCost(k-1n,h);
    if (cost < best) { best = cost; pred = h; }
  }
  distance.push(best);
  parent.set(k,pred);
}

function squareRoot(n) {
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n/x)/2n;
    if (y >= x) return x;
    x = y;
  }
}
function pathCost(path) {
  let total = 0n;
  for (let j = 1; j < path.length; j++) {
    if (path[j] <= path[j-1]) throw new Error('Unordered denominators');
    total += ceilCost(path[j]-1n,path[j-1]);
  }
  return total;
}
function refine(path) {
  let best = pathCost(path);
  // With neighbours h,y fixed the unrounded cost is (k-1)/h + (y-1)/k.
  for (let pass = 0; pass < 3; pass++) {
    for (let j = 1; j+1 < path.length; j++) {
      const i = pass % 2 ? path.length-1-j : j;
      const h = path[i-1], y = path[i+1], M = h*(y-1n);
      const t = squareRoot(M);
      const candidate = t*(t+1n) < M ? t+1n : t;
      if (h < candidate && candidate < y) path[i] = candidate;
    }
    best = min(best,pathCost(path));
  }
  return best;
}

function decimal(x, places) {
  const base = 10n ** BigInt(places);
  const tail = (x % base).toString().padStart(places,'0').replace(/0+$/,'');
  return (x/base).toString() + (tail ? '.' + tail : '');
}
const lines = ['depth,lower_bound,upper_bound,midpoint,guaranteed_absolute_error'];
const bounds = new Map();
for (let d = 2; d <= 1000; d++) {
  const n = 1n << BigInt(d-1);
  const reverse = [n+1n];
  while (reverse.at(-1) !== 1n) reverse.push(parent.get(reverse.at(-1)));
  let u = min(refine(previousThresholds(n)), refine(reverse.reverse()));
  if (d <= 4) u = min(u, BigInt(d)*unit);
  // Depth five: a base of length 2 and 21 reserve cells of length 1/8.
  if (d === 5) u = min(u, 37n * unit / 8n);
  if (d >= 4) {
    u = min(u,(n/4n+2n)*unit);
    u = min(u,bounds.get(d-2)+4n*unit);
  }
  bounds.set(d,u);
  const l = 2n*unit;
  lines.push([d, decimal(l,6), decimal(u,6), decimal((u+l)*5n,7), decimal((u-l)*5n,7)].join(','));
}
const csv = lines.join('\n')+'\n';
if (process.argv.length === 2) process.stdout.write(csv);
else if (process.argv.length === 3) fs.writeFileSync(process.argv[2], csv);
else throw new Error('Usage: node results.cjs [results.csv]');
