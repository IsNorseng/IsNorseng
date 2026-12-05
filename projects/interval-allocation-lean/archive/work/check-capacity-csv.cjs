const assert = require('node:assert/strict');
const fs = require('node:fs');
const csv = fs.readFileSync('outputs/capacity-bounds.csv', 'utf8').trimEnd().split('\n');
const precision = 1000000000n;
function parse(s) {
  const [whole, fraction = ''] = s.split('.');
  return BigInt(whole) * precision + BigInt(fraction.padEnd(9, '0'));
}
function ceilScaled(a, b) {
  const total = a * precision;
  return total / b + (total % b === 0n ? 0n : 1n);
}
const best = [0n];
for (let i = 1; i <= 256; i++) {
  const ways = Array.from({length: i}, (_, j) => ceilScaled(BigInt(i), BigInt(j + 1)) + best[j]);
  best[i] = ways.reduce((a, b) => a < b ? a : b);
}
const verified = [0n, 0n];
const narrow = [], certified = [];
assert.equal(csv.length, 1000);
for (const line of csv.slice(1)) {
  const [ds, ls, us, ws, estimate, error, meetsWidth] = line.split(',');
  const d = Number(ds), lo = parse(ls), hi = parse(us), width = parse(ws);
  assert.equal(d, verified.length);
  let bound;
  if (d <= 4) bound = BigInt(d) * precision;
  else {
    let n = 2n ** BigInt(d - 1), sum = 0n;
    while (n >= 257n) {
      const k = n * 32n / 87n;
      sum += ceilScaled(n, k);
      n = k - 1n;
    }
    bound = sum + best[Number(n)];
    const quarters = ((2n ** BigInt(d - 1)) / 4n + 2n) * precision;
    if (quarters < bound) bound = quarters;
    const pair = verified[d-2] + 4n * precision;
    if (pair < bound) bound = pair;
  }
  verified.push(bound);
  assert(hi >= bound);
  assert.equal(lo, 2n * precision);
  assert.equal(width, hi - lo);
  assert.equal(meetsWidth, width <= precision ? 'yes' : 'no');
  if (meetsWidth === 'yes') narrow.push(d);
  if (width <= 2n * precision) {
    certified.push(d);
    assert.equal(2n * parse(estimate), hi + lo);
    assert.equal(2n * parse(error), width);
  } else assert.equal(estimate + error, '');
}
assert.deepEqual(narrow, [2,3]);
assert.deepEqual(certified, [2,3,4]);
console.log('All 999 enclosures verified at independent nine-place precision.');
