// Run with Node.js. With no arguments the CSV goes to standard output.
// An optional file name writes the same UTF-8 CSV directly to that file.
const fs = require('node:fs');

const scale = 1000000n;
const limit = 256;
const ceilDiv = (a, b) => (a + b - 1n) / b;
const minimum = (a, b) => a < b ? a : b;

// Every choice n produces a specific sequence of reciprocal thresholds.
// A step with current weight N costs N/n and leaves weight n-1.
// Round every cost upwards, in millionths, before adding.
const small = [0n];
for (let weight = 1; weight <= limit; weight++) {
  const numerator = BigInt(weight) * scale;
  let best = numerator;
  for (let n = 2; n <= weight; n++) {
    best = minimum(best, ceilDiv(numerator, BigInt(n)) + small[n - 1]);
  }
  small.push(best);
}

function thresholdBound(weight) {
  let used = 0n;
  while (weight > BigInt(limit)) {
    // A rational choice close to the optimal ratio for geometric bands.
    const n = (32n * weight) / 87n;
    used += ceilDiv(weight * scale, n);
    weight = n - 1n;
  }
  return used + small[Number(weight)];
}

function decimal(amount, places = 6) {
  const unit = 10n ** BigInt(places);
  const fraction = (amount % unit).toString().padStart(places, '0').replace(/0+$/, '');
  return (amount / unit).toString() + (fraction ? '.' + fraction : '');
}

const rows = [
  'depth,lower_bound,upper_bound,interval_width,estimate_abs_error_le_1,certified_max_error,width_le_1,upper_proof',
];
const bounds = new Map();
for (let depth = 2; depth <= 1000; depth++) {
  const lower = 2n * scale;
  let upper = thresholdBound(1n << BigInt(depth - 1));
  let proof = 'thresholds';
  if (depth <= 4) {
    upper = BigInt(depth) * scale;
    proof = ['exact_depth_two', 'one_reserve', 'depth_four_reserve'][depth - 2];
  }
  if (depth >= 4) {
    // The same two-unit reserve serves any number of two-client groups.
    const quarterBase = ((1n << BigInt(depth - 3)) + 2n) * scale;
    if (quarterBase < upper) {
      upper = quarterBase;
      proof = 'quarter_blocks_with_reserve';
    }
  }
  if (depth >= 4) {
    const pair = bounds.get(depth - 2) + 4n * scale;
    if (pair < upper) {
      upper = pair;
      proof = 'two_level_extension';
    }
  }
  bounds.set(depth, upper);
  const width = upper - lower;
  const midpointCertified = width <= 2n * scale;
  // Seven places represent half of a millionth exactly.
  rows.push([
    depth, decimal(lower), decimal(upper), decimal(width),
    midpointCertified ? decimal(5n * (upper + lower), 7) : '',
    midpointCertified ? decimal(5n * width, 7) : '',
    width <= scale ? 'yes' : 'no', proof,
  ].join(','));
}

const csv = rows.join('\n') + '\n';
if (process.argv.length === 2) process.stdout.write(csv);
else if (process.argv.length === 3) fs.writeFileSync(process.argv[2], csv, 'utf8');
else throw new Error('Usage: node capacity-bounds.cjs [output.csv]');
