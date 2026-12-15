import { createInterface } from 'node:readline';
import { BM, BHM, parse } from './bm-bhm-loader.mjs';

// The wire format deliberately has no pretty-printing: this is also the format
// consumed by the small independent checker.  Finite matrices are rectangular
// on the wire, while equality below ignores only trailing zeroes in each column.
const DEFAULT_TARGET = 2000;
const PARENT_COLUMNS = 24;
const OUTPUT_COLUMNS = 60;
const MAX_ROWS = 8;
const PATH_INDICES = [0, 1, 2, 3];
const ROOT_INDICES = [0, 1, 2, 3, 4, 5, 6, 7];

function finiteMatrix(m) {
    if (BM.is_infinity(m)) return m;
    return BM.standardize(BM.normalize(m));
}

function heightOf(m) {
    return BM.is_infinity(m) || m.length === 0 ? 0 : Math.max(...m.map((col) => col.length));
}

function inParentBounds(m) {
    return BM.is_infinity(m) || (m.length <= PARENT_COLUMNS && heightOf(m) <= MAX_ROWS);
}

function inOutputBounds(m) {
    return !BM.is_infinity(m) && m.length <= OUTPUT_COLUMNS && heightOf(m) <= MAX_ROWS;
}

function trimColumn(col) {
    let end = col.length;
    while (end > 0 && col[end - 1] === 0) end--;
    return col.slice(0, end);
}

function trimMatrix(m) {
    if (BM.is_infinity(m)) return '-';
    return m.map(trimColumn);
}

function matrixWire(m) {
    if (BM.is_infinity(m)) return '-';
    if (m.length === 0) return '_';
    // A non-empty matrix may have only empty columns.  Give that rectangular
    // matrix one explicit zero row; canonical comparison removes it again.
    const h = Math.max(1, heightOf(m));
    return m.map((col) => Array.from({ length: h }, (_, row) => col[row] ?? 0).join(',')).join(';');
}

function parseMatrixWire(text) {
    if (text === '-') return BM.INFINITY();
    if (text === '_') return [];
    if (text === '') throw new Error('empty matrix field');
    return text.split(';').map((column) => {
        if (column === '') throw new Error('empty matrix column');
        return column.split(',').map((entry) => {
            if (!/^\d+$/.test(entry)) throw new Error(`invalid matrix entry ${JSON.stringify(entry)}`);
            const value = Number(entry);
            if (!Number.isSafeInteger(value)) throw new Error(`matrix entry is not a safe integer: ${entry}`);
            return value;
        });
    });
}

function canonicalWire(m) {
    const trimmed = trimMatrix(m);
    if (trimmed === '-' || trimmed.length === 0) return trimmed === '-' ? '-' : '_';
    return trimmed.map((col) => col.join(',')).join(';');
}

function sameMatrix(a, b) {
    return canonicalWire(a) === canonicalWire(b);
}

function explicitParents() {
    // Keep the small mixed-return witness and a few nearby shapes in every run.
    return [
        [],
        parse('(0)(11)(1)(2)', true),
        parse('(0)(1)(1)(2)', true),
        parse('(0)(1,1)(1)(2)', true),
        parse('(0)(1,1)(1)(2,1)(2)', true),
        parse('(0,0,0)(1,1,1)(1,1,0)(2,1,1)(2,1,0)', true),
    ].map(finiteMatrix);
}

function edgeKey(m, n) {
    return `${n}|${matrixWire(m)}`;
}

function buildSamples(targetCount = DEFAULT_TARGET) {
    if (!Number.isInteger(targetCount) || targetCount < 0) throw new Error('targetCount must be a non-negative integer');
    if (targetCount === 0) return [];

    const samples = [];
    const sampleSeen = new Set();
    const nodes = [];
    const nodeSeen = new Set();

    function enqueue(m) {
        const parent = finiteMatrix(m);
        if (!inParentBounds(parent)) return;
        const key = matrixWire(parent);
        if (!nodeSeen.has(key)) {
            nodeSeen.add(key);
            nodes.push(parent);
        }
    }

    function addEdge(m, n) {
        const parent = finiteMatrix(m);
        if (!inParentBounds(parent)) return undefined;
        let output;
        try {
            output = finiteMatrix(BHM.FS(parent, n));
        } catch (error) {
            throw new Error(`BHM.FS failed for ${n}|${matrixWire(parent)}: ${error.message}`, { cause: error });
        }
        if (!inOutputBounds(output)) return undefined;
        const key = edgeKey(parent, n);
        if (!sampleSeen.has(key)) {
            sampleSeen.add(key);
            samples.push({ n, m: parent });
        }
        return output;
    }

    // Root paths include all four ordinary indices and height-eight inputs.
    enqueue(BM.INFINITY());
    for (const n of ROOT_INDICES) {
        if (samples.length >= targetCount) break;
        const output = addEdge(BM.INFINITY(), n);
        if (output) enqueue(output);
    }

    // Explicit witnesses precede the breadth-first path walk so the low mixed
    // return is present even when a caller asks for a short sample prefix.
    for (const parent of explicitParents()) {
        if (samples.length >= targetCount) break;
        enqueue(parent);
        for (const n of PATH_INDICES) {
            const output = addEdge(parent, n);
            if (output) enqueue(output);
            if (samples.length >= targetCount) break;
        }
    }

    // Breadth-first expansion gives a reproducible mixture of depths and
    // indices without allowing an unbounded run.  Every queued parent and
    // returned child is checked against the Lean-friendly shape limits above.
    for (let cursor = 0; cursor < nodes.length && samples.length < targetCount; cursor++) {
        const parent = nodes[cursor];
        for (const n of PATH_INDICES) {
            const output = addEdge(parent, n);
            if (output) enqueue(output);
            if (samples.length >= targetCount) break;
        }
    }

    if (samples.length < targetCount) {
        throw new Error(`sample frontier exhausted at ${samples.length}; requested ${targetCount}`);
    }
    return samples.slice(0, targetCount);
}

function expectedOutputs(samples) {
    return samples.map(({ m, n }) => finiteMatrix(BHM.FS(m, n)));
}

async function readLines() {
    const lines = [];
    const input = createInterface({ input: process.stdin, crlfDelay: Infinity });
    for await (const raw of input) {
        const line = raw.trim();
        if (line !== '') lines.push(line);
    }
    return lines;
}

function parseTarget(raw) {
    const target = raw === undefined ? DEFAULT_TARGET : Number(raw);
    if (!Number.isInteger(target) || target < 0) throw new Error('targetCount must be a non-negative integer');
    return target;
}

async function main() {
    const mode = process.argv[2] ?? 'make';
    if (!['make', 'check', 'self'].includes(mode)) throw new Error(`unknown mode ${JSON.stringify(mode)} (use make, check, or self)`);
    const target = parseTarget(process.argv[3]);
    const samples = buildSamples(target);

    if (mode === 'make') {
        for (const { m, n } of samples) process.stdout.write(`${n}|${matrixWire(m)}\n`);
        return;
    }

    const expected = expectedOutputs(samples);
    const actual = mode === 'self' ? expected.map((m) => matrixWire(m)) : await readLines();
    if (actual.length !== expected.length) {
        throw new Error(`line count mismatch: expected ${expected.length}, got ${actual.length}`);
    }
    let mismatches = 0;
    for (let i = 0; i < expected.length; i++) {
        let got;
        try {
            got = parseMatrixWire(actual[i]);
        } catch (error) {
            mismatches++;
            console.error(`mismatch ${i}: invalid output ${JSON.stringify(actual[i])}: ${error.message}`);
            continue;
        }
        if (!sameMatrix(got, expected[i])) {
            mismatches++;
            console.error(
                `mismatch ${i}: ${samples[i].n}|${matrixWire(samples[i].m)} expected ${canonicalWire(expected[i])} got ${canonicalWire(got)}`,
            );
        }
    }
    if (mismatches) throw new Error(`${mismatches} of ${expected.length} results mismatched`);
    console.log(`OK ${expected.length}`);
}

if (process.argv[1]?.endsWith('compare-engine.mjs')) {
    main().catch((error) => {
        console.error(`compare-engine: ${error.message}`);
        process.exitCode = 1;
    });
}

export { buildSamples, canonicalWire, matrixWire, parseMatrixWire };
