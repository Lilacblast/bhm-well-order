import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import { stripTypeScriptTypes } from 'node:module';
import { isAbsolute, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const sourceRelative = 'src/notations/BM-like';
const defaultRoots = [
    fileURLToPath(new URL('../ne-rewritten/', import.meta.url)),
    fileURLToPath(new URL('../../ne-rewritten/', import.meta.url)),
];
const configuredRoot = process.env.BHM_NE_REWRITTEN_ROOT ?? process.env.NE_REWRITTEN_ROOT;
const roots = configuredRoot
    ? [isAbsolute(configuredRoot) ? configuredRoot : resolve(configuredRoot)]
    : defaultRoots;
const sourceRoot = roots.find(
    (root) =>
        existsSync(join(root, sourceRelative, 'BM.ts')) && existsSync(join(root, sourceRelative, 'BHM.ts')),
);

if (!sourceRoot) {
    const checked = roots.map((root) => join(root, sourceRelative));
    throw new Error(
        `ne-rewritten BM/BHM source not found; checked ${checked.join(', ')}. ` +
            'Set BHM_NE_REWRITTEN_ROOT (or NE_REWRITTEN_ROOT) to a ne-rewritten checkout.',
    );
}

export const sourceHashes = {};

function readSource(name) {
    const path = join(sourceRoot, sourceRelative, name);
    const source = readFileSync(path, 'utf8');
    sourceHashes[`ne-rewritten/${sourceRelative}/${name}`] = createHash('sha256').update(source).digest('hex');
    return source;
}

function compile(source, bindings, result) {
    const clean = source.replace(/^import\s[\s\S]*?;\s*/gm, '').replace(/\bexport /g, '');
    const js = stripTypeScriptTypes(clean, { mode: 'strip' });
    return new Function(...Object.keys(bindings), `${js}\nreturn ${result}`)(...Object.values(bindings));
}

const number_compare = (a, b) => (a === b ? 0 : a < b ? -1 : 1);
const boolean_compare = (a, b) => Number(a) - Number(b);
function lex_compare(a, b, cmp) {
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
        const c = cmp(a[i], b[i]);
        if (c) return c;
    }
    return number_compare(a.length, b.length);
}
function index_of_last(a, f) {
    for (let i = a.length - 1; i >= 0; i--) if (f(a[i])) return i;
    return -1;
}

export const BM = compile(
    readSource('BM.ts').split('export function infinity_FS')[0],
    { number_compare, boolean_compare, lex_compare, index_of_last },
    '{compare, display, from_display, INFINITY, is_infinity, is_limit, normalize, standardize, parents, expand}',
);

const deps = { ...BM, from_display_BM: BM.from_display };
delete deps.expand;
delete deps.from_display;
export const BHM = compile(readSource('BHM.ts'), deps, 'BHM');

export function parse(s) {
    return BM.from_display(s, true);
}

export function format(m) {
    return BM.display(m);
}
