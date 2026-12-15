import test from 'node:test';
import assert from 'node:assert/strict';

import { BM, BHM, format, parse } from './bm-bhm-loader.mjs';
import { parentForm, fromParents } from './bhm-parent-form.mjs';
import { compareAt, inspect, pointers, prior } from './returns.mjs';

test('checks the cross-layer return from the canonical comma form', () => {
    const text = '(0)(1,1)(1)(2)';
    const m = parse(text);
    assert.equal(format(m), text);
    assert.deepEqual(m, [[0, 0], [1, 1], [1, 0], [2, 0]]);
    assert.notDeepEqual(parse('(0)(11)(1)(2)'), m);

    const P = pointers(m);
    assert.deepEqual(P, [[-1, -1], [0, 0], [0, -1], [2, -1]]);

    const candidates = prior(P, 1, 3);
    assert.deepEqual(candidates, [2, 0]);
    assert.equal(compareAt(P, 1, candidates[1], candidates[0], 3), 1);
    assert.equal(compareAt(P, 1, candidates[1], 3), 1);

    let selected = candidates[0];
    for (let i = 1; i < candidates.length && compareAt(P, 1, candidates[i], candidates[0], 3) >= 0; i++)
        selected = candidates[i];
    assert.equal(selected, 0);

    const lifted = m.slice(0, 3).concat([
        m[3].map((value, row) => row < 1 ? value : row === 1 ? value + 1 : 0),
    ]);
    assert.equal(format(lifted), '(0)(1,1)(1)(2,1)');
    const actual = BHM.FS(lifted, Math.ceil((m.length - 3) / (3 - selected)));
    assert.equal(format(actual), '(0)(1,1)(1)(2)(3,1)(3)');
    assert.equal(BM.compare(actual, m), 1);

    const stats = { tests: 0, mixed: 0 };
    assert.equal(inspect(m, stats, true), undefined);
    assert.deepEqual(stats, { tests: 3, mixed: 1 });
});

test('accepts the larger trial among roots with equal P_h and different upper rows', () => {
    const m = parse('(0)(1,1)(1)(2,1)(2)');
    const P = pointers(m);
    assert.equal(P[1][0], P[2][0]);
    assert.notEqual(m[1][1], m[2][1]);

    const graph = parentForm(m);
    assert.equal(graph.h, 0);
    assert.deepEqual(graph.rawRoots, [2, 1]);
    assert.deepEqual(graph.roots, [2, 1]);
    assert.equal(BM.compare(fromParents(graph.trial(1)), fromParents(graph.trial(2))), 1);
    assert.equal(compareAt(P, 0, 1, 2, 4), 1);
    assert.equal(graph.root, 1);

    const actual = BHM.FS(m, 1);
    assert.equal(format(actual), '(0)(1,1)(1)(2,1)(1,1)(1)(2,1)');
    assert.deepEqual(actual, graph.out(1));
});

test('rejects non-standard parent-depth matrices', () => {
    assert.throws(() => pointers(parse('(0)(11)(1)(2)')), /noncanonical/);
    assert.throws(() => pointers(parse('(0)(1,1)(1)(3)')), /noncanonical/);
});
