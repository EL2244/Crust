#!/usr/bin/env python3
"""Symbolic databases for a Feistel network under one key, and two examples.

A word is a sum of formal variables over GF(2), stored as a bit mask.
A round entry is (i, x, v) and says F_i(x) = v.
A cipher entry is (0, x_0, x_1, x_r, x_{r+1}).
A database is a frozenset of entries, and "known" is a list of words that span K.
"""
from itertools import count

OPEN = 3  # the paper's a: a chain with more round entries than this is completed
KEEP = 5  # the paper's b: undoing a completion keeps at most this many

_variables = count()


def fresh():
    return 1 << next(_variables)


def in_span(word, words):
    basis = []
    for w in words:
        for b in basis:
            w = min(w, w ^ b)
        if w:
            basis.append(w)
    for b in basis:
        word = min(word, word ^ b)
    return word == 0


def components(db):
    return [w for entry in db for w in entry[1:]]


def free_places(words, others):
    """The places of the words that are independent of the rest and of the others."""
    return {j for j, w in enumerate(words)
            if not in_span(w, [*words[:j], *words[j + 1:], *others])}


def cycle(x):
    """The entries, by position, of the complete chain with coordinates x."""
    r = len(x) - 2
    return [(0, x[0], x[1], x[r], x[r + 1])] + [
        (i, x[i], x[i - 1] ^ x[i + 1]) for i in range(1, r + 1)]


def neighbors(db, r, vertex):
    """The edges at the vertex (i, x_i, x_{i+1}), as (entry, other end)."""
    i, u, w = vertex
    for e in db:
        if e[0] == 0:
            if i == 0 and e[1:3] == (u, w):
                yield e, (r, *e[3:])
            if i == r and e[3:] == (u, w):
                yield e, (0, *e[1:3])
        elif e[:2] == (i + 1, w):
            yield e, (i + 1, w, u ^ e[2])
        elif e[:2] == (i, u):
            yield e, (i - 1, w ^ e[2], u)


def chains(db, r):
    """The chains with a cipher entry or two round entries, as (entries, coordinates)."""
    starts = {(0, *e[1:3]) for e in db if e[0] == 0}
    starts |= {(e[0], e[1], f[1]) for e in db for f in db if 0 < e[0] == f[0] - 1}
    seen = set()
    for start in sorted(starts):
        if start in seen:
            continue
        entries, x, stack = set(), {}, [start]
        while stack:
            i, u, w = vertex = stack.pop()
            seen.add(vertex)
            assert x.setdefault(i, u) == u and x.setdefault(i + 1, w) == w
            for entry, other in neighbors(db, r, vertex):
                entries.add(entry)
                if other not in seen:
                    stack.append(other)
        yield entries, x


def closure(db, r, strong=False):
    """Completes the long chains and, if strong, those with a cipher entry."""
    for entries, x in chains(db, r):
        length = sum(e[0] > 0 for e in entries)
        if len(entries) <= r and (length > OPEN or strong and length < len(entries)):
            x = [x[j] if j in x else fresh() for j in range(r + 2)]
            return closure(db | set(cycle(x)), r, strong)
    return db


def reduction_steps(db, r, known):
    """The results of all ideal reduction steps."""
    for e in db:  # useless entries
        free = free_places(e[1:], known + components(db - {e}))
        answers = [{1}] if e[0] else [{0, 1}, {2, 3}]
        if any(answer <= free for answer in answers):
            yield db - {e}
    for entries, x in chains(db, r):  # completions that can be undone
        if len(entries) <= r:
            continue
        x = [x[j] for j in range(r + 2)]
        free = free_places(x, known + components(db - entries))
        for first in range(r + 1):
            for edges in range(min(KEEP + 1, r) + 1):
                levels = [(first + k) % (r + 1) for k in range(edges + 1)]
                kept = {cycle(x)[i] for i in levels[1:]}
                off = set(range(r + 2)) - {i + k for i in levels for k in (0, 1)}
                if off <= free and sum(e[0] > 0 for e in kept) <= KEEP:
                    yield (db - entries) | kept


def normal_forms(db, r, known):
    """The ends of all maximal sequences of reduction steps."""
    ends, seen, stack = set(), {db}, [db]
    while stack:
        db = stack.pop()
        results = set(reduction_steps(db, r, known))
        if not results:
            ends.add(db)
        stack += results - seen
        seen |= results
    return ends


def look_up(db, i, x):
    """The answer at F_i(x), and the database with that entry in it."""
    for e in db:
        if e[:2] == (i, x):
            return e[2], db
    v = fresh()
    return v, db | {(i, x, v)}


def lap(r, simulated):
    """Yields the database and the known words after each round of the lap."""
    tidy = (lambda db: closure(db, r)) if simulated else (lambda db: db)
    plaintext = u, w = [fresh(), fresh()]
    db = frozenset()
    for i in range(1, r + 1):
        answer, db = look_up(db, i, w)
        db = tidy(db)
        u, w = w, u ^ answer
        known = plaintext + [u, w]
        (db,) = normal_forms(db, r, known)  # fails unless there is exactly one
        db = tidy(db)
        yield db, known
    assert not simulated or db == {(0, *known)}


def positions(db):
    """A picture of a database with at most one entry at each position."""
    have = [e[0] for e in db]
    assert len(set(have)) == len(have)
    rounds = sorted(i for i in have if i)
    assert rounds == list(range(min(rounds, default=0), max(rounds, default=-1) + 1))
    names = ["..".join(f"F{i}" for i in sorted({rounds[0], rounds[-1]}))] if rounds else []
    return ", ".join(names + ["E"] * (0 in have))


def main():
    print("The lap, with 13 rounds")
    print(f"{'after round':<14}{'real database':<16}ideal database")
    for i, ((real, known), (ideal, _)) in enumerate(zip(lap(13, False), lap(13, True)), 1):
        (core,) = normal_forms(closure(real, 13, strong=True), 13, known)
        assert positions(closure(core, 13)) == positions(ideal)  # the map Psi
        print(f"{i:<14}{positions(real):<16}{positions(ideal)}")

    print("\nOne complete chain, of which only x_6 and x_12 are known")
    for r in (12, 13):
        x = [fresh() for _ in range(r + 2)]
        ends = normal_forms(frozenset(cycle(x)), r, [x[6], x[12]])
        print(f"normal forms with {r} rounds:", " or ".join(sorted(map(positions, ends))))


if __name__ == "__main__":
    main()
