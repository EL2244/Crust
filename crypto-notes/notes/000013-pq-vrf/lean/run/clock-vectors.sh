#!/bin/bash
# clock-vectors.sh: runs the clocked keys of designs/d-hash/ref.py on six shapes, and replays them with the definitions of
# Vrf/Hash/Clock/Statement. It prints pass and exits with 0 if all 69 checks agree. clock-vectors.out holds what it prints.
# With --built it takes lean and LEAN_PATH as they are set, and calls no lake.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
if [ "${1:-}" != --built ]; then
  lake build +Vrf.Hash.Clock.Statement.Game >&2 || exit 2
  exec lake env bash run/clock-vectors.sh --built
fi
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
python3 -B - "$work/vectors.json" <<'END' || exit 2
import hashlib, json, os, random, sys
sys.path.insert(0, "../designs/d-hash"); import ref
table = {}
def logged(x): table[x] = hashlib.sha256(x).digest(); return hashlib.sha256(x)
ref.sha256 = logged
hexed = lambda x: x.hex() if x else "null"
def case(name, N, w, m, slots, requests, whole, chains=ref.SHORT):
    """A signer for the first 'slots' of N slots. Lean makes the key itself if whole, and else gets the leaves."""
    ref.N = N; c = {"name": name, "requests": [], "checks": []}; before = set(table)
    def make(n): os.urandom = random.Random(name).randbytes; return ref.Signer(w, m, n, chains)
    if whole: c["roots"] = make(N).tree.rows[ref.lg(slots // w*m)].hex()
    s = make(slots); os.urandom = random.Random(name).randbytes; os.urandom(16); c["seed"] = os.urandom(32).hex()
    if not whole:
        c["leaves"] = s.tree.rows[0].hex()
        for x in set(table) - before:      # the chains, which only key generation walks to their ends
            if x[:1] in b"ke" or x[:1] == b"w" and x[20] % 32 != 16: del table[x]
    pk = os.urandom(48); c["salt"], c["pk"] = s.rho.hex(), pk.hex()
    def check(what, slot, msg, sig, **more):
        root = ref.signature_root(pk, s.rho, w, m, slot, msg, sig, slots, chains)
        c["checks"].append({"what": what, "slot": slot, "msg": msg.hex(), "sig": sig.hex(), "root": hexed(root), **more}); return root
    tried = 0
    for slot, msg in requests:
        s.advance(slot); first = [k[0] for k in s.keys[:1]]; sig = s.sign(pk, slot, msg)
        c["requests"].append({"slot": slot, "msg": msg.hex(), "sig": hexed(sig),
            "state": f"{s.now} {s.next.hex()} [" + ", ".join(f"{k} {(a + b).hex()}" for k, a, b in s.keys) + "]"})
        if sig: tried += ref.I(sig[16:16 + chains[2]]) % m - first[0] % m; last = slot, msg, sig; assert check(f"slot {slot}", *last) == s.tree.root
    slot, msg, sig = last
    check("another slot", slot ^ 1, msg, sig); check("another message", slot, msg + b"0", sig)
    for i in (100, len(sig) - 1): check(f"byte {i} changed", slot, msg, sig[:i] + bytes([sig[i] ^ 1]) + sig[i+1:])
    return c, s, pk, check, tried
cases = [case("runs of 4 slots", 16, 4, 2, 16, [(1, b""), (2, b"a"), (3, b"refused"), (7, b"b"), (8, b"c"*70)], True)[0],
         case("two trees", 16, 4, 2, 8, [(0, b"a"), (5, b"b")], True)[0]]
c, *_, tried = case("counters that fail", 4, 2, 256, 2, [(0, b"a"), (1, b"b")], False); assert tried; cases.append(c)
c, s, pk, check, _ = case("eight keys", 1 << 20, 1024, 8, 1024, [(777, b"message")], False)
slot = 5*1024 + 3; s.advance(slot); sig = s.sign(pk, slot, b"m") + os.urandom(48); head, upper = os.urandom(32), os.urandom(320)
root = check("a later run", slot, b"m", sig)
c["checks"][-1].update(head=head.hex(), upper=upper.hex(), top=ref.climb(ref.H(b"j", head, root), 1024 + 5, upper).hex())
cases += [c, case("a key for each slot", 1 << 20, 1, 1, 2, [(0, b"a"), (1, b"b")], False)[0],
          case("13 chains of 1,024", 1 << 20, 1024, 8, 1024, [(5, b"a"), (777, b"message")], False, ref.LONG)[0]]
json.dump({"cases": cases, "table": [{"x": x.hex(), "y": y.hex()} for x, y in table.items()]}, open(sys.argv[1], "w"))
END
lean --run run/ClockVectors.lean "$work/vectors.json" 2>&1 | tee "$work/out"
agree=$(grep -c '^agrees ' "$work/out") other=$(grep -vc '^agrees ' "$work/out")
echo "$agree checks agree, $other do not"
if [ "$agree $other" = '69 0' ]; then echo pass; else echo fail; exit 1; fi
