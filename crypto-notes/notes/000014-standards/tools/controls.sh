#!/bin/bash
# controls.sh: shows that the audit, the clause checker and the vector runner refuse planted faults.
here=$(realpath "$(dirname "$0")"); cd "$here/../lean" && t=$(mktemp -d) || exit; trap 'rm -rf "$t" Standards/Planted.lean' EXIT
lake -q build Standards.Fips202.Lemmas Standards.Fips202.Requirements && python3 "$here/runner.py" Basic "$t/basic" plain || exit; run=$t/basic/run
expect() { [ $1 = $2 ] || { echo "control failed: $3"; exit 1; }; }
audit() { # audit STATUS SOURCE
  echo "$2" > "$t/Control.lean"; lake env lean -R "$t" -o "$t/Control.olean" "$t/Control.lean" > /dev/null || expect 0 1 "$2"
  LEAN_PATH=$t lean --run "$here/Audit.lean" Control > /dev/null 2>&1; expect $? $1 "$2"
}
audit 1 'theorem a : False := sorry'
audit 1 'axiom a : False'
audit 1 'theorem a : 2 + 2 = 4 := by native_decide'
audit 1 'partial def f (n : Nat) : Nat := f n'
audit 1 'opaque f : Nat'
audit 1 'unsafe def f : Nat := 0'
audit 1 'def g := 0  @[implemented_by g] def f := 1'
audit 1 '@[extern "g"] def f (n : Nat) := n'
audit 0 'def f (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else f p (n + 1) partial_fixpoint'
audit 0 'def f (n : Nat) : Nat := if h : n < 9 then f (n + 1) else n termination_by 9 - n'

for line in 'mod 7 5 => 1' 'mod 7 5' 'mod 7 0 => 0' 'mod 7 5 => x2' 'unknown 7 => 1' ''; do
  echo "$line" > "$t/v"; "$run" "$t/v" > /dev/null; expect $? 1 "$line"
done

lake env lean --run "$here/Audit.lean" Standards.Basic Standards.Fips202 Standards.Fips202.Lemmas Standards.Fips202.Requirements > "$t/audit" || exit
mkdir "$t/tools" "$t/lean"; cp "$here/clauses.py" "$t/tools"
clauses() { # clauses STATUS FILE EDIT
  rm -rf "$t"/lean/*; cp -r Standards "$t/lean"; sed -i "$3" "$t/lean/Standards/$2"
  python3 "$t/tools/clauses.py" check Fips202 < "$t/audit" > /dev/null; expect $? $1 "$3"
}
clauses 1 Fips202/clauses.tsv '/^Figure 3/d'
clauses 1 Fips202/clauses.tsv 's/SHA3_384 /SHA3_385 /'
clauses 1 Fips202/clauses.tsv 's/ RawSHAKE256//'
clauses 1 Fips202/clauses.tsv 's/1600 - c is guarded.*//'
clauses 1 Fips202/outline.tsv '/^Algorithm 3/d'
clauses 1 Fips202.lean 's/-- 3f\.//'
clauses 0 Fips202.lean ''
echo 'theorem a : False := sorry' > Standards/Planted.lean; ONLY=words ../check.sh quick Basic | grep -q '^FAIL audit/words'; found=$?
rm Standards/Planted.lean; expect $found 0 words
echo "controls: every planted fault is refused"
