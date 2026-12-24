import LedgerRules.ProfileGames
-- modes: list (the checks); prof DEPTH; moves TWO CASE; base TWO CASE DEPTH [PART PARTS SHORT]; rand TWO CASE LENGTH SEED PATHS; off TWO DEPTH CHECK [CASE NAME]
open LedgerRules LedgerRules.ChainCircuits in
def main (a : List String) : IO Unit := do
  let nat (i : Nat) := (a[i]?.bind (·.toNat?)).getD 0
  let nm (c : Ck) := ((toString (repr c)).splitOn ".").getLast!.replace " " ""
  let two := nat 1 % 2 == 1
  let r : Refs := (← IO.mkRef [], ← IO.mkRef {}, nat 1 ≥ 2 && a[0]? != some "prof")
  match a[0]?, cases[nat 2]? with
  | some "prof", _ => ordMain (nat 1)
  | some "rand", some s =>      -- rand two case length seed paths
    let d := s.dial r two none
    IO.println s!"two={two} {s.S.name} depth {nat 3} seed {nat 4}: {((s.start d (env r)).map fun w => ((List.range (nat 5)).foldl (fun f i => stroll d (env r) s.S (mkStdGen (1000 * nat 4 + i)) (nat 3) w [] f) {}).show).getD "no start"}"
  | some "list", _ => for c in cks do IO.println (nm c)
  | some "moves", some s =>
    let d := s.dial r two none
    for m in ((s.start d (env r)).map (gen d (env r) s.S · true)).getD [] do IO.println m.1
  | some "base", some s => IO.println s!"two={two} {s.S.name} depth {nat 3} part {nat 4}: {((runOne r two none s (nat 3) (nat 4) (max 1 (nat 5)) (nat 6 == 1)).map (·.show)).getD "no start"}"
  | _, _ => for c in cks.filter (fun c => a[3]? == some (nm c)) do
    let mut hit := "NONE"
    for dep in List.range (nat 2 + 1) do
      for s in cases do
        if hit == "NONE" && dep ≤ s.S.depth && a[4]?.all (· == s.S.name) then
          if let some f := runOne r two (some c) s dep then if f.hits.any (·.2.1 == .fresh) then hit := s!"{s.S.name}: {f.show}"
    IO.println s!"two={two} {nm c}: {hit}"
