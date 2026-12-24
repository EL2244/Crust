import Game.ChangeToyHashRuns
/-! The modes, the one fee, the hidden bound in mode Whole, the change output with the epoch flag on and off: kernel runs on the toy hash. -/
namespace PrivacyGame.PrimeChange.Run
set_option maxRecDepth 1000000
/-- wallet 1 gets note (2, 1); queries 3-5 -/
def co (k : Scr Unit) : Scr Unit := start fun _ => do
  let q := side 0 [n 0, .sealed (.inl (← addr 1 1)) 9]
  block [(← sent (pay 2 q q 1 0)).1] [(2, 0)]; k
def m : Slot G := .inp (.slot 2 1)
def tr (i : Nat) (p : Side G) : Side G := { p with info := [0, i] }    -- a transparent input: of account i < 3, or A's
/-- plays, with the modes in which each tells b without X -/
def splits : List (List Mode × Scr Unit) := [
  ([.whole, .owned], fails (pay 3 (side 0 [n 1, m]) (side 0 [n 1, n 2]) 2 0)),                            -- One owner
  ([.whole, .owned], do un false (.pay 3 (side 0 [n 1, m]) 2 0); un true (.pay 3 (side 0 [n 1, n 2]) 2 0); fails (bld .none [6] [7])),
  ([.owned], do fails (pay 3 (tr 5 p1) (tr 5 (side 0 [.sealed (.inl (← addr 2 2)) 0])) 2 0)),             -- Funding
  ([.joint, .whole, .owned], fails (pay 3 (tr 0 (side 1 [.opn 9 0])) (tr 0 (side 0 [.opn 9 0])) 2 0)),    -- Funder
  ([.whole, .owned], fails (pay 3 (tr 0 (side 0 [m])) (tr 0 p1) 2 0))]                                    -- funder and owner
theorem modes_need : ∀ w ∈ splits, ∀ md ∈ [Mode.joint, .whole, .owned], ∀ b,
    play P.E P.M (@scheme (dial true md) P 3) (fun _ _ => true) ω b (co w.2).adv = (!b && md ∈ w.1) ∧
    play P.E P.M (@scheme (dial true md) P 3) (@X (dial true md) P 3) ω b (co w.2).adv = false := by decide +kernel
/-- X lets through, in each mode: a payer that is no owner; a funder that is payer, or owner; A's input with no spend;
plans that fail on both sides -/
def served : Scr Unit := co do
  let Y ← sent (pay 3 (side 2 [m]) (side 0 [n 1]) 2 1); block [Y.1] [(3, 1)]
  ok (pay 4 (tr 0 (side 0 [n 2])) (tr 0 (side 1 [n 2])) 3 0); ok (pay 5 (tr 5 (side 2 [.opn 9 0])) (tr 5 (side 1 [.opn 9 0])) 3 0)
  fails (pay 6 (tr 2 (side 0 [.opn 9 0])) (tr 2 (side 1 [.opn 9 0])) 3 0)
theorem modes_run : ∀ md ∈ [Mode.joint, .whole, .owned], ∀ b, play P.E P.M (@scheme (dial true md) P 3) (@X (dial true md) P 3) ω b served.adv ∧
    ∀ t, (@playT (dial true md) P 3 b t served.adv).run ω := by decide +kernel
/-- One fee is needed: a higher fee fails; at a lower one the change output is short of the rest -/
def fees : List (Nat → Scr Unit) := [
  fun _ => do un false (.pay 2 p0 1 1); un true (.pay 2 p0 1 2); fails (redo 2 1 2),
  fun _ => do ok (pay 2 p0 p0 1 0); un false (.redo 2 1 1); fails (bld .none [4] [3]),
  fun a => do
    ok (pay 2 p0 p0 1 2); block [(← sent (redo 2 1 1)).1] [(2, 1)]
    fails (pay 3 (side 0 [.inp (.rest 2), .sealed (.inl a) 29]) (side 0 [n 1, .sealed (.inl a) 29]) 2 0)]
def less (md : Mode) (p : Par) (C : Pub G) (q : Query G) : Bool := Life p C q && Both (@serves (dial true md) 3) C q
/-- the third play also beats the weaker clause 'no fee above the first' -/
theorem fee_needed : ∀ w ∈ fees, ∀ md ∈ [Mode.joint, .whole], ∀ p ∈ [P, PL], ∀ b,
    play 2 100 (@scheme (dial true md) p 3) (less md p) ω b (start w).adv = !b ∧
    play 2 100 (@scheme (dial true md) p 3) (@X (dial true md) p 3) ω b (start w).adv = false := by decide +kernel
theorem three : ∀ b, (∀ w ∈ splits.take 2, play 2 100 (@scheme (dial true .whole) PL 3) (@X (dial true .joint) PL 3) ω b (co w.2).adv = !b) ∧
    ∀ w ∈ lasts, play 2 100 (@scheme (dial true .whole) PL 3) (@X (dial true .whole) P 3) ω b (start fun _ => w).adv = !b := by decide +kernel
/-- n + 1 actions, ascending; large against zero change; an opening; Redo over a seam; Build; no slot with v ≠ 0; the change asked and spent -/
def always : Scr Unit := start fun a => do
  let Y ← sent (pay 2 (side 0 [n 0, .opn a 3, .sealed (.inl a) 0]) (side 1 [.sealed (.inl a) 26, n 1, .opn a 3]) 1 1 (bij [(2, [1, 2, 0])]))
  let β := bij [(2, [1, 2, 0])]; want (Y.1.pairs.length = 4); let x ← got' (the Y.2); wait 1
  let Z ← sent (redo 2 2 1 β); want (Z.1.sg = Y.1.sg ∧ (Z.1.pairs.filter (· ∈ Y.1.pairs)).length = 3); fails (.build .block (two [.inr 3, .inr 5] [.inr 5, .inr 3]) β)
  block [Z.1] [(2, 1)]; took a x.2.2 3 3; let _ ← listed (asks 4 5 (.note (.rest 2)) (.decoy 1 4) β)
  un false (.pay 3 (side 2 [.inp (.rest 2)]) 3 0); un true (.pay 3 (side 2 [n 2]) 2 0)
  ok (.build .merged (two [.inr 10] [.inr 11]) β); block [(← sent (redo 3 3 0 β)).1] [(3, 0)]; block [(← sent (pay 4 (side 0 [] (-5)) (side 1 [] (-5)) 4 2 β)).1] [(4, 2)]
theorem always_run : ∀ ep b, play 2 100 (@scheme (dial ep) { P with loose := true } 3) (@X (dial ep) P 3) ω b always.adv ∧
    (@playT (dial ep) { P with loose := true } 3 b false always.adv).run ω := by decide +kernel
#print axioms modes_need
#print axioms modes_run
#print axioms spends_run
#print axioms fee_needed
#print axioms three
#print axioms always_run
end PrivacyGame.PrimeChange.Run
