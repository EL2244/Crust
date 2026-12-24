import Ledger.KernelNonVacuity
/-! Seven rules that Theorem 1 needs. Without any one of them, a chain at toy sizes passes all the others,
its calls are clean, and a claim of the theorem is false. -/
namespace PrunedLedger.CheckInstances
open PrunedLedger PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
/-- a rule to leave out; v5 is the bound on values, n2 the test y - 1 ≤ e -/
inductive Rule | none | v4b | v5 | v7 | v8 | n2 | n4 | n6 deriving DecidableEq
section
variable (P : Params) (H : Hash Nat) (k : Rule)
abbrev VBut (x : Inst) (w : Wit) : Prop := V1 H x w ∧ V2 H x w ∧ V3 P H x w ∧
  ((x.first.isSome → w.new) ∧ (k = .v4b ∨ (w.new → w.prev.o = 0)) ∧ (¬ w.new → w.ρ = w.prev.ρ) ∧
    (w.clear → w.ρ = H .rho [w.τ, w.g] ∧ ((∃ N ∈ w.ins, w.g = N.cm H) ∨ (x.id ≠ 0 ∧ w.g = H .pub [x.id])))) ∧
  ((k = .v5 ∨ ∀ a ∈ w.acts, a.v ≤ P.M) ∧ x.e ≤ w.eb ∧ ∀ l ∈ x.last,
    l.1 ≤ w.cap ∧ w.cap ≤ w.w ∧ w.w ≤ P.M ∧ l.2 = Tri.cm H ⟨w.κs, x.A, w.w - l.1⟩) ∧
  V6 H x w ∧ (k = .v7 ∨ V7 P H w) ∧ (k = .v8 ∨ V8 P H x w)
/-- the premise Wd without rule k -/
abbrev WdBut (ch : WChain) : Prop :=
  ((ch.pub.length < 2 ^ P.d' ∧ (∀ b ∈ ch.pub, (leaves b).length ≤ P.ν) ∧
    (∀ x ∈ forms ch.pub, N1 P x.2 ∧ (x.2.ℓ ≤ x.1 ∧ (k = .n2 ∨ x.1 / P.E ≤ x.2.e + 1) ∧ x.2.e ≤ ep P x.2.ℓ) ∧ N3 x.2) ∧
    (k = .n4 ∨ N4 P ch.pub)) ∧
   ∀ x ∈ forms ch, ∀ j < x.2.eff.c, VBut P H k (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j)) ∧
  (k = .n6 ∨ N6 ch.pub)
theorem wdBut_none (ch : WChain) : WdBut P H .none ch ↔ Wd P H ch := by
  simp only [WdBut, VBut, reduceCtorEq, false_or]; rfl
end
abbrev Passes (k : Rule) (ch : WChain) : Prop := WdBut P H k ch ∧ Clean H (callsV P H ch)
abbrev SpentTwice (ch : WChain) : Prop := ¬ ((spent ch).map (·.cm H)).Nodup
abbrev MadeTwice (ch : WChain) : Prop := ¬ ((made H ch).map (·.ψ)).Nodup
/-- no group clears the source of nonces, so one plan is mined in two epochs -/
def groundless (ch : WChain) : WChain := ch ++ [[pf 1002 { q3 with outs := [(1, 0), (2, 0)] } 5 ch ch.length 0]]
theorem needs_v4b : let ch := groundless (groundless [] ++ [[], [], [], [], []])
    Passes .v4b ch ∧ MadeTwice ch := by intro ch; kernel_run
/-- an output of 2^64 + 1 against a deposit of 1 -/
theorem needs_v5 : let ch : WChain := [[pf 1002 { q3 with outs := [(addr B 0, 2 ^ 64 + 1)], vb := -1, id := 5 } 5 [] 0 0]]
    Passes .v5 ch ∧ pool ch.pub = 1 ∧ val (·.v) (unspent H ch) = 2 ^ 64 + 1 := by intro ch; kernel_run
/-- a spend of a note that was never made -/
theorem needs_v7 : let c : WChain := [[Y0], []]; let ch := c ++ [[pf 1001 (sweep P 0 { n30 with v := 99 } 1 2) 5 c 2 0]]
    Passes .v7 ch ∧ pool ch.pub = 59 ∧ val (·.v) (unspent H ch) = 59 + 99 := by intro c ch; kernel_run
/-- a second spend once the first has left the window -/
theorem needs_v8 : let c := c2 ++ [[], [], []]; let ch := c ++ [[pf 1001 q2 5 c 10 0]]
    Passes .v8 ch ∧ SpentTwice ch := by intro c ch; kernel_run
/-- a second spend proved for an old epoch -/
theorem needs_n2 : let ch := c2 ++ [[pf 1001 q2 5 c2 1 0]]
    Passes .n2 ch ∧ SpentTwice ch := by intro ch; kernel_run
/-- a second spend in the next block -/
theorem needs_n4 : let ch := c2 ++ [[pf 1001 q2 5 c2 7 0]]
    Passes .n4 ch ∧ SpentTwice ch := by intro ch; kernel_run
/-- a deposit proved again -/
theorem needs_n6 : let ch := c1 ++ [[pf 1001 q0 1 c1 6 1]]
    Passes .n6 ch ∧ MadeTwice ch := by intro ch; kernel_run
end PrunedLedger.CheckInstances
