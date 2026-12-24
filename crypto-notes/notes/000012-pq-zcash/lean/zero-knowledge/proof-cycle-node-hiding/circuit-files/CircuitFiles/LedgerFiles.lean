import CircuitFiles.Games
import NodeHiding.LedgerPrivacy
/-! The variant of Theorem 13, for releases whose last step is of a checked circuit. -/
open Classical
noncomputable section
namespace StepInputs
open TowerField Reproofs Law NodeHiding NodeHiding.Files HidingResults World
open PrunedLedger (Params Scheme Hash tbl)

variable {U Q : ℕ} (L : Params) (Sc : Scheme ℕ) (N : ℕ) (H : Hash ℕ) [NeZero N] {Ξ Bk X Str Os Wd Dg Seed Sd Tb Key Zd Ob : Type}
  [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite Zd]
  {g₀ g₁ : Halt U} {prf col prg stop star : ℝ} {Q' Z : ℕ}
/-- the steps of F, with no valid input unless the checks pass -/
def Family.checked (F : Family) (S : Setup KK FF) (h : Hashes Zd) (res : ℕ × Leaf.Dg → Record Zd → Option Ob) :=
  { F.steps S h res with Valid := fun s x => F.ok = true ∧ (F.steps S h res).Valid s x }
/-- C τ is the family with the constant τ, and i the id of the last steps; the chance that the checks fail is part of stop -/
theorem input_ledger (hL : L.Ok) (hS : Sc.Correct) (S : Setup KK FF) (hx : S.x = AdjoinRoot.root fK) (hZ : Nat.card Zd = 2 ^ 256)
    (kt : Leaf.Dg) (C : Leaf.Dg × Leaf.Dg → Family) (hC : ∀ τ, (C τ).g.X.kt = kt ∧ ((C τ).g.X.t0, (C τ).g.X.t1) = τ)
    (h : _ → Hashes Zd) (res : _ → _) (i : ℕ) (w : World U Q _ _ Ξ Bk Leaf.Dg _ X Str Os _ _ _ _ Ob)
    (hT : w.T = fun τ => at' ((C τ).checked S (h τ) (res τ)) i) (hF : w.Fn = trapdoor kt)
    (hb : ∀ td y, (w.base td).w (some y) ≠ 0 → ∃ x r, (w.T (w.Fn td)).Valid r x ∧ y = x.sim td)
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8) (y : Premise L g₀ g₁)
    (t : w.Terms L Sc N H (tbl Z).atom R g₀ g₁ prf col prg stop star) (e e' : _ → _ → _ → ℚ)
    (l : ∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger L Sc N H (w.B 8 td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 L Sc N H (tbl Z).atom R never false (some true) - w.pr0 L Sc N H (tbl Z).atom R never true (some true)|
      ≤ w.mean 8 (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N)) + 2 * (prf + col + prg + ε (8 * Q) + stop + star) := by
  have d : 0 ≤ δ := by unfold δ; positivity
  refine (ledger_priv_generic L Sc N H w R hL hS d (δ₂ := n0 * δ) (by positivity) ⟨fun td => ?_, fun td _ a r => ?_⟩
    y t e e' l).trans (le_of_eq ?_)
  · rw [hT]
    by_cases c : (C (w.Fn td)).ok = true
    · obtain ⟨_, o⟩ := steps_ok S (h (w.Fn td)) (res (w.Fn td)) hx hZ c
      exact ⟨_, _, fun r x v => o.point (i, r) x v.2, fun r x d v => o.proof (i, r) x d v.2⟩
    · exact ⟨fun _ => ret [], fun r _ => (unif Masks).map (((C (w.Fn td)).steps S (h (w.Fn td)) (res (w.Fn td))).att (i, r) ⟨[], r, r, false, r, 0, 0⟩ 0),
        fun _ _ v => (c v.1).elim, fun _ _ _ v => (c v.1).elim⟩
  · obtain ⟨x, r', v, rfl⟩ := hb td _ a
    rw [hT] at v ⊢
    exact ⟨v.1, sim_input S (h (w.Fn td)) (res (w.Fn td)) v.2 (by rw [(hC _).1, (hC _).2, hF]) r⟩
  · rw [ε, show 2 * (((Q * 8 : ℕ) : ℝ) * (δ + n0 * δ)) = 2 * (8 * Q) * (n0 + 1) * δ by push_cast; ring]
end StepInputs
#print axioms StepInputs.input_ledger
