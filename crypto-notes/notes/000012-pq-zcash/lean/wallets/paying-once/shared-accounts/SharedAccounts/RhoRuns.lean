import LedgerRules.SafeAcct
/-! Runs of cells that share one rho, and the rho of an opened cell. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
theorem run_good {W : Type} (G : Nat → Prop) (rho : Nat → W) (owed : Nat → Bool) (c : Nat)
    (up : ∀ j ≤ c, owed j = false → G j ∨ ∃ i, j = i + 1 ∧ owed i = false ∧ rho j = rho i)
    (down : ∀ j < c, owed j = true → rho (j + 1) = rho j) (last : owed c = false) :
    ∀ k ≤ c, ∃ j ≤ c, G j ∧ ∀ i, (j ≤ i ∧ i ≤ k ∨ k ≤ i ∧ i ≤ j) → rho i = rho k := by
  have u : ∀ k ≤ c, owed k = false → ∃ j ≤ k, G j ∧ ∀ i, j ≤ i → i ≤ k → rho i = rho k := by
    intro k; induction k with
    | zero => intro a b; rcases up 0 a b with h | ⟨_, h, _⟩; exact ⟨0, .refl, h, fun i _ _ => by rw [show i = 0 by omega]⟩; omega
    | succ k ih =>
      intro a b; rcases up _ a b with h | ⟨i, h, e, r⟩
      · exact ⟨_, .refl, h, fun i _ _ => by rw [show i = k + 1 by omega]⟩
      · cases h; obtain ⟨j, l, g, f⟩ := ih (by omega) e
        exact ⟨j, by omega, g, fun i x y => if q : i = k + 1 then by rw [q] else (f i x (by omega)).trans r.symm⟩
  have v : ∀ k ≤ c, owed k = false → ∃ j ≤ c, G j ∧ ∀ i, (j ≤ i ∧ i ≤ k ∨ k ≤ i ∧ i ≤ j) → rho i = rho k := fun k a b =>
    let ⟨j, l, g, f⟩ := u k a b; ⟨j, by omega, g, fun i x => f i (by omega) (by omega)⟩
  intro k hk
  induction e : c - k generalizing k with
  | zero => exact v k hk (by rw [show k = c by omega]; exact last)
  | succ n ih =>
    cases w : owed k with
    | false => exact v k hk w
    | true =>
      obtain ⟨j, l, g, f⟩ := ih (k + 1) (by omega) (by omega)
      exact ⟨j, l, g, fun i x => if q : i = k then by rw [q] else (f i (by omega)).trans (down k (by omega) w)⟩
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W}
variable (c : Cx o P D) (h : BOk Au N Sg D z)
include c h
theorem BOk.opens {j} {l : Lk W} (e : z.b.As[j]? = some (l.cell (val o) P)) (k : linkC o P l ⊆ D) : l.rho = (z.vw j).rho := by
  have lt : j < z.c := (List.getElem?_eq_some_iff.1 e).1
  have g := h.lkC lt
  exact congrArg (·.rho) (c.link k g.2.1 (by rw [← g.2.2, WB.A, getD_eq_getElem?_getD, e]; rfl))
end LedgerRules.Safe
