import ThreeXors.IndependentFactors.Shifts.Reduction.ValidErrorTerms

/-! # Combining two juntas

Cross terms and transfers test two juntas at once. The supports add up (`IsSel.both`), which is why the juntas may
double in size with each pass. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift.Ledger.IsSel

open Pke.Keys Finset

variable {S : Ledger} {s s' : Sel S.toSetting} {n n' : ℕ}

/-- The value of a junta depends only on the bits in its support. -/
theorem congr (h : S.IsSel s n) {c c' : S.Vec} (e : ∀ v ∈ s.S, c v = c' v) : s.f c = s.f c' := by
  rw [h.2 c, h.2 c']
  exact congrArg _ (funext fun v => ite_congr rfl (e v) fun _ => rfl)

/-- Testing an n-junta and an n'-junta is an (n + n')-junta. -/
theorem both (h : S.IsSel s n) (h' : S.IsSel s' n') (e e' : F2) : S.IsSel (s.both e s' e') (n + n') := by
  refine ⟨(card_union_le ..).trans (Nat.add_le_add h.1 h'.1), fun c => ?_⟩
  simp only [Sel.both]
  rw [h.congr (c := c) fun v hv => (ite_eq_left (mem_union_left s'.S hv)).symm,
    h'.congr (c := c) fun v hv => (ite_eq_left (mem_union_right s.S hv)).symm]
  rfl

end Pke.IndependentFactors.Shift.Ledger.IsSel
