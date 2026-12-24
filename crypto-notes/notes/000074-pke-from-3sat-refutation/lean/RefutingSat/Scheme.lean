import RefutingSat.Main
import ThreeXors.Paper.General.Main

/-!
# The scheme of *Three XORs* is the one that is secure (Section 3)

Theorem 1.1 says that a scheme exists. Here the schemes are fixed first, and refutation enters only through the hypothesis
of their security theorem.
-/

namespace RefutingSat
open Complexity Cryptography Filter ThreeXors.Paper

/-- Our hint problem is that of the hypothesis. -/
theorem HintIsHard.hintIsHardAt {u L : ℕ} (hard : HintIsHard u L) : HintIsHardAt (2 ^ u) (2 ^ L) := by
  rintro A ⟨r, C, size, same⟩
  by_contra! solves
  refine hard ⟨r, C, size, fun ρ x => (solves ρ x).trans_eq ?_⟩
  simp only [hints_eq, Law.pr_eq, Law.ex_bind, ex_law, same]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun ω => Law.ex_congr _ fun z => ?_)
  have : hintInstance ρ x z = (ρ, fun i b => if b = x i then labels ρ x i else z i b) :=
    Prod.ext rfl (funext₃ fun i b j => (ite_apply (b = x i) (labels ρ x i) (z i b) j).symm)
  rw [this]

/-- The working form of the hypothesis gives the form in which *Three XORs* states it. -/
theorem hypothesis_of_strings {κ c₀ z L : ℕ} (s : Setting κ c₀) (h : Generic.Hypothesis κ s.W s.j z L) :
    s.Hypothesis z (2 ^ L) := by
  rw [Generic.Hypothesis, Generic.PadsAt, ← s.U_eq] at h
  refine ⟨?_, ?_, (hintIsHard_iff.2 h.2.2).hintIsHardAt⟩ <;> rw [Nat.cast_pow, Nat.cast_ofNat]
  · rw [← cast_inv, PadTree.hasPads_iff]
    exact h.1
  · exact shallow_of_hasWeakPrf (Pke.GeneralProof.shallowIn _ _ _ _ h.2.1)

theorem hypothesis_from_dense_formulas : HypothesisFromDenseFormulas := by
  intro κ κ_pos c₀
  obtain ⟨W, j, setting, polynomial, subexponential⟩ := exists_setting_at_levels (ε := 0.499) 3 c₀ (by norm_num) κ_pos
  refine ⟨⟨W, j, setting⟩, fun model => ⟨fun hard q => ?_, fun δ pos hard => ?_⟩⟩
  · exact (polynomial (fun c => dense_eq ▸ (hard c).inSomeModel) ((hints_from_dense_formulas model).1 hard) q).mono
      fun _ => hypothesis_of_strings ⟨W, j, setting⟩
  · obtain ⟨r, r_pos, holds⟩ := subexponential δ pos (dense_eq ▸ hard.inSomeModel)
      ((hints_from_dense_formulas model).2 δ pos hard)
    exact ⟨r, r_pos, holds.mono fun _ => hypothesis_of_strings ⟨W, j, setting⟩⟩

theorem scheme_from_dense_formulas : SchemeFromDenseFormulas := by
  intro κ κ_pos c₀ a₀ a E works
  obtain ⟨s, gives⟩ := hypothesis_from_dense_formulas κ κ_pos c₀
  refine ⟨s, fun model hard q => ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 ((gives model).1 hard (a * (q + s.U ^ 2))), eventually_ge_atTop c₀,
    (by growth : ∀ᶠ m : ℕ in atTop, q * m + 2 ≤ 2 ^ m)] with m holds isScale small
  refine ⟨isScale, works.secure ⟨s, m, isScale⟩ _ small fun z scale => ?_⟩
  have larger : m ≤ z := by
    obtain rfl | rfl : z = m ∨ z = s.U * m := by simpa using scale
    exacts [le_rfl, Nat.le_mul_of_pos_left m (s.j.two_pow_pos.trans_le s.two_pow_le_U)]
  exact (holds z larger).mono (Nat.two_pow_pos _)
    (Nat.pow_le_pow_right two_pos (le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ larger)))

end RefutingSat
