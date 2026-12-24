import Choiceless.GridFamilies
/-! Every quotient of `H` is a `p`-group, and has class two if the boundary of some face survives in it. -/
namespace Choiceless.H

variable {p m : ℕ} {Q : Type} [Group Q] {ρ : H p m →* Q}

theorem exists_pow_eq (g : H p m) (n : ℕ) : ∃ φ, g ^ n = ⟨n • g.a, n • g.b, φ⟩ := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero, zero_nsmul, zero_nsmul, one_def]⟩
  | succ n ih =>
    obtain ⟨φ, ih⟩ := ih
    rw [pow_succ, ih, succ_nsmul, succ_nsmul]
    exact ⟨_, rfl⟩

/-- The `p`th power of a triple is a translation, and the `p`th power of a translation is 1. -/
theorem pow_sq_eq_one (g : H p m) : g ^ p ^ 2 = 1 := by
  obtain ⟨φ, h⟩ := exists_pow_eq g p
  have translation : g ^ p = T φ := by rw [h, ZModModule.char_nsmul_eq_zero, ZModModule.char_nsmul_eq_zero]; rfl
  rw [pow_two, pow_mul, translation, ← T.map_nsmul_eq_pow, ZModModule.char_nsmul_eq_zero, T.map_zero_eq_one]

theorem isPGroup_quotient (onto : Function.Surjective ρ) : IsPGroup p Q :=
  IsPGroup.of_surjective (fun g => ⟨2, pow_sq_eq_one g⟩) ρ onto

theorem nilpotencyClass_quotient (onto : Function.Surjective ρ) {f : Face m} (survives : ρ (T (f.boundary p)) ≠ 1) :
    Group.nilpotencyClass Q = 2 := by
  -- Commutators are translations, and so lie in the center.
  have central : Subgroup.upperCentralSeries Q 2 = ⊤ := (Subgroup.eq_top_iff' _).2 <| by
    simp only [Subgroup.mem_upperCentralSeries_succ_iff (n := 1), Subgroup.upperCentralSeries_one,
      Subgroup.mem_center_iff, onto.forall, ← map_commutatorElement, H.commutator]
    exact fun g h k => by rw [← map_mul, ← map_mul, T_central]
  have : Group.IsNilpotent Q := ⟨2, central⟩
  refine (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 central).eq_of_not_lt fun lt => survives ?_
  -- In an abelian quotient the boundary of a face, which is a commutator, would vanish.
  have := Group.IsNilpotent.nilpotencyClass_le_one_iff.1 (Nat.le_of_lt_succ lt)
  rw [← boundary₂_single, ← mul_one (Pi.single f 1), ← commutator_U_V, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, mul_comm']

end Choiceless.H
