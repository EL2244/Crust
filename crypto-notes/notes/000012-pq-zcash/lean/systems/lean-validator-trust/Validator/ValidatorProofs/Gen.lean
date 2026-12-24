import Validator.ValidatorProofs.Dual
/-! GF(2^64) in F, and generators. -/
open Finset Polynomial Module IntermediateField
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator
theorem ze_mem64 : ∀ i < 64, ZE[i]! ∈ Sub 64 := by
  have a : ∀ i < 16, ZE[i]! ∈ Sub 64 := fun i h => by
    have := mem_Sub.mp (ze_mem i h)
    rw [mem_Sub, show 2 ^ 64 = 2 ^ 16 * 2 ^ 16 * 2 ^ 16 * 2 ^ 16 from rfl, pow_mul, pow_mul, pow_mul, this, this, this, this]
  have b : ∀ j < 4, ZE[16 * j]! ∈ Sub 64 := fun j h => F.toNat_inj (by
    rw [toNat_frob, ZE, arr_get]
    exact beq_iff_eq.mp (of_all (p := fun j => F.frobN (gN ZEN (16 * j)) 64 == gN ZEN (16 * j)) (by decide +kernel) h))
  intro i h
  rw [← Nat.div_add_mod i 16, ← ze_mul16 (by omega) (Nat.mod_lt _ (by decide))]
  exact mul_mem (b _ (by omega)) (a _ (Nat.mod_lt _ (by decide)))
noncomputable def ze64 : Basis (Fin 64) F2 (Sub 64) := subB (by decide) ZE ze_mem64 (li_le (by decide) ze_li)
theorem card64 : Fintype.card (Sub 64) = 2 ^ 64 := by rw [Module.card_fintype ze64]; simp
theorem card_off64 [DecidablePred (· ∉ Sub 64)] : #{x : F | x ∉ Sub 64} = 2 ^ 128 - 2 ^ 64 := by
  rw [← F.card, ← card64, ← Fintype.card_subtype_compl, Fintype.card_subtype]
/-- The upper half of the tower's bits vanishes on GF(2^64), and only there. -/
theorem phi_mem64 (a : F) : phi a ∈ Sub 64 ↔ a.hi = 0 := by
  refine ⟨fun h => ubit_ext fun i l => b2_inj ?_, fun h => ?_⟩
  · have := LinearMap.congr_fun (ze64.ext (f₁ := zeB.coord ⟨64 + i, by omega⟩ ∘ₗ (Sub 64).val.toLinearMap) (f₂ := 0) fun j => by
      have : (Sub 64).val.toLinearMap (ze64 j) = zeB (j.castLE (by decide)) := (subB_apply j).trans (zeB_apply (j.castLE (by decide))).symm
      rw [LinearMap.comp_apply, this, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Fin.ne_of_gt (by
        show j.1 < 64 + i; omega))]; rfl) ⟨_, h⟩
    rw [ubit_zero, show ubit a.hi i = a.bit (64 + i) by simp [F.bit]]
    exact (zeB_repr a ⟨64 + i, by omega⟩).symm.trans this
  · rw [phi, linMap, linN, sum_eq]
    refine sum_mem fun i _ => ?_
    split
    · refine ze_mem64 i (not_le.mp fun l => ?_)
      simp_all [F.bit, l.not_gt]
    · exact zero_mem _
theorem gen_iff {x : F} : F2⟮x⟯ = ⊤ ↔ x ∉ Sub 64 := by
  refine ⟨fun h m => ?_, fun h => ?_⟩
  · have : (phi ⟨0, 1⟩) ∈ Sub 64 := (adjoin_simple_le_iff.mpr m) (h ▸ mem_top)
    exact absurd ((phi_mem64 _).mp this) (by decide)
  · have a := finrank_mul_finrank F2 F2⟮x⟯ F
    rw [rankF] at a
    refine finrank_eq_one_iff_eq_top.mp (by_contra fun n => h ?_)
    obtain ⟨k, e⟩ : finrank F2 F2⟮x⟯ ∣ 64 := by
      have := Nat.le_of_dvd (by decide) (Dvd.intro_left _ a)
      generalize finrank F2 F2⟮x⟯ = d at *; generalize finrank F2⟮x⟯ F = c at *
      interval_cases c <;> first | omega | (obtain rfl : d = 128 / _ := (Nat.div_eq_of_eq_mul_left (by decide) a.symm).symm; decide)
    have := Fintype.ofFinite F2⟮x⟯
    have c := congrArg Subtype.val (FiniteField.pow_card_pow k (AdjoinSimple.gen F2 x))
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, ← pow_mul, ← e] at c
    exact c
/-- ClaimLayer.Theta's condition. -/
theorem deg_iff {x : F} : (minpoly F2 x).natDegree = finrank F2 F ↔ x ∉ Sub 64 :=
  (Field.primitive_element_iff_minpoly_natDegree_eq F2 x).symm.trans gen_iff
/-- PolyMultLevels.IsGenerator over any subfield. -/
theorem gen_of {n} {x : F} (h : x ∉ Sub 64) : (Sub n)⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top F2 (gen_iff.mpr h)
end ByteValidator
