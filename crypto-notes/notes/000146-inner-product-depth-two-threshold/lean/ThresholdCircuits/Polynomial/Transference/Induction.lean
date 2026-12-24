import ThresholdCircuits.Polynomial.Transference.Minkowski

/-!
# Transference, by induction on the dimension

A vector on which all short integer functionals vanish is close to the lattice. If the lattice has a short vector, we
divide by it. Otherwise there is a short integer functional, and we pass to its kernel. A change of basis first makes
the vector or the functional the first coordinate.
-/

noncomputable section

namespace ThresholdCircuits.Transference

open Matrix

variable {m : ℕ} {r s δ : ℝ}

/-- Every vector on which the integer functionals of norm at most `s` vanish is within `δ` of the lattice. -/
def Transfers (ν : Seminorm ℝ (Fin m → ℝ)) (s δ : ℝ) : Prop :=
  ∀ w, (∀ F, toReal F ∈ dualBall ν s → toReal F ⬝ᵥ w = 0) → ∃ z, ν (w - toReal z) ≤ δ

theorem Transfers.mono {ν : Seminorm ℝ (Fin m → ℝ)} {s' δ' : ℝ} (h : Transfers ν s δ) (hs : s ≤ s') (hδ : δ ≤ δ') :
    Transfers ν s' δ' := fun w hw => (h w fun F hF => hw F (dualBall_mono hs hF)).imp fun _ hz => hz.trans hδ

/-! ## Changes of basis -/

/-- An integer matrix, as a map of real vectors. -/
def realMap (A : Matrix (Fin m) (Fin m) ℤ) : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ := (A.map (Int.castRingHom ℝ)).mulVecLin

theorem toReal_mulVec (A : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) : toReal (A *ᵥ z) = realMap A (toReal z) :=
  funext ((Int.castRingHom ℝ).map_mulVec A z)

theorem realMap_dotProduct (A : Matrix (Fin m) (Fin m) ℤ) (F x : Fin m → ℝ) : realMap A F ⬝ᵥ x = F ⬝ᵥ realMap Aᵀ x := by
  simp only [realMap, mulVecLin_apply, transpose_map, dotProduct_mulVec, vecMul_transpose]

theorem realMap_realMap {A B : Matrix (Fin m) (Fin m) ℤ} (h : A * B = 1) (x : Fin m → ℝ) :
    realMap A (realMap B x) = x := by
  simp only [realMap, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, h]
  simp

/-- Transference does not depend on the basis of the lattice. -/
theorem Transfers.of_comp {ν : Seminorm ℝ (Fin m → ℝ)} {A B : Matrix (Fin m) (Fin m) ℤ} (inverse : A * B = 1)
    (h : Transfers (ν.comp (realMap A)) s δ) : Transfers ν s δ := fun w hw => by
  have dot (F x) : toReal (Bᵀ *ᵥ F) ⬝ᵥ x = toReal F ⬝ᵥ realMap B x := by
    rw [toReal_mulVec, realMap_dotProduct, transpose_transpose]
  obtain ⟨z, hz⟩ := h (realMap B w) fun F hF => (dot F w).symm.trans <| hw _ fun x => by
    simpa [dot, realMap_realMap inverse] using hF (realMap B x)
  exact ⟨A *ᵥ z, by simpa [toReal_mulVec, realMap_realMap inverse] using hz⟩

/-- By the Smith normal form, a nonzero integer vector is a multiple of the first vector of some basis. -/
theorem exists_change_of_basis {v : Fin (m + 1) → ℤ} (hv : v ≠ 0) : ∃ A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
    A * B = 1 ∧ ∃ t : ℝ, |t| ≤ 1 ∧ vecCons 1 0 = t • realMap B (toReal v) := by
  let standard := Pi.basisFun ℤ (Fin (m + 1))
  obtain ⟨n, smith⟩ := (ℤ ∙ v).smithNormalForm standard
  obtain rfl : n = 1 := by
    simpa using (Module.finrank_eq_card_basis smith.bN).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton ℤ _ v hv).finrank_eq.symm
  let b := smith.bM.reindex (Equiv.swap 0 (smith.f 0))
  have axis : ⇑(b.repr v) = vecCons (b.repr v 0) 0 := funext <| Fin.cases rfl fun i => by
    simpa [b] using smith.repr_eq_zero_of_notMem_range ⟨v, Submodule.mem_span_singleton_self v⟩
      (i := Equiv.swap 0 (smith.f 0) i.succ) (by simp [eq_comm (a := smith.f 0), Equiv.swap_apply_eq_iff])
  generalize b.repr v 0 = k at axis
  have hk : k ≠ 0 := fun zero => hv (by simpa [zero] using axis)
  refine ⟨standard.toMatrix b, b.toMatrix standard, standard.toMatrix_mul_toMatrix_flip b, (k : ℝ)⁻¹, ?_, ?_⟩
  · exact (abs_inv _).trans_le (inv_le_one_of_one_le₀ (mod_cast Int.one_le_abs hk))
  · rw [← toReal_mulVec, show b.toMatrix standard *ᵥ v = b.repr v from standard.toMatrix_mulVec_repr b v, axis]
    simp [hk]

/-! ## Lowering the dimension -/

section
variable {ν : Seminorm ℝ (Fin (m + 1) → ℝ)} (ih : ∀ ν : Seminorm ℝ (Fin m → ℝ), Transfers ν s δ) (hs : 0 ≤ s)
include ih hs

/-- Divide by a short first axis. Lifting an approximation back costs one rounding along that axis. -/
theorem transfers_of_short_axis (hr : 0 < r) (short : ν (vecCons 1 0) ≤ r) : Transfers ν s (δ + r) := by
  intro w hw
  let axis : Submodule ℝ (Fin (m + 1) → ℝ) := ℝ ∙ vecCons 1 0
  have project (x) : restrict (modulo ν axis) (vecTail x) ≤ ν x :=
    (modulo_le (axis.smul_mem (-vecHead x) (Submodule.mem_span_singleton_self _))).trans (by simp)
  obtain ⟨z, hz⟩ := ih (restrict (modulo ν axis)) (vecTail w) fun F hF => by
    simpa using hw (vecCons 0 F) fun x => by simpa using (hF _).trans (mul_le_mul_of_nonneg_left (project x) hs)
  obtain ⟨_, mem, close⟩ := modulo_lt_iff.1 (hz.trans_lt (lt_add_of_pos_right δ (half_pos hr)))
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 mem
  let a := vecHead w + t
  refine ⟨vecCons (round a) z, ?_⟩
  calc _ = ν (vecCons 0 (vecTail w - toReal z) - t • vecCons 1 0 + (a - round a) • vecCons 1 0) :=
        congrArg ν (by simp [a]; ring)
    _ ≤ δ + r / 2 + |a - round a| * ν (vecCons 1 0) :=
      (map_add_le_add ..).trans (add_le_add close.le (map_smul_eq_mul ..).le)
    _ ≤ δ + r := by grw [abs_sub_round, short]; linarith

/-- Pass to the kernel of a short first coordinate. Extending a functional from there costs one rounding. -/
theorem transfers_of_short_coordinate (hr : 0 ≤ r) (short : vecCons 1 0 ∈ dualBall ν r) : Transfers ν (s + r) δ := by
  intro w hw
  have first : vecHead w = 0 := by simpa using hw (vecCons 1 0) (by simpa using dualBall_mono (by linarith) short)
  obtain ⟨z, hz⟩ := ih (restrict ν) (vecTail w) fun F hF => by
    obtain ⟨a, ha⟩ := exists_cons_mem_dualBall hs hF
    have cost : s + |round a - a| * r ≤ s + r := by grw [abs_sub_comm, abs_sub_round]; linarith
    simpa [first] using hw (vecCons (round a) F) <| by
      simpa using dualBall_mono cost (add_mem_dualBall ha (smul_mem_dualBall short _))
  exact ⟨vecCons 0 z, by simpa [first] using hz⟩

end

/-- **Transference.** -/
theorem transfers (ν : Seminorm ℝ (Fin m → ℝ)) : Transfers ν (2 * m ^ 2) (2 * m ^ 2) := by
  induction m with
  | zero => exact fun w _ => ⟨0, by simp [Subsingleton.elim w 0, -Matrix.zero_empty]⟩
  | succ m ih =>
    have same : (2 * m ^ 2 : ℝ) ≤ 2 * (m + 1 : ℕ) ^ 2 := by gcongr; omega
    have more : (2 * m ^ 2 + 2 * (m + 1 : ℕ) : ℝ) ≤ 2 * (m + 1 : ℕ) ^ 2 := mod_cast by lia
    obtain ⟨v, hv, short⟩ | ⟨v, hv, short⟩ := short_vector_or_functional m.succ_ne_zero ν <;>
      obtain ⟨A, B, inverse, t, ht, axis⟩ := exists_change_of_basis hv
    · refine .of_comp inverse ((transfers_of_short_axis ih (by positivity) (by positivity) ?_).mono same more)
      grw [axis, map_smul_eq_mul, Seminorm.comp_apply, realMap_realMap inverse, Real.norm_eq_abs, ht, one_mul, short]
    · refine .of_comp (A := Bᵀ) (B := Aᵀ) (by rw [← transpose_mul, inverse, transpose_one])
        ((transfers_of_short_coordinate ih (by positivity) (by positivity) fun x => ?_).mono more same)
      grw [axis, smul_dotProduct, smul_eq_mul, abs_mul, ht, one_mul, realMap_dotProduct]
      exact short _

end ThresholdCircuits.Transference
