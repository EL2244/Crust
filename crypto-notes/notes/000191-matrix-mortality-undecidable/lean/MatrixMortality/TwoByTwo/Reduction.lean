import MatrixMortality.TwoByTwo.Walk
import MatrixMortality.TwoByTwo.Order
import MatrixMortality.Background.Semigroups
import MatrixMortality.Background.Computing

/-!
# The reduction (Proposition 5.1)

For every machine with two counters, halting on input `n` is equivalent to each of four questions about the fixed set
`S` and the data `T`, `u`, `v`, which are computed from `N₀ = 2^n`.
-/

namespace MatrixMortality.TwoByTwo.Choices

open Complexity Matrix

variable {M : CounterMachine 2} (C : Choices M) {n N : ℕ}

/-- If the machine halts, the inner edges of a balanced complete path multiply to `T`. -/
theorem T_mem_of_halts (halts : M.Halts n) : C.T (2 ^ n) ∈ Subsemigroup.closure C.S := by
  obtain ⟨π, path, balanced⟩ := halts_iff_balanced.1 halts
  have diagonal := C.unwrapped_path (isPath_complete (Nat.two_pow_pos n) path)
  rw [← P_mul_product_mul_Q, displacement_of_balanced path balanced, balanced, map_zero, mul_zero] at diagonal
  exact mem_closure_image.2 ⟨π.reverse, by rintro empty; simp_all, by simpa using path.mem,
    mul_left_cancel (mul_right_cancel (diagonal.trans C.P_mul_T_mul_Q.symm))⟩

theorem form_T : C.u N ⬝ᵥ C.T N • C.v N = 0 := by
  rw [form_eq_zero_iff, P_mul_T_mul_Q, fixes_origin_iff]
  rfl

/-- If `uᵀ W v = 0` for some product `W`, even the empty one, then the machine halts. -/
theorem halts_of_form_eq_zero {W : GL (Fin 2) ℚ} (mem : W ∈ Submonoid.closure C.S)
    (zero : C.u (2 ^ n) ⬝ᵥ W • C.v (2 ^ n) = 0) : M.Halts n := by
  obtain ⟨l, inner, rfl⟩ : ∃ l, (∀ e ∈ l, e ∈ Inner M) ∧ C.product l = W := by
    refine Submonoid.closure_induction_right ⟨[], by simp⟩ ?_ mem
    rintro _ - _ ⟨e, he, rfl⟩ ⟨l, inner, rfl⟩
    exact ⟨e :: l, List.forall_mem_cons.2 ⟨he, inner⟩, C.product_cons⟩
  exact halts_iff_balanced.2 ⟨l, C.balanced_of_form_eq_zero (Nat.two_pow_pos n) inner zero⟩

/-- So any property of products that lies between `W = T` and `uᵀ W v = 0` asks whether the machine halts. -/
theorem halts_iff_exists {good : GL (Fin 2) ℚ → Prop} (of_T : good (C.T (2 ^ n)))
    (to_form : ∀ W, good W → C.u (2 ^ n) ⬝ᵥ W • C.v (2 ^ n) = 0) :
    M.Halts n ↔ ∃ W ∈ Subsemigroup.closure C.S, good W :=
  ⟨fun halts => ⟨_, C.T_mem_of_halts halts, of_T⟩,
    fun ⟨W, mem, h⟩ => C.halts_of_form_eq_zero ((Submonoid.closure_eq_one_union _).ge (.inr mem)) (to_form W h)⟩

/-- **Proposition 5.1, (a) ⇔ (b).** -/
theorem halts_iff_mem (n : ℕ) : M.Halts n ↔ C.T (2 ^ n) ∈ Subsemigroup.closure C.S := by
  simpa using C.halts_iff_exists (good := (· = C.T (2 ^ n))) rfl fun _ h => h ▸ C.form_T

/-- **Proposition 5.1, (a) ⇔ (c).** -/
theorem halts_iff_vector (n : ℕ) :
    M.Halts n ↔ ∃ W ∈ Subsemigroup.closure C.S, W • C.v (2 ^ n) = C.T (2 ^ n) • C.v (2 ^ n) :=
  C.halts_iff_exists rfl fun _ h => h ▸ C.form_T

/-- **Proposition 5.1, (a) ⇔ (d).** -/
theorem halts_iff_form (n : ℕ) : M.Halts n ↔ ∃ W ∈ Subsemigroup.closure C.S, C.u (2 ^ n) ⬝ᵥ W • C.v (2 ^ n) = 0 :=
  C.halts_iff_exists C.form_T fun _ h => h

/-- Part (d) on the projective line, where `Q(0)` is the line through `v`, and `P⁻¹(0)` is the kernel of `uᵀ`. -/
theorem halts_iff_point (n : ℕ) :
    M.Halts n ↔ ∃ W ∈ Subsemigroup.closure C.S, W • C.Q (2 ^ n) • origin = (C.P (2 ^ n))⁻¹ • origin := by
  simp only [C.halts_iff_form, form_eq_zero_iff, mul_smul, eq_inv_smul_iff]

/-- **Proposition 5.1, (a) ⇔ (e).** -/
theorem halts_iff_mortal (n : ℕ) : M.Halts n ↔ Mortal (Units.val '' C.S ∪ {vecMulVec (C.v (2 ^ n)) (C.u (2 ^ n))}) := by
  have products : _ = Submonoid.closure (Units.val '' C.S) := MonoidHom.map_mclosure (Units.coeHom _) C.S
  rw [mortal_iff_exists_product, ← products]
  constructor
  · exact fun halts => ⟨_, ⟨_, (Submonoid.closure_eq_one_union _).ge (.inr (C.T_mem_of_halts halts)), rfl⟩, C.form_T⟩
  · rintro ⟨_, ⟨W, mem, rfl⟩, zero⟩
    exact C.halts_of_form_eq_zero mem zero

/-! ## The data can be computed -/

theorem computable_P : TuringComputable C.P := by
  refine (ctime_of_val ?_).computable
  simp only [P, g, Units.val_mul, val_affine, last, μ, height_apply]
  computable

theorem computable_Q : TuringComputable C.Q := by
  refine (ctime_of_val ?_).computable
  simp only [Q, g, Units.val_mul, val_affine, first, μ, height_apply]
  computable

theorem computable_u : TuringComputable C.u := by unfold u; computable [C.computable_P]

theorem computable_v : TuringComputable C.v := by unfold v; computable [C.computable_Q]

theorem computable_T : TuringComputable C.T := by
  refine (ctime_of_val ?_).computable
  simp only [T, Units.val_mul, val_affine, μ, height_apply]
  computable [C.computable_P, C.computable_Q]

end MatrixMortality.TwoByTwo.Choices
