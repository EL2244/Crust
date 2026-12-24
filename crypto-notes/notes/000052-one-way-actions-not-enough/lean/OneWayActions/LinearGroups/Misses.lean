import OneWayActions.LinearGroups.EasySubgroups
import Shared.LinearAlgebra.BlockDeterminant

/-!
# Lemmas 8.2 and 8.4, with uniform subspaces and the paper's constants

The kernel of a uniform matrix of full rank is a uniform subspace, so the bound of `Thin` for random matrices gives Lemma 8.4.
The file ends with the reason for hashing twice: the group of one linear hash meets a solvable group outside the identity.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix Module
open Fintype (card)

variable {E : Type} [Field E] {d k N : ℕ}

/-! ## Uniform subspaces -/

variable (E d k) in
/-- The subspaces of `Eᵈ` of codimension `k`. -/
abbrev OfCodimension : Type := {V : Submodule E (Fin d → E) // finrank E V = d - k}

instance : Nonempty (OfCodimension E d k) :=
  let ⟨b, independent⟩ := exists_linearIndependent_of_le_finrank (R := E) (M := Fin d → E) (n := d - k) (by simp)
  ⟨_, (finrank_span_eq_card independent).trans (Fintype.card_fin _)⟩

/-- Every such subspace is the kernel of a matrix of full rank. -/
theorem OfCodimension.exists_ker (le : k ≤ d) (V : OfCodimension E d k) :
    ∃ A : Matrix (Fin k) (Fin d) E, A.rank = card (Fin k) ∧ LinearMap.ker A.mulVecLin = V := by
  have dimension : finrank E V.1.perp = k := by rw [Submodule.finrank_perp, V.2, Fintype.card_fin]; omega
  obtain ⟨b, -, spans⟩ := V.1.perp.exists_linearIndependent_span_eq dimension
  have kernel : LinearMap.ker (of b).mulVecLin = V := by
    rw [← Submodule.perp_span_rows]
    exact (congrArg Submodule.perp spans).trans V.1.perp_perp
  refine ⟨of b, ?_, kernel⟩
  have := finrank_ker_mulVecLin (of b)
  have := (of b).rank_le_card_height
  rw [kernel, V.2] at *
  simp only [Fintype.card_fin] at *
  have := (of b).rank_le_card_width
  simp only [Fintype.card_fin] at *
  omega

/-- A change of basis. -/
def OfCodimension.comap (g : GL (Fin d) E) (V : OfCodimension E d k) : OfCodimension E d k :=
  ⟨V.1.comap g.val.mulVecLin, by
    have eq : V.1.comap g.val.mulVecLin = V.1.map (g⁻¹.val.mulVecLin) := by
      ext v
      refine ⟨fun mem => ⟨_, mem, by simp⟩, ?_⟩
      rintro ⟨w, mem, rfl⟩
      simpa using mem
    have injective : Function.Injective g⁻¹.val.mulVecLin := fun v w h => by
      simpa using congrArg (g.val *ᵥ ·) h
    rw [eq]
    exact (V.1.equivMapOfInjective _ injective).finrank_eq.symm.trans V.2⟩

variable [Fintype E]

instance : Finite (Submodule E (Fin d → E)) := Finite.of_injective _ SetLike.coe_injective

variable (E d k) in
/-- A uniform subspace of `Eᵈ` of codimension `k`. -/
def subspaces : Law (Submodule E (Fin d → E)) := law (Subtype.val : OfCodimension E d k → _)

theorem law_comap (g : GL (Fin d) E) : law (OfCodimension.comap g : OfCodimension E d k → _) = unif _ :=
  law_bijective <| Function.bijective_iff_has_inverse.2 ⟨OfCodimension.comap g⁻¹,
    fun V => Subtype.ext (Submodule.ext fun v => by simp [OfCodimension.comap]),
    fun V => Subtype.ext (Submodule.ext fun v => by simp [OfCodimension.comap])⟩

/-- In a random basis, the kernel of a matrix of full rank is a uniform subspace. -/
theorem law_ker_mul_unit (le : k ≤ d) {A : Matrix (Fin k) (Fin d) E} (full : A.rank = card (Fin k)) :
    (law fun g : GL (Fin d) E => LinearMap.ker (A * g.val).mulVecLin) = subspaces E d k := by
  have alike (V : OfCodimension E d k) : (law fun g : GL (Fin d) E => (V.comap g).1) =
      law fun g : GL (Fin d) E => LinearMap.ker (A * g.val).mulVecLin := by
    obtain ⟨A', full', kernel⟩ := V.exists_ker le
    obtain ⟨c, rfl⟩ := exists_eq_mul_unit_of_rank_eq_height full full'
    refine Eq.trans (law_congr fun g => ?_)
      (law_comp (law_mul_left c) fun g : GL (Fin d) E => LinearMap.ker (A * g.val).mulVecLin)
    rw [Units.val_mul, ← Matrix.mul_assoc, mulVecLin_mul, LinearMap.ker_comp, kernel]
    rfl
  calc _ = (unif (OfCodimension E d k)).bind fun V => law fun g : GL (Fin d) E => (V.comap g).1 :=
        ((Law.bind_congr _ alike).trans (Law.bind_const _ _)).symm
    _ = (unif (GL (Fin d) E)).bind fun g => law fun V : OfCodimension E d k => (V.comap g).1 := Law.bind_comm _ _ _
    _ = _ := (Law.bind_congr _ fun g => law_comp (law_comap g) Subtype.val).trans (Law.bind_const _ _)

/-- A wide uniform matrix almost always has full rank, so its kernel is almost a uniform subspace. -/
theorem ex_subspaces_le (wide : k + 5 ≤ d) {φ : Submodule E (Fin d → E) → ℝ} (nonneg : ∀ V, 0 ≤ φ V) :
    31 / 32 * (subspaces E d k).ex φ ≤ (unif (Matrix (Fin k) (Fin d) E)).ex fun A => φ (LinearMap.ker A.mulVecLin) := by
  classical
  have full : 31 / 32 ≤ (unif (Matrix (Fin k) (Fin d) E)).pr fun A => A.rank = card (Fin k) := by
    have := pr_rank_ne_le (E := E) (α := Fin k) (ν := Fin d) (g := 5) (by simpa using wide)
    rw [Law.pr_not] at this
    linarith
  calc _ ≤ ((unif (Matrix (Fin k) (Fin d) E)).pr fun A => A.rank = card (Fin k)) * (subspaces E d k).ex φ :=
        mul_le_mul_of_nonneg_right full (Law.ex_nonneg _ _ nonneg)
    _ = (unif (Matrix (Fin k) (Fin d) E)).ex fun A => if A.rank = card (Fin k) then (subspaces E d k).ex φ else 0 := by
        rw [Law.ex_ite, mul_zero, add_zero]
    _ ≤ (unif (Matrix (Fin k) (Fin d) E)).ex fun A =>
          (unif (GL (Fin d) E)).ex fun g => φ (LinearMap.ker (A * g.val).mulVecLin) := by
        refine Law.ex_mono _ fun A => ?_
        split_ifs with h
        · exact (congrArg (·.ex φ) (law_ker_mul_unit (by omega) h)).ge
        · exact Law.ex_nonneg _ _ fun _ => nonneg _
    _ = _ := (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun g =>
        ex_unif_comp (law_mul_unit g) fun A => φ (LinearMap.ker A.mulVecLin)).trans (Law.ex_const _ _))

/-! ## Lemma 8.4 -/

/-- **Lemma 8.4.** Let `B` be a uniform space of rows and `C` an independent uniform space of columns, both of codimension
`k`. The group `K` of the `γ` with `B (γ - 1) = 0` and `(γ - 1) C = 0` meets a right coset of a thin subgroup, outside
the identity, with probability at most `9 * Q ^ (-k)`. -/
theorem IsThin.pr_subspaces_meet_le {H : Subgroup (GL (Fin d) E)} (thin : IsThin H N)
    (small : (N : ℝ) ≤ card E ^ (4 * d / 5 : ℝ)) (γ₀ : GL (Fin d) E) (pos : 1 ≤ k) (wide : 120 * k ≤ d) :
    (((subspaces E d k).prod (subspaces E d k)).pr fun (B, C) => ∃ h ∈ H, h * γ₀ ≠ 1 ∧
      (∀ x ∈ B, x ᵥ* ((h * γ₀).val - 1) = 0) ∧ ∀ y ∈ C, ((h * γ₀).val - 1) *ᵥ y = 0) ≤ 9 / card E ^ k := by
  set Meets := fun B C : Submodule E (Fin d → E) => ∃ h ∈ H, h * γ₀ ≠ 1 ∧
    (∀ x ∈ B, x ᵥ* ((h * γ₀).val - 1) = 0) ∧ ∀ y ∈ C, ((h * γ₀).val - 1) *ᵥ y = 0
  have one : (1 : ℝ) ≤ card E := Nat.one_le_cast.2 Fintype.card_pos
  have real : (120 * k : ℝ) ≤ d := by exact_mod_cast wide
  have power : (0 : ℝ) < card E ^ k := by positivity
  -- The density `3 / 2 * Q ^ (-k)` is enough for the pattern.
  have dense : 2 * (card E : ℝ) ^ (49 * k - d / 2 : ℝ) < (3 / 2 / card E ^ k) ^ 7 := by
    have : (card E : ℝ) ^ (49 * k - d / 2 : ℝ) ≤ 1 / (card E ^ k) ^ 7 := by
      refine (Real.rpow_le_rpow_of_exponent_le one (z := -(k * 7 : ℕ)) (by push_cast; linarith)).trans_eq ?_
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast, pow_mul, one_div]
    have pos : (0 : ℝ) < 1 / (card E ^ k) ^ 7 := by positivity
    rw [div_pow, div_eq_mul_one_div ((3 / 2) ^ 7 : ℝ)]
    linarith
  have avoids : (card E ^ k * (N / card E ^ d) : ℝ) ≤ 1 / card E ^ k := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) power, one_mul]
    calc (card E ^ k * N * card E ^ k : ℝ) ≤ card E ^ k * card E ^ (4 * d / 5 : ℝ) * card E ^ k := by gcongr
      _ = card E ^ (k + 4 * d / 5 + k : ℝ) := by
        rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_natCast]
      _ ≤ card E ^ d := (Real.rpow_le_rpow_of_exponent_le one (by linarith)).trans_eq (Real.rpow_natCast _ _)
  have matrices : ((twoMatrices E k d).pr fun p => Meets (LinearMap.ker p.2.mulVecLin) (LinearMap.ker p.1.mulVecLin)) ≤
      8 / card E ^ k := by
    refine (Law.pr_mono _ ?_).trans ((thin.pr_low_rank_le γ₀ (by positivity) dense).trans ?_)
    · rintro ⟨A, B⟩ ⟨h, mem, ne, rows, columns⟩
      obtain ⟨Y, hY⟩ := (ker_mulVecLin_le_iff (A := A) (B := (h * γ₀).val - 1)).1 columns
      obtain ⟨Y', hY'⟩ := (ker_mulVecLin_le_iff (A := B) (B := ((h * γ₀).val - 1)ᵀ)).1 fun x mem =>
        (mulVec_transpose _ _).trans (rows x mem)
      obtain ⟨X, form⟩ := exists_eq_transpose_mul_mul hY hY'
      refine ⟨X, fun zero => ne (Units.ext (sub_eq_zero.1 (form.trans (by simp [zero])))), h, mem, ?_⟩
      rw [← form, add_sub_cancel]
    · have : (8 / card E ^ k : ℝ) = 4 * (3 / 2 / card E ^ k) + 2 * (1 / card E ^ k) := by ring
      linarith
  have first := ex_subspaces_le (E := E) (k := k) (d := d) (by omega)
    (φ := fun B => (subspaces E d k).pr (Meets B)) fun _ => Law.pr_nonneg _ _
  have second : 31 / 32 * ((unif (Matrix (Fin k) (Fin d) E)).ex fun B =>
      (subspaces E d k).pr (Meets (LinearMap.ker B.mulVecLin))) ≤ 8 / card E ^ k := by
    rw [← Law.ex_const_mul]
    refine le_trans (Law.ex_mono _ fun B => ex_subspaces_le (by omega) fun _ => ?_) ((Law.pr_prod' _ _ _).ge.trans matrices)
    split_ifs <;> norm_num
  have : (9 / card E ^ k : ℝ) = 9 / 8 * (8 / card E ^ k) := by ring
  have : (0 : ℝ) < 8 / card E ^ k := by positivity
  rw [Law.pr_prod]
  change ((subspaces E d k).ex fun B => (subspaces E d k).pr (Meets B)) ≤ _
  linarith

/-! ## Lemma 8.2 -/

/-- **Lemma 8.2.** For `d ≥ 120` the three kinds of subgroup are thin. The blocking vectors number at most `Q ^ (4 d / 5)`
even if each is counted twice, as a row and as a column. -/
theorem Copy.isThin_of_isEasy_of_le {F : Type} [Field F] [Fintype F] [Algebra F E] {e n : ℕ} (degree : e = 1 ∨ e = 2)
    (size : card E = card F ^ e) (C : Copy E F (n / e) n) (large : 120 ≤ n / e) {H : Subgroup (GL (Fin n) F)}
    (easy : IsEasy H) : ∃ N : ℕ, IsThin (H.comap C.embed) N ∧ (2 * N : ℝ) ≤ card E ^ (4 * (n / e : ℕ) / 5 : ℝ) := by
  have long : 120 ≤ n := large.trans (Nat.div_le_self n e)
  have linear : n ≤ 2 ^ (n / 4) := by
    have := Nat.lt_two_pow_self (n := n / 4 - 3)
    rw [show n / 4 = n / 4 - 3 + 3 by omega, pow_add]
    omega
  have sparse : n ^ 2 * card F ≤ 2 * card F ^ (3 * n / 4) :=
    calc n ^ 2 * card F ≤ (card F ^ (n / 4)) ^ 2 * card F :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (linear.trans (Nat.pow_le_pow_left Fintype.one_lt_card _)) 2)
      _ = card F ^ (n / 4 * 2 + 1) := by rw [← pow_mul, ← pow_succ]
      _ ≤ card F ^ (3 * n / 4) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
      _ ≤ 2 * card F ^ (3 * n / 4) := Nat.le_mul_of_pos_left _ two_pos
  refine ⟨_, C.isThin_of_isEasy easy sparse, ?_⟩
  have count : 2 * (2 * card F ^ (3 * n / 4)) ≤ card E ^ (4 * (n / e) / 5) :=
    calc 2 * (2 * card F ^ (3 * n / 4)) = 2 ^ 2 * card F ^ (3 * n / 4) := by ring
      _ ≤ card F ^ 2 * card F ^ (3 * n / 4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Fintype.one_lt_card 2)
      _ ≤ _ := by
        rw [size, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right Fintype.card_pos (by rcases degree with rfl | rfl <;> omega)
  have one : (1 : ℝ) ≤ card E := Nat.one_le_cast.2 Fintype.card_pos
  calc _ ≤ (card E : ℝ) ^ ((4 * (n / e) / 5 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast count
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (Nat.cast_div_le.trans_eq (by push_cast; rfl))

/-! ## One linear hash is not enough -/

omit [Fintype E]

variable (E d) in
/-- The group generated by the matrices that differ from the identity only in the last column, above the diagonal. -/
def lastColumn : Subgroup (GL (Fin (d + 1)) E) :=
  .closure {γ | ∃ u, u (Fin.last d) = 0 ∧ γ.val = 1 + vecMulVec u (Pi.single (Fin.last d) 1)}

theorem isSolvable_lastColumn : Group.IsSolvable (lastColumn E d) := by
  let commutative : CommGroup (lastColumn E d) := Subgroup.closureCommGroupOfComm <| by
    rintro γ ⟨u, hu, eq⟩ γ' ⟨u', hu', eq'⟩ _
    refine Units.ext ?_
    simp [eq, eq', add_mul, mul_add, vecMulVec_mul_vecMulVec, hu, hu', add_assoc, add_comm (vecMulVec u _)]
  exact Group.isSolvable_of_comm commutative.mul_comm

/-- **One linear hash fails.** If a space `B` of rows has codimension at least 2, then the group that fixes it pointwise
meets this solvable group outside the identity. -/
theorem exists_mem_lastColumn {B : Submodule E (Fin (d + 1) → E)} (codimension : finrank E B + 2 ≤ d + 1) :
    ∃ γ ∈ lastColumn E d, γ ≠ 1 ∧ ∀ x ∈ B, x ᵥ* γ.val = x := by
  let last : Fin (d + 1) → E := Pi.single (Fin.last d) 1
  have := B.finrank_add_finrank_perp
  obtain ⟨u, mem, ne, zero⟩ := (LinearMap.proj (R := E) (φ := fun _ : Fin (d + 1) => E)
    (Fin.last d)).exists_mem_ne_zero_map_eq_zero (S := B.perp) (by simp only [Fintype.card_fin, finrank_self] at *; omega)
  replace zero : u (Fin.last d) = 0 := zero
  have det : (1 + vecMulVec u last).det ≠ 0 := by simp [det_one_add_vecMulVec, last, zero]
  refine ⟨.mkOfDetNeZero _ det, Subgroup.subset_closure ⟨u, zero, rfl⟩, fun one => ne (funext fun i => ?_), fun x hx => ?_⟩
  · simpa [vecMulVec_apply, last] using congrFun (congrFun (left_eq_add.1 (congrArg Units.val one).symm) i) (Fin.last d)
  · change x ᵥ* (1 + vecMulVec u last) = x
    rw [vecMul_add, vecMul_one, vecMul_vecMulVec, Submodule.mem_perp.1 mem x hx, zero_smul, add_zero]

end OneWayActions.LinearGroups
