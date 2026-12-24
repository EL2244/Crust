import Lueck.Groups.Walks
import Lueck.Nullity.Chains

/-!
# The congruence subgroups

Distinct walks have distinct matrices, so the subgroups `Nₘ` form a residual chain. Their indices are powers of `p`, and
`N₂ = H`.
-/

noncomputable section

open Polynomial Monoid Multiplicative

namespace Lueck.Setting

variable {S : Setting}

theorem toMatrix_u₁ (t : S.F) : (S.toMatrix (S.u₁ t)).val = !![1, C (t ^ S.h) * X; 0, 1] := rfl

theorem toMatrix_u₂ (t : S.F) : (S.toMatrix (S.u₂ t)).val = !![1, 0; C t * X, 1] := rfl

/-! ## The product is free -/

/-- Apply an alternating word to the vector `(1, 1)`. Each letter makes one coordinate overtake the other in degree, so
the result shows which factor the first letter comes from. -/
theorem alternating_degrees {w : List (Multiplicative S.F ⊕ Multiplicative S.F)} (hw : Coprod.IsAlternating w) :
    ∃ P Q : S.F[X], (S.toMatrix (w.map (Sum.elim Coprod.inl Coprod.inr)).prod).val.mulVec ![1, 1] = ![P, Q] ∧
      P ≠ 0 ∧ Q ≠ 0 ∧
      (Q.natDegree < P.natDegree ↔ ∃ l ∈ w.head?, l.isLeft = true) ∧
      (P.natDegree < Q.natDegree ↔ ∃ l ∈ w.head?, l.isLeft = false) := by
  have overtake {P Q : S.F[X]} {a : S.F} (ha : a ≠ 0) (hQ : Q ≠ 0) (h : ¬Q.natDegree < P.natDegree) :
      Q.natDegree < (P + C a * X * Q).natDegree := by
    have : (C a * X * Q).natDegree = Q.natDegree + 1 := by rw [mul_assoc, natDegree_C_mul ha, natDegree_X_mul hQ]
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> omega
  induction w with
  | nil => exact ⟨1, 1, by simp⟩
  | cons l w ih =>
    obtain ⟨hl, next, hw⟩ := Coprod.isAlternating_cons.1 hw
    obtain ⟨P, Q, e, hP, hQ, left, right⟩ := ih hw
    rw [List.map_cons, List.prod_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e]
    obtain t | t := l
    · have lt := overtake (a := t.toAdd ^ S.h) (pow_ne_zero _ fun h => hl.1 (congrArg _ h)) hQ
        fun h => let ⟨l, hl, e⟩ := left.1 h; next l hl e.symm
      refine ⟨_, Q, ?_, ne_zero_of_natDegree_gt lt, hQ, iff_of_true lt (by simp), iff_of_false lt.asymm (by simp)⟩
      refine (congrArg (Matrix.mulVec · _) (toMatrix_u₁ t.toAdd)).trans ?_
      ext1 i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    · have lt := overtake (a := t.toAdd) (fun h => hl.2 (congrArg _ h)) hP
        fun h => let ⟨l, hl, e⟩ := right.1 h; next l hl e.symm
      refine ⟨P, _, ?_, hP, ne_zero_of_natDegree_gt lt, iff_of_false lt.asymm (by simp), iff_of_true lt (by simp)⟩
      refine (congrArg (Matrix.mulVec · _) (toMatrix_u₂ t.toAdd)).trans ?_
      ext1 i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, add_comm]

theorem toMatrix_injective : Function.Injective S.toMatrix := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨w, hw, rfl⟩ := Coprod.exists_isAlternating g
  obtain ⟨P, Q, e, -, -, left, right⟩ := alternating_degrees hw
  rw [hg, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at e
  obtain rfl : 1 = P := congrFun e 0
  obtain rfl : 1 = Q := congrFun e 1
  obtain _ | ⟨t | t, w⟩ := w
  · rfl
  · simp at left
  · simp at right

/-! ## Expansion in powers of `z` -/

/-- The coefficient of `z ^ k` in the matrix of a walk. -/
def term (g : S.G) (k : ℕ) : Matrix (Fin 2) (Fin 2) S.F := (S.toMatrix g).val.map (coeff · k)

@[simp] theorem term_zero (g : S.G) : term g 0 = 1 := by
  have mul (g g' : S.G) : term (g * g') 0 = term g 0 * term g' 0 := by ext; simp [term, Matrix.mul_apply]
  induction g using walk_induction with
  | one => ext i j; fin_cases i <;> fin_cases j <;> simp [term]
  | row g t ih => rw [mul, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [term, toMatrix_u₁]
  | column g t ih => rw [mul, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [term, toMatrix_u₂]

@[simp] theorem term_one_succ (k : ℕ) : term (1 : S.G) (k + 1) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [term, coeff_one]

theorem term_mul_u₁ (g : S.G) (t : S.F) (k : ℕ) :
    term (g * S.u₁ t) (k + 1) = term g (k + 1) + term g k * !![0, t ^ S.h; 0, 0] := by
  ext i j; fin_cases j <;> simp [term, toMatrix_u₁, Matrix.mul_apply, ← mul_assoc, add_comm, -map_pow]

theorem term_mul_u₂ (g : S.G) (t : S.F) (k : ℕ) :
    term (g * S.u₂ t) (k + 1) = term g (k + 1) + term g k * !![0, 0; t, 0] := by
  ext i j; fin_cases j <;> simp [term, toMatrix_u₂, Matrix.mul_apply, ← mul_assoc]

/-- The linear term records the position. -/
theorem term_one (g : S.G) : term g 1 = !![0, x g ^ S.h; y g, 0] := by
  induction g using walk_induction with
  | one => ext i j; fin_cases i <;> fin_cases j <;> simp [S.h_ne_zero]
  | row g t ih => rw [term_mul_u₁, ih]; simp [add_pow_h]
  | column g t ih => rw [term_mul_u₂, ih]; simp

theorem reduction_eq_iff {g g' : S.G} {m : ℕ} : S.reduction m g = S.reduction m g' ↔ ∀ k < m, term g k = term g' k := by
  simp only [Matrix.SpecialLinearGroup.ext_iff, ← Matrix.ext_iff]
  have (i j : Fin 2) : S.reduction m g i j = S.reduction m g' i j ↔ ∀ k < m, term g k i j = term g' k i j :=
    AdjoinRoot.mk_eq_mk.trans (X_pow_dvd_iff.trans (by simp only [coeff_sub, sub_eq_zero]; rfl))
  simp only [this]
  exact ⟨fun h k hk i j => h i j k hk, fun h i j k hk => h k hk i j⟩

theorem mem_N {g : S.G} {m : ℕ} : g ∈ S.N m ↔ ∀ k < m, term g k = term 1 k := by
  rw [← reduction_eq_iff, map_one, MonoidHom.mem_ker]

theorem mk_eq_mk_iff {g g' : S.G} {m : ℕ} : (g : S.G ⧸ S.N m) = g' ↔ S.reduction m g = S.reduction m g' :=
  QuotientGroup.eq.trans ((MonoidHom.eq_iff _).symm.trans eq_comm)

theorem N_antitone : Antitone S.N := fun _ _ h _ hg => mem_N.2 fun k hk => mem_N.1 hg k (hk.trans_le h)

theorem N_two : S.N 2 = S.H := by
  ext g
  rw [mem_N, mem_H, Nat.forall_lt_succ_right, term_one, term_one]
  simp [S.h_ne_zero]

theorem N_le_H {m : ℕ} (hm : 2 ≤ m) : S.N m ≤ S.H := (N_antitone hm).trans N_two.le

/-! ## The chain -/

instance (m : ℕ) : Finite (AdjoinRoot (X ^ m : S.F[X])) :=
  have := (monic_X_pow (R := S.F) m).finite_adjoinRoot
  Module.finite_of_finite S.F

instance (m : ℕ) : (S.N m).FiniteIndex := Subgroup.finiteIndex_ker _

/-- Every `G / Nₘ` is a `p`-group, because `(1 + z A) ^ p ^ m = 1 + z ^ p ^ m A ^ p ^ m`. -/
theorem hasPowerIndex_N (m : ℕ) : HasPowerIndex S.p (S.N m) := by
  refine HasPowerIndex.iff_pow_mem.2 fun g => ⟨m, mem_N.2 fun k hk => ?_⟩
  have (i j : Fin 2) : X ∣ (S.toMatrix g).val i j - (S.toMatrix 1).val i j :=
    X_dvd_iff.2 ((coeff_sub ..).trans (sub_eq_zero.2 (congrFun₂ ((term_zero g).trans (term_zero 1).symm) i j)))
  choose A hA using this
  have := charP_of_injective_algebraMap (algebraMap S.F (Matrix (Fin 2) (Fin 2) S.F[X])).injective S.p
  have e : (S.toMatrix g).val = 1 + (X : S.F[X]) • Matrix.of A := by ext1 i j; simp [← hA]
  have lt : ¬S.p ^ m ≤ k := (hk.trans (Nat.lt_pow_self S.prime.out.one_lt)).not_ge
  rw [term, map_pow, Matrix.SpecialLinearGroup.coe_pow, e, add_pow_char_pow_of_commute _ _ (Commute.one_left _),
    _root_.smul_pow]
  ext i j
  simp [term, coeff_X_pow_mul', lt]

variable (S) in
/-- The congruence subgroups of `G`. -/
def congruenceSubgroups : ResidualChain S.G where
  term := S.N
  normal _ := inferInstance
  finiteIndex _ := inferInstance
  antitone := N_antitone
  iInf_eq_bot := (Subgroup.eq_bot_iff_forall _).2 fun g hg => toMatrix_injective <| by
    ext i j k
    exact congrFun₂ (mem_N.1 (Subgroup.mem_iInf.1 hg (k + 1)) k k.lt_succ_self) i j

end Lueck.Setting
