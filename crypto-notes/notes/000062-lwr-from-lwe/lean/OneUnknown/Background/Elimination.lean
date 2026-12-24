import OneUnknown.Background.Samples
import Shared.LinearAlgebra.Estimates

/-!
# Gaussian elimination modulo `q`

Given `g + n` rows of length `n`, elimination looks for `n` of them that form an invertible matrix, and inverts it. For
each column in turn it brings a row with a unit entry to the top, and clears the column below it. We show that it is
correct, count its steps, and find the exact probability that it succeeds on a uniform matrix, which is equation (7.1).
-/

noncomputable section
namespace OneUnknown
open Matrix Function

variable {N n g q c : ℕ} {α : Type}

/-! ## Bringing a unit to the front -/

/-- An order of the entries of `v` that begins with the first unit, if there is one. The unit rises as in bubble
sort. -/
def pivotOrder : {N : ℕ} → (Fin (N + 1) → ZMod q) → Fin (N + 1) → Fin (N + 1)
  | 0, _ => id
  | _ + 1, v =>
    Fin.cons 0 (Fin.succ ∘ pivotOrder (Fin.tail v)) ∘ if isUnit (v 0) then id else Equiv.swap 0 1

def reorder (v : Fin (N + 1) → ZMod q) (x : Fin (N + 1) → α) : Fin (N + 1) → α := x ∘ pivotOrder v

theorem cons_zero_injective {f : Fin n → Fin N} (h : Injective f) :
    Injective (Fin.cons 0 (Fin.succ ∘ f) : Fin (n + 1) → Fin (N + 1)) :=
  Fin.cons_injective_of_injective (by simp) ((Fin.succ_injective N).comp h)

theorem pivotOrder_injective (v : Fin (N + 1) → ZMod q) : Injective (pivotOrder v) := by
  induction N with
  | zero => exact injective_id
  | succ N ih => exact (cons_zero_injective (ih _)).comp (by split_ifs; exacts [injective_id, Equiv.injective _])

theorem isUnit_pivot (v : Fin (N + 1) → ZMod q) : IsUnit (v (pivotOrder v 0)) ↔ HasUnit v := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨j, unit⟩ => ?_⟩
  induction N with
  | zero => rwa [Fin.fin_one_eq_zero j] at unit
  | succ N ih =>
    by_cases first : IsUnit (v 0)
    · simpa [pivotOrder, first] using first
    · cases j using Fin.cases with
      | zero => contradiction
      | succ j => simpa [pivotOrder, first, Fin.tail] using ih (Fin.tail v) ⟨j, unit⟩ j unit

theorem reorder_steps [NeZero q] [Data α] [Residues q α c] :
    Computes q (fun x : (Fin (N + 1) → ZMod q) × (Fin (N + 1) → α) => reorder x.1 x.2) (N * (2 * c + 4)) := by
  induction N with
  | zero => exact Computes.input.snd.mono (Nat.zero_le _)
  | succ N ih =>
    refine .congr (f := fun x =>
      let y := reorder (Fin.tail x.1) (Fin.tail x.2)
      let first := isUnit (x.1 0)
      Fin.cons (if first then x.2 0 else y 0) (Fin.cons (if first then y 0 else x.2 0) (Fin.tail y)))
      (by program [ih]; cost) fun x => funext fun i => ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i <;> by_cases first : IsUnit (x.1 0) <;>
      simp [reorder, pivotOrder, first, Fin.tail, Equiv.swap_apply_of_ne_of_ne, Fin.succ_succ_ne_one]

/-! ## The algorithm -/

def pivoted (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q) :=
  of (reorder (A · 0) fun i => A i)

/-- The multiple of the top row that clears the first entry of each other row. -/
def multiplier (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) (i : Fin N) : ZMod q :=
  A i.succ 0 * Ring.inverse (A 0 0)

/-- What is left of the other rows. -/
def schur (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) : Matrix (Fin N) (Fin n) (ZMod q) :=
  of fun i j => A i.succ j.succ - multiplier A i * A 0 j.succ

/-- The inverse of a matrix, from its top row, its multipliers and the inverse of what is left. -/
def backSubstitute (top : Fin (n + 1) → ZMod q) (c : Fin n → ZMod q) (B : Matrix (Fin n) (Fin n) (ZMod q)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod q) :=
  let lower : Fin n → Fin (n + 1) → ZMod q := fun i => Fin.cons (-(B i ⬝ᵥ c)) (B i)
  of (Fin.cons (Ring.inverse (top 0) • (Pi.single 0 1 - Fin.tail top ᵥ* of lower)) lower)

structure Elimination (N n q : ℕ) where
  /-- Whether every column had a unit to pivot on. -/
  succeeded : Bool
  /-- The rows that were chosen. -/
  rows : Fin n → Fin N
  /-- The inverse of the matrix that they form. -/
  inverse : Matrix (Fin n) (Fin n) (ZMod q)

def eliminate : {n : ℕ} → Matrix (Fin (g + n)) (Fin n) (ZMod q) → Elimination (g + n) n q
  | 0, _ => ⟨true, Fin.elim0, 0⟩
  | n + 1, A =>
    let A' := pivoted (N := g + n) A
    let rest := eliminate (schur A')
    { succeeded := isUnit (A' 0 0) && rest.succeeded
      rows := pivotOrder (N := g + n) (A · 0) ∘ Fin.cons 0 (Fin.succ ∘ rest.rows)
      inverse := backSubstitute (A' 0) (multiplier A' ∘ rest.rows) rest.inverse }

/-! ## It is correct -/

theorem eliminate_rows_injective (A : Matrix (Fin (g + n)) (Fin n) (ZMod q)) : Injective (eliminate A).rows := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (pivotOrder_injective _).comp (cons_zero_injective (ih _))

theorem backSubstitute_solves (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) (rows : Fin n → Fin N)
    {B : Matrix (Fin n) (Fin n) (ZMod q)} (unit : IsUnit (A 0 0)) (solves : ∀ s, B *ᵥ ((schur A *ᵥ s) ∘ rows) = s)
    (s : Fin (n + 1) → ZMod q) :
    backSubstitute (A 0) (multiplier A ∘ rows) B *ᵥ ((A *ᵥ s) ∘ Fin.cons 0 (Fin.succ ∘ rows)) = s := by
  set y : Fin (n + 1) → ZMod q := (A *ᵥ s) ∘ Fin.cons 0 (Fin.succ ∘ rows)
  have cancel := Ring.inverse_mul_cancel _ unit
  have entry (i) : (A *ᵥ s) i = A i 0 * s 0 + Fin.tail (A i) ⬝ᵥ Fin.tail s := Fin.sum_univ_succ _
  have cleared : Fin.tail y = (schur A *ᵥ Fin.tail s) ∘ rows + y 0 • (multiplier A ∘ rows) := funext fun i => by
    show (A *ᵥ s) (rows i).succ =
      (Fin.tail (A (rows i).succ) - multiplier A (rows i) • Fin.tail (A 0)) ⬝ᵥ Fin.tail s +
        (A *ᵥ s) 0 * multiplier A (rows i)
    rw [entry, entry, sub_dotProduct, smul_dotProduct, multiplier, smul_eq_mul]
    linear_combination -(A (rows i).succ 0 * s 0) * cancel
  have lower : (of fun i => Fin.cons (-(B i ⬝ᵥ (multiplier A ∘ rows))) (B i)) *ᵥ y = Fin.tail s := funext fun i => by
    refine (cons_dotProduct _ (B i) y).trans (Eq.trans ?_ (congrFun (solves (Fin.tail s)) i))
    show _ * y 0 + B i ⬝ᵥ Fin.tail y = B i ⬝ᵥ _
    rw [cleared, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  refine funext (Fin.cases ?_ (congrFun lower))
  show (Ring.inverse (A 0 0) • (Pi.single 0 1 - Fin.tail (A 0) ᵥ* of _)) ⬝ᵥ y = s 0
  rw [smul_dotProduct, sub_dotProduct, ← dotProduct_mulVec (Fin.tail (A 0)), lower, single_dotProduct,
    show y 0 = _ from entry 0, smul_eq_mul]
  linear_combination s 0 * cancel

/-- The inverse recovers `s` from its inner products with the chosen rows. -/
theorem eliminate_solves {A : Matrix (Fin (g + n)) (Fin n) (ZMod q)} (h : (eliminate A).succeeded)
    (s : Fin n → ZMod q) :
    (eliminate A).inverse *ᵥ ((A *ᵥ s) ∘ (eliminate A).rows) = s := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    rw [eliminate] at h ⊢
    obtain ⟨unit, rest⟩ := Bool.and_eq_true_iff.1 h
    exact backSubstitute_solves (pivoted (N := g + n) A) _ (isUnit_iff.1 unit) (ih rest) s

theorem eliminate_inverse_mul {A : Matrix (Fin (g + n)) (Fin n) (ZMod q)} (h : (eliminate A).succeeded) :
    (eliminate A).inverse * A.submatrix (eliminate A).rows id = 1 :=
  ext_iff_mulVec.2 fun s => by rw [← mulVec_mulVec, one_mulVec]; exact eliminate_solves h s

variable [NeZero q]

/-! ## Its cost -/

/-- A program has no indices to return, so it carries a value along with each row, and returns those of the chosen
rows. -/
def eliminateWith (A : Matrix (Fin (g + n)) (Fin n) (ZMod q)) (values : Fin (g + n) → α) :
    Bool × (Fin n → α) × Matrix (Fin n) (Fin n) (ZMod q) :=
  ((eliminate A).succeeded, values ∘ (eliminate A).rows, (eliminate A).inverse)

theorem eliminateWith_steps [Data α] [Finite α] [Nonempty α] [Residues q α c] :
    Computes q (fun x : Matrix (Fin (g + n)) (Fin n) (ZMod q) × (Fin (g + n) → α) => eliminateWith x.1 x.2)
      (10 * n * (g + n) * (n + c + 1) + 1) := by
  induction n generalizing α c with
  | zero => exact .congr (f := fun x => (true, fun i => x.2 i.elim0, 0)) (by program; cost) fun _ => rfl
  | succ n ih =>
    refine .congr (f := fun x : Matrix (Fin (g + n + 1)) (Fin (n + 1)) (ZMod q) × (Fin (g + n + 1) → α) =>
      let A := pivoted x.1
      let values := reorder (x.1 · 0) x.2
      let rest := eliminateWith (schur A) fun i => (multiplier A i, values i.succ)
      (isUnit (A 0 0) && rest.1, Fin.cons (values 0) fun i => (rest.2.1 i).2,
        backSubstitute (A 0) (fun i => (rest.2.1 i).1) rest.2.2))
      (by program [reorder_steps, ih]; cost) fun x => ?_
    exact Prod.ext rfl (Prod.ext (funext (Fin.cases rfl fun _ => rfl)) rfl)

/-! ## It nearly always succeeds -/

/-- The paper's `π_ρ(n, g)`, in which `ν = 1 / ρ` if `q` is a power of the prime `ρ`. -/
def spanProbability (q : ℕ) [NeZero q] (n g : ℕ) : ℝ := ∏ i ∈ Finset.range n, (1 - ν q ^ (g + i + 1))

theorem spanProbability_pos : 0 < spanProbability q n g :=
  Finset.prod_pos fun _ _ => sub_pos.2 (pow_lt_one₀ ν_nonneg ν_lt_one (Nat.succ_ne_zero _))

/-- Whatever the first column, the rest of a uniform matrix is still uniform after that column has been cleared. -/
theorem ex_schur_pivoted (v : Fin (N + 1) → ZMod q) (F : Matrix (Fin N) (Fin n) (ZMod q) → ℝ) :
    𝔼 M : Matrix (Fin (N + 1)) (Fin n) (ZMod q), F (schur (pivoted (of fun i => Fin.cons (v i) (M i)))) =
      𝔼 T : Matrix (Fin N) (Fin n) (ZMod q), F T := by
  refine ex_additive _ (fun M M' => ?_) (fun T => ?_) F
  · ext i j
    simp [schur, pivoted, reorder, multiplier]
    ring
  · obtain ⟨back, inverse⟩ := (pivotOrder_injective v).hasLeftInverse
    refine ⟨of fun i => (Fin.cons 0 (T ·) : Fin (N + 1) → Fin n → ZMod q) (back i), ?_⟩
    ext i j
    simp [schur, pivoted, reorder, inverse _]

theorem pr_eliminate : (unif (Matrix (Fin (g + n)) (Fin n) (ZMod q))).pr (fun A => (eliminate A).succeeded) =
    spanProbability q n g := by
  induction n with
  | zero => simp [eliminate, spanProbability]
  | succ n ih =>
    have unit : (unif (Fin (g + n + 1) → ZMod q)).pr (fun v => isUnit (v (pivotOrder v 0))) =
        1 - ν q ^ (g + n + 1) := by
      simp only [isUnit_iff, isUnit_pivot, ← pr_unif_not_hasUnit, Law.pr_not, sub_sub_cancel]
    rw [spanProbability, Finset.prod_range_succ, ← spanProbability, ← ih, ← unit, Law.pr_eq, Law.pr_eq, Law.pr_eq,
      ← Law.ex_const_mul]
    refine (ex_join
      (fun (v : Fin (g + n + 1) → ZMod q) (M : Matrix _ (Fin n) (ZMod q)) => of fun i => Fin.cons (v i) (M i))
      (fun A => ((A · 0), of fun i => Fin.tail (A i))) (fun _ _ => rfl)
      (fun A => funext fun i => Fin.cons_self_tail (A i)) _).symm.trans (Law.ex_congr _ fun v => ?_)
    rw [← ex_schur_pivoted v, ← Law.ex_mul_const]
    exact Law.ex_congr _ fun M => by
      show (if (isUnit (v (pivotOrder v 0)) && (eliminate (schur _)).succeeded) = true then _ else _) = _
      cases isUnit (v (pivotOrder v 0)) <;> simp

theorem one_sub_sum_le_spanProbability : 1 - ∑ i ∈ Finset.range n, ν q ^ (g + i + 1) ≤ spanProbability q n g :=
  Real.one_sub_sum_le_prod_one_sub _ (fun _ _ => pow_nonneg ν_nonneg _) fun _ _ => pow_le_one₀ ν_nonneg ν_lt_one.le

/-- If at most half of the residues are not units, then `g` spare rows make failure as unlikely as `2⁻ᵍ`. -/
theorem le_spanProbability (half : ν q ≤ 2⁻¹) : 1 - 2⁻¹ ^ g ≤ spanProbability q n g := by
  refine (sub_le_sub_left ?_ 1).trans one_sub_sum_le_spanProbability
  calc _ ≤ ∑ i ∈ Finset.range n, (2⁻¹ : ℝ) ^ (g + i + 1) := by gcongr; exact ν_nonneg
    _ = 2⁻¹ ^ g * (∑ i ∈ Finset.range n, (1 / 2) ^ i) * 2⁻¹ := by
      simp only [pow_succ, pow_add, one_div, Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2⁻¹ ^ g * 2 * 2⁻¹ := by grw [sum_geometric_two_le n]
    _ = 2⁻¹ ^ g := by ring

/-- A uniform matrix with many more columns than rows nearly always has a right inverse. -/
theorem pr_no_rightInverse {J : ℕ} (wide : J ≤ n) :
    (unif (Matrix (Fin J) (Fin n) (ZMod q))).pr (fun X => ¬ ∃ X' : Matrix (Fin n) (Fin J) (ZMod q), X * X' = 1) ≤
      J * ν q ^ (n - J + 1) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' wide
  have inverse (A : Matrix (Fin (g + J)) (Fin J) (ZMod q)) (h : (eliminate A).succeeded) :
      ∃ X' : Matrix (Fin (g + J)) (Fin J) (ZMod q), Aᵀ * X' = 1 := by
    refine ⟨((eliminate A).inverse *
      (1 : Matrix (Fin (g + J)) (Fin (g + J)) (ZMod q)).submatrix (eliminate A).rows id)ᵀ, ?_⟩
    rw [← transpose_mul, Matrix.mul_assoc, ← transpose_one (n := Fin J), ← eliminate_inverse_mul h]
    congr 2
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  calc _ = (unif _).pr fun A : Matrix (Fin (g + J)) (Fin J) (ZMod q) =>
          ¬ ∃ X' : Matrix (Fin (g + J)) (Fin J) (ZMod q), Aᵀ * X' = 1 :=
        (ex_transpose _).symm
    _ ≤ (unif _).pr fun A : Matrix (Fin (g + J)) (Fin J) (ZMod q) => ¬ (eliminate A).succeeded :=
        Law.pr_mono _ fun A => mt (inverse A)
    _ ≤ ∑ i ∈ Finset.range J, ν q ^ (g + i + 1) := by
        rw [Law.pr_not, pr_eliminate]
        exact sub_le_comm.1 one_sub_sum_le_spanProbability
    _ ≤ ∑ _i ∈ Finset.range J, ν q ^ (g + 1) :=
        Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one ν_nonneg ν_lt_one.le (by omega)
    _ = _ := by simp

end OneUnknown
