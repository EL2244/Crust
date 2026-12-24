import ThresholdCircuits.LowerBounds.ThreeCopies
import ThresholdCircuits.LowerBounds.IntegerPolynomial

/-!
# The denominators are small

Each Fourier transform divides by `2 ^ (n/2)`. But it is a sum of matrices of rank one, one for each string `z`, and the
term of `z` has only the denominator `2 ^ (n/2 - |z|)`. Few strings have a weight `|z|` far below `n/2`. So the large
denominators occur in parts of small rank, in which the auxiliary polynomial has low degree. In all, `O(√n)` bits for
each degree suffice.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Matrix

variable {n k : ℕ}

/-! ## The Fourier transform without its large denominators -/

/-- This is 1 if `z ≤ x` in every position, and 0 otherwise. -/
def below (z x : Bits n) : ℤ := ∏ i, if z i && !x i then 0 else 1

/-- The terms of the Fourier transform whose denominator is at most `2 ^ c`. -/
def truncated (n c : ℕ) : Matrix (Bits n) (Bits n) ℂ := .of fun x y =>
  ∑ z : Bits n, if n / 2 ≤ #{i | z i} + c then (-2) ^ #{i | z i} / 2 ^ (n / 2) * below z x * below z y else 0

/-- With all its terms, the sum is the Fourier transform. -/
theorem truncated_eq_fourier {c : ℕ} (h : n ≤ c) : truncated n c = fourier n := by
  ext x y
  have bit (a b : Bool) : (if a && b then -1 else 1 : ℂ) =
      ∑ z : Bool, (if z then -2 else 1) * (if z && !a then 0 else 1 : ℤ) * ((if z && !b then 0 else 1 : ℤ) : ℂ) := by
    cases a <;> cases b <;> norm_num
  rw [fourier, of_apply, hadamard_eq_prod, prod_congr rfl fun i _ => bit _ _, Fintype.prod_sum, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [ite_eq_left (by omega), prod_mul_distrib, prod_mul_distrib, ← prod_filter, prod_const, below, below, Int.cast_prod,
    Int.cast_prod]
  ring

theorem truncated_integral {ζ : Type} (c : ℕ) (x y : Bits n) :
    IsIntPoly fun _ : ζ → ℂ => 2 ^ c * truncated n c x y := by
  simp only [truncated, of_apply, Finset.mul_sum]
  refine .sum _ fun z => ?_
  generalize #{i | z i} = w
  split_ifs with h
  · refine (IsIntPoly.intCast ((-1) ^ w * 2 ^ (w + c - n / 2) * below z x * below z y)).congr fun _ => ?_
    push_cast
    rw [pow_sub₀ _ two_ne_zero h, neg_pow]
    ring
  · exact IsIntPoly.zero.congr fun _ => mul_zero _

/-- Each further term has rank one. -/
theorem rank_truncated_sub_le {c c' : ℕ} (le : c ≤ c') :
    (truncated n c' - truncated n c).rank ≤ #{z : Bits n | #{i | z i} + c < n / 2} := by
  refine rank_le_card_of_eq_sum _
    (fun z x => if n / 2 ≤ #{i | z i} + c' then (-2) ^ #{i | z i} / 2 ^ (n / 2) * below z x else 0)
    (fun z y => below z y) fun x y => ?_
  rw [sum_filter]
  refine (sum_sub_distrib _ _).symm.trans (sum_congr rfl fun z _ => ?_)
  split_ifs <;> first | omega | simp

/-- Hoeffding's inequality: few strings are light. -/
theorem card_light_le {c T : ℕ} (pos : 0 < n) (h : T * n ≤ 2 * c ^ 2) :
    #{z : Bits n | #{i | z i} + c < n / 2} * 2 ^ T ≤ 2 ^ n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast pos
  have hoeffding := Law.hoeffding_count_lower (fun _ : Fin n => unif Bool) univ (fun _ b => b = true) (p := 1 / 2)
    (ε := c / n) (fun _ _ => by rw [pr_unif_eq]; simp) (by positivity)
  rw [← unif_pi, card_univ, Fintype.card_fin] at hoeffding
  have light : ((unif (Bits n)).pr fun z => #{i | z i} + c < n / 2) ≤ (2 ^ T)⁻¹ := by
    refine le_trans (Law.pr_mono _ fun z hz => ?_) (hoeffding.trans ?_)
    · have : (2 * (#{i | z i} + c) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (#{i | z i} + c) ≤ n)
      rw [mul_sub, mul_div_cancel₀ _ hn.ne']
      linarith
    · have : (T : ℝ) ≤ 2 * n * (c / n) ^ 2 := by
        rw [show 2 * (n : ℝ) * (c / n) ^ 2 = 2 * c ^ 2 / n by field_simp, le_div_iff₀ hn]
        exact_mod_cast h
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) (le_trans ?_ (Real.exp_le_exp.2 this))
      rw [← mul_one (T : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) T
  rw [pr_unif, inv_eq_one_div, div_le_div_iff₀ (by simp) (by positivity)] at light
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_mul] at light
  exact_mod_cast light

/-! ## Clearing denominators, one summand at a time -/

section
variable {ζ ι : Type} {F : MvPolynomial (ι × ι) ℤ} {Φ E : (ζ → ℂ) → Matrix ι ι ℂ} {c e D : ℕ}

/-- The entries of `2 ^ c Φ` are integer polynomials. -/
def HasDenominator (Φ : (ζ → ℂ) → Matrix ι ι ℂ) (c : ℕ) : Prop := ∀ i j, IsIntPoly fun z => 2 ^ c * Φ z i j

theorem HasDenominator.mul [Fintype ι] (h : HasDenominator Φ c) (h' : HasDenominator E e) :
    HasDenominator (Φ * E) (c + e) := fun i j =>
  (IsIntPoly.sum univ fun l => (h i l).mul (h' l j)).congr fun z => by
    rw [Pi.mul_apply, Matrix.mul_apply, Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem HasDenominator.sub (h : HasDenominator Φ c) (h' : HasDenominator E e) (le : e ≤ c) :
    HasDenominator (Φ - E) c := fun i j => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ((h i j).sub ((IsIntPoly.two_pow d).mul (h' i j))).congr fun z => by
    rw [Pi.sub_apply, Matrix.sub_apply]; ring

theorem hasDenominator_fibrewise {α β : Type} [DecidableEq β] (s : ι ≃ α × β) {M : (ζ → ℂ) → β → Matrix α α ℂ}
    (h : ∀ b, HasDenominator (M · b) c) : HasDenominator (fun z => fibrewise s (M z)) c := fun i j => by
  simp only [fibrewise_apply, mul_ite, mul_zero]
  exact .ite _ (h _ _ _) .zero

/-- `2 ^ e F(A + Φ(z))` is an integer polynomial in `A` and `z`. -/
def Cleared (F : MvPolynomial (ι × ι) ℤ) (Φ : (ζ → ℂ) → Matrix ι ι ℂ) (e : ℕ) : Prop :=
  IsIntPoly fun w : ι × ι ⊕ ζ → ℂ => 2 ^ e * valueAt F (.of (fun i j => w (.inl (i, j))) + Φ fun i => w (.inr i))

theorem cleared_zero : Cleared F (0 : (ζ → ℂ) → Matrix ι ι ℂ) 0 :=
  (IsIntPoly.comp ⟨F, fun _ => rfl⟩ fun p => .var (.inl p)).congr fun w => by simp [valueAt]

/-- A summand with the denominator `2 ^ c`, in which `F` has degree `D`, costs only `c D` bits. -/
theorem Cleared.add (h : Cleared F Φ e) (hE : HasDenominator E c)
    (degree : ∀ z, DegreeAlongAtMost (valueAt F) (E z) D) : Cleared F (Φ + E) (c * D + e) := by
  let b (w : ι × ι ⊕ ζ → ℂ) : ι × ι ⊕ ζ → ℂ := Sum.elim (fun p => 2 ^ c * E (fun i => w (.inr i)) p.1 p.2) fun _ => 0
  have integral : ∀ i, IsIntPoly (b · i)
    | .inl p => (hE p.1 p.2).comp fun i => .var (Sum.inr i)
    | .inr _ => .zero
  have move (w : ι × ι ⊕ ζ → ℂ) (u : ℂ) :
      (.of (fun i j => (w + u • b w) (.inl (i, j))) + Φ fun i => (w + u • b w) (.inr i)) =
      (.of (fun i j => w (.inl (i, j))) + Φ fun i => w (.inr i)) + (2 ^ c * u) • E fun i => w (.inr i) := by
    ext i j; simp [b]; ring
  refine (IsIntPoly.step h (a := fun w => w) (b := b) .var integral (D := D) c fun w => ?_).congr fun w => ?_
  · obtain ⟨q, le, eq⟩ := degree (fun i => w (.inr i)) (.of (fun i j => w (.inl (i, j))) + Φ fun i => w (.inr i))
    refine ⟨Polynomial.C (2 ^ e) * q.comp (Polynomial.C (2 ^ c) * Polynomial.X), ?_, fun u => ?_⟩
    · rwa [Polynomial.natDegree_C_mul (by simp), Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by simp),
        mul_one]
    · rw [move, eq]; simp
  · rw [move, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul, pow_add, mul_assoc, add_assoc]; rfl

theorem degreeAlong_of_homogeneous (h : F.IsHomogeneous D) (S : Matrix ι ι ℂ) : DegreeAlongAtMost (valueAt F) S D :=
  fun A => ⟨MvPolynomial.restrictLine (fun p => A p.1 p.2) (fun p => S p.1 p.2)
      (MvPolynomial.map (Int.castRingHom ℂ) F),
    (MvPolynomial.natDegree_restrictLine_le _ _ _).trans (h.map _).totalDegree_le,
    fun u => by rw [MvPolynomial.eval_restrictLine, MvPolynomial.eval_map]; rfl⟩

end

/-! ## The auxiliary polynomial at three copies of a matrix -/

/-- The positions in a matrix of blocks. -/
abbrev Entry (n k : ℕ) : Type := (Bits n × Bits n) × Bits k × Bits k

/-- The matrix of blocks that has the entries `z`. -/
def blocks (z : Entry n k → ℂ) : Blocks n k := fun x y => .of fun i j => z ((x, y), i, j)

/-- The entries of a matrix of blocks. -/
def entries (M : Blocks n k) : Entry n k → ℂ := fun p => M p.1.1 p.1.2 p.2.1 p.2.2

/-- **The denominators have `O(√n)` bits for each degree.** Admit the terms with denominators up to `2 ^ s`,
`2 ^ (2 s)`, `2 ^ (4 s)`, and so on. Each step doubles the number of bits, and divides the degree by 4. -/
theorem small_denominators {N s : ℕ} {F} (hF : IsAuxiliary n k N F) (pos : 0 < n) (hs : 2 * n ≤ s ^ 2) :
    IsIntPoly fun z : Entry n k → ℂ => 2 ^ (1542 * s * N) * valueAt F (threeCopies (fourier n) (blocks z)) := by
  let Φ (c : ℕ) (z : Entry n k → ℂ) := threeCopies (truncated n c) (blocks z)
  have denominator (c : ℕ) : HasDenominator (Φ c) (6 * c) :=
    circuit_cost HasDenominator HasDenominator.mul (fun _ => onUpper k (truncated n c))
      (fun _ => onLower k (truncated n c)) (fun z => operator (blocks z)) c 0
      (hasDenominator_fibrewise _ fun _ => truncated_integral c)
      (hasDenominator_fibrewise _ fun _ => truncated_integral c)
      (hasDenominator_fibrewise _ fun p i j => (IsIntPoly.var (p, i, j)).congr fun _ => by simp [blocks])
  have thin (i : ℕ) (z) :
      (Φ (2 * (2 ^ i * s)) z - Φ (2 ^ i * s) z).rank * 2 ^ (2 ^ i) ^ 2 ≤ Fintype.card (TwoWires n k) := by
    have few := card_light_le (c := 2 ^ i * s) (T := (2 ^ i) ^ 2 + 3) pos (by
      have := Nat.mul_le_mul_right n (Nat.one_le_pow 2 (2 ^ i) (by positivity))
      linarith [Nat.mul_le_mul_left ((2 ^ i) ^ 2) hs])
    have le := rank_threeCopies_sub_le (truncated n (2 * (2 ^ i * s))) (truncated n (2 ^ i * s)) (blocks z) (blocks z)
    simp only [sub_self, rank_zero, sum_const_zero, mul_zero, add_zero] at le
    have := (Nat.mul_le_mul_right _ (rank_truncated_sub_le (c' := 2 * (2 ^ i * s)) (by omega))).trans few
    refine (Nat.mul_le_mul_right _ (le.trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 8)))).trans ?_
    rw [show Fintype.card (TwoWires n k) = 2 ^ n * 2 ^ k * 2 ^ n by simp]
    exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_left (2 ^ n * 2 ^ k) this)
  have cleared (i : ℕ) : ∃ e, Cleared F (Φ (2 ^ i * s)) e ∧ e * 2 ^ i + 1536 * s * N ≤ 1542 * s * N * 2 ^ i := by
    induction i with
    | zero =>
      have := cleared_zero.add (denominator s) fun _ => degreeAlong_of_homogeneous hF.homogeneous _
      exact ⟨6 * s * N, by simpa using this, by linarith⟩
    | succ i ih =>
      obtain ⟨e, h, le⟩ := ih
      have := h.add ((denominator (2 * (2 ^ i * s))).sub (denominator (2 ^ i * s)) (by omega))
        fun z => hF.along_low_rank _ _ (by positivity) (thin i z)
      rw [add_sub_cancel] at this
      rw [pow_succ', mul_assoc 2]
      exact ⟨_, this, by linarith [Nat.mul_le_mul_left s (Nat.div_mul_le_self (64 * N) ((2 ^ i) ^ 2))]⟩
  obtain ⟨e, h, le⟩ := cleared n
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_right (Nat.le_of_add_right_le le) (by positivity))
  have all : n ≤ 2 ^ n * s :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; omega)))
  refine ((IsIntPoly.two_pow d).mul (IsIntPoly.comp h (a := fun z => Sum.elim (fun _ => 0) z)
    (Sum.rec (fun _ => .zero) .var))).congr fun z => ?_
  rw [hd, pow_add, mul_assoc, ← truncated_eq_fourier all]
  exact congrArg (fun A => 2 ^ d * (2 ^ e * valueAt F A)) (zero_add _).symm

end ThresholdCircuits.LowerBounds
