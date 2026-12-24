import RingLPN.Detector.Symmetry

/-! # Fingerprints and scores (Section 5.2) -/

noncomputable section
namespace RingLPN
open Complexity Finset

/-- Bessel's inequality for vectors `φ j` with the Gram matrix `A I - B J`. -/
theorem sum_correlation_sq_le {Ω ι : Type} [Fintype ι] [DecidableEq ι] (ψ : Law Ω) {φ : ι → Ω → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (gram : ∀ j j', (ψ.ex fun y => φ j y * φ j' y) = (if j = j' then A else 0) - B) (g : Ω → ℝ) :
    ∑ j, (ψ.ex fun y => g y * φ j y) ^ 2 ≤ A * ψ.ex fun y => g y ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ j, (ψ.ex fun y => g y * φ j y) = c j := ⟨_, fun _ => rfl⟩
  have inner : (ψ.ex fun y => g y * ∑ j, c j * φ j y) = ∑ j, c j ^ 2 := by
    simp only [mul_sum, Law.ex_sum, mul_left_comm (g _), Law.ex_const_mul, hc, sq]
  have length : (ψ.ex fun y => (∑ j, c j * φ j y) ^ 2) = (∑ j, c j ^ 2) * A - (∑ j, c j) ^ 2 * B := by
    simp only [sq, sum_mul_sum, Law.ex_sum, mul_mul_mul_comm (c _) (φ _ _), Law.ex_const_mul, gram]
    simp [mul_sub, sum_sub_distrib, sum_mul]
  have cauchy := ψ.ex_mul_sq_le g fun y => ∑ j, c j * φ j y
  have g0 := ψ.ex_nonneg _ fun y => sq_nonneg (g y)
  simp only [inner, length, hc] at cauchy ⊢
  by_contra! lt
  nlinarith [mul_nonneg hA g0, mul_nonneg g0 (mul_nonneg (sq_nonneg (∑ j, c j)) hB)]

/-- The setting of Section 5.2. The acceptance probability `f` is an invariant function of the errors, the sample `i` is under
test, and the errors come in `K` independent parts from `P_μ`. -/
structure Detector (n ℓ : ℕ) where
  f : Errors n ℓ → ℝ
  i : Fin ℓ
  K : ℕ
  μ : ℝ

namespace Detector
variable {n ℓ : ℕ} [NeZero n] (d : Detector n ℓ)

/-- The hypotheses of Section 5.2. -/
structure Valid : Prop where
  nonneg : ∀ x, 0 ≤ d.f x
  le_one : ∀ x, d.f x ≤ 1
  invariant : Invariant d.i d.f
  one_le : 1 ≤ d.μ

/-- The effect on `g` of flipping position `j` rather than a random position. -/
def Δ (j : ZMod n) (g : Errors n ℓ → ℝ) (x : Errors n ℓ) : ℝ :=
  g (x + errorAt d.i j) - (unif (ZMod n)).ex fun j' => g (x + errorAt d.i j')

/-- The acceptance probability, given that the first `k` parts sum to `x`. -/
def F (k : ℕ) (x : Errors n ℓ) : ℝ := (errors n ℓ ((d.K - k : ℕ) * d.μ)).ex fun y => d.f (x + y)

/-- The fingerprint of position `j`, as a function of a background of `k` parts. -/
def fingerprint (k : ℕ) (j : ZMod n) : Errors n ℓ → ℝ := d.Δ j (d.F k)

/-- The squared length of a fingerprint. -/
def V (k : ℕ) : ℝ := (errors n ℓ (k * d.μ)).ex fun y => d.fingerprint k 0 y ^ 2

/-- The score of position `j` in the error pattern `x`: the correlation of the answers with the fingerprint of `j`. -/
def score (k : ℕ) (j : ZMod n) (x : Errors n ℓ) : ℝ :=
  (errors n ℓ (k * d.μ)).ex fun y => d.F (k + 1) (x + y) * d.fingerprint k j y

/-- The change in the acceptance probability when two random positions are flipped. -/
def slope : ℝ := (errors n ℓ (d.K * d.μ)).ex fun x =>
  d.f x - (unif (ZMod n)).ex fun j => (unif (ZMod n)).ex fun j' => d.f (x + errorAt d.i j + errorAt d.i j')

theorem V_nonneg (k : ℕ) : 0 ≤ d.V k := Law.ex_nonneg _ _ fun _ => sq_nonneg _

/-- The fingerprints sum to zero. -/
theorem ex_fingerprint (k : ℕ) (y : Errors n ℓ) : ((unif (ZMod n)).ex fun j => d.fingerprint k j y) = 0 := by
  simp only [fingerprint, Δ, Law.ex_sub, Law.ex_const, sub_self]

variable {d} {k k' : ℕ}

theorem Valid.μ_nonneg (h : d.Valid) : 0 ≤ d.μ := zero_le_one.trans h.one_le
theorem Valid.F_nonneg (h : d.Valid) (k : ℕ) (x : Errors n ℓ) : 0 ≤ d.F k x := Law.ex_nonneg _ _ fun _ => h.nonneg _
theorem Valid.F_le_one (h : d.Valid) (k : ℕ) (x : Errors n ℓ) : d.F k x ≤ 1 := Law.ex_le_const _ fun _ => h.le_one _

theorem Valid.abs_fingerprint_le (h : d.Valid) (k : ℕ) (j : ZMod n) (y : Errors n ℓ) : |d.fingerprint k j y| ≤ 1 := by
  have low := (unif (ZMod n)).ex_nonneg _ fun j' => h.F_nonneg k (y + errorAt d.i j')
  have high := (unif (ZMod n)).ex_le_const fun j' => h.F_le_one k (y + errorAt d.i j')
  rw [fingerprint, Δ, abs_le]
  constructor <;> linarith [h.F_nonneg k (y + errorAt d.i j), h.F_le_one k (y + errorAt d.i j)]

theorem Valid.ex_F_succ (h : d.Valid) (hk : k < d.K) (x : Errors n ℓ) :
    ((errors n ℓ d.μ).ex fun e => d.F (k + 1) (e + x)) = d.F k x := by
  rw [F, show d.K - k = d.K - (k + 1) + 1 by omega, ex_errors_succ h.μ_nonneg]
  simp only [F, add_comm _ x, add_assoc]

/-- Equation (5.4): the fingerprints form a martingale as more parts are revealed. -/
theorem Valid.martingale (h : d.Valid) (hk : k < d.K) (j : ZMod n) (y : Errors n ℓ) :
    ((errors n ℓ d.μ).ex fun e => d.fingerprint (k + 1) j (e + y)) = d.fingerprint k j y := by
  simp only [fingerprint, Δ, Law.ex_sub, Law.ex_comm (errors n ℓ d.μ), add_assoc, h.ex_F_succ hk]

/-! ## All pairs of positions are alike -/

variable [Fact n.Prime]

theorem Valid.F_move (h : d.Valid) (k : ℕ) : Invariant d.i (d.F k) := fun π x => by
  rw [F, ← ex_errors_move d.i π]
  exact Law.ex_congr _ fun y => by rw [← move_add, h.invariant]

/-- Equation (5.3). -/
theorem Valid.fingerprint_move (h : d.Valid) (π : Affine n) (j : ZMod n) (x : Errors n ℓ) :
    d.fingerprint k j (move d.i π x) = d.fingerprint k (π.apply j) x := by
  simp only [fingerprint, Δ, move_add_errorAt, h.F_move k π]
  rw [π.ex_apply fun j => d.F k (x + errorAt d.i j)]

/-- All fingerprints have the same length. -/
theorem Valid.ex_fingerprint_sq (h : d.Valid) (k : ℕ) (j : ZMod n) :
    ((errors n ℓ (k * d.μ)).ex fun y => d.fingerprint k j y ^ 2) = d.V k := by
  rw [V, ← ex_errors_move d.i (.shift j) fun y => d.fingerprint k 0 y ^ 2]
  simp only [h.fingerprint_move, Affine.apply_shift, zero_add]

theorem cast_sub_one_pos {n : ℕ} [prime : Fact n.Prime] : (0 : ℝ) < n - 1 := sub_pos.2 (Nat.one_lt_cast.2 prime.out.one_lt)

/-- **The fingerprints are nearly orthogonal, whatever the distinguisher does.** By 2-transitivity all pairs have the same
inner product, and since the fingerprints sum to zero it is `-V / (n - 1)`. -/
theorem Valid.gram (h : d.Valid) (k : ℕ) (j j' : ZMod n) :
    ((errors n ℓ (k * d.μ)).ex fun y => d.fingerprint k j y * d.fingerprint k j' y) =
      if j = j' then d.V k else -(d.V k / (n - 1)) := by
  set c := (errors n ℓ (k * d.μ)).ex fun y => d.fingerprint k 0 y * d.fingerprint k 1 y with hc
  have alike (j j' : ZMod n) : ((errors n ℓ (k * d.μ)).ex fun y => d.fingerprint k j y * d.fingerprint k j' y) =
      c + if j = j' then d.V k - c else 0 := by
    split_ifs with eq
    · simp only [eq, ← sq, h.ex_fingerprint_sq, add_sub_cancel]
    · obtain ⟨π, rfl, rfl⟩ := Affine.two_transitive eq
      simp only [← h.fingerprint_move, add_zero]
      exact ex_errors_move d.i π fun y => d.fingerprint k 0 y * d.fingerprint k 1 y
  have zero : ∑ j', ((errors n ℓ (k * d.μ)).ex fun y => d.fingerprint k 0 y * d.fingerprint k j' y) = 0 := by
    rw [sum_eq_card_mul_ex_unif, Law.ex_comm]
    simp only [Law.ex_const_mul, ex_fingerprint, mul_zero, Law.ex_const]
  simp only [alike, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at zero
  have value : -(d.V k / (n - 1)) = c := by rw [← neg_div, div_eq_iff (cast_sub_one_pos (n := n)).ne']; linarith
  rw [alike, value]
  split_ifs <;> ring

/-- Equation (5.8): no vector can point along many of the fingerprints. -/
theorem Valid.bessel (h : d.Valid) (k : ℕ) (g : Errors n ℓ → ℝ) :
    ((unif (ZMod n)).ex fun j => ((errors n ℓ (k * d.μ)).ex fun y => g y * d.fingerprint k j y) ^ 2) ≤
      d.V k / (n - 1) * (errors n ℓ (k * d.μ)).ex fun y => g y ^ 2 := by
  have pos := cast_sub_one_pos (n := n)
  have B0 := div_nonneg (d.V_nonneg k) pos.le
  rw [ex_unif, ZMod.card, div_le_iff₀' cast_pos, ← mul_assoc]
  refine sum_correlation_sq_le _ (by positivity) B0 (fun j j' => ?_) g
  rw [h.gram]
  split_ifs
  · field_simp
  · ring

/-! ## The lengths of the fingerprints (Lemma 5.4) -/

theorem Valid.V_mono (h : d.Valid) (le : k ≤ k') (hk : k' ≤ d.K) : d.V k ≤ d.V k' := by
  induction k', le using Nat.le_induction with
  | base => rfl
  | succ k' _ ih =>
    refine (ih (by omega)).trans ?_
    rw [V, V, ex_errors_succ h.μ_nonneg, Law.ex_comm]
    exact Law.ex_mono _ fun y => h.martingale hk 0 y ▸ Law.ex_sq_le _ _

theorem Valid.V_le_one (h : d.Valid) (k : ℕ) : d.V k ≤ 1 :=
  Law.ex_le_const _ fun y => (sq_le_one_iff_abs_le_one _).2 (h.abs_fingerprint_le k 0 y)

/-- Two flips of the same position undo each other. So if two random flips are noticeable, then so is the fingerprint of `j`
on backgrounds that have an error at `j`. -/
theorem Valid.slope_sq_le (h : d.Valid) (hK : 1 ≤ d.K) : rate n d.μ * d.slope ^ 2 ≤ d.V 1 := by
  have undo : d.slope = (unif (ZMod n)).ex fun j => (errors n ℓ d.μ).ex fun y => d.fingerprint 1 j (y + errorAt d.i j) := by
    rw [slope, ← Nat.sub_add_cancel hK, ex_errors_succ h.μ_nonneg, Law.ex_comm (unif _)]
    refine Law.ex_congr _ fun y => ?_
    simp only [fingerprint, Δ, add_errorAt_twice, Law.ex_sub, Law.ex_const, F, Law.ex_comm (errors n ℓ _) (unif _)]
    exact congrArg _ (Law.ex_congr _ fun j => Law.ex_congr _ fun j' => Law.ex_congr _ fun z => congrArg d.f (by ring))
  have jensen : d.slope ^ 2 ≤
      (unif (ZMod n)).ex fun j => (errors n ℓ d.μ).ex fun y => d.fingerprint 1 j (y + errorAt d.i j) ^ 2 :=
    undo ▸ (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun _ => Law.ex_sq_le _ _)
  refine (mul_le_mul_of_nonneg_left jensen (rate_nonneg h.μ_nonneg)).trans ?_
  rw [← Law.ex_const_mul]
  refine Law.ex_le_const _ fun j => ?_
  rw [← h.ex_fingerprint_sq 1 j, Nat.cast_one, one_mul]
  exact rate_mul_ex_errorAt_le d.i h.μ_nonneg (g := fun y => d.fingerprint 1 j y ^ 2) (fun _ => sq_nonneg _) j

/-- In `m` steps, the squared lengths cannot keep growing by a factor `ρ` with `ρ ^ m * V 1 ≥ 1`. -/
theorem Valid.exists_level (h : d.Valid) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ) (hm : 1 ≤ m) (large : 1 ≤ ρ ^ m * d.V 1) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ d.V (k + 1) ≤ ρ * d.V k := by
  by_contra! grows
  have all (k : ℕ) (one : 1 ≤ k) (le : k ≤ m) : ρ ^ k * d.V 1 < d.V (k + 1) := by
    induction k, one using Nat.le_induction with
    | base => simpa using grows 1 le_rfl le
    | succ k _ ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)).le hρ).trans_lt (grows _ (by omega) le)
  linarith [all m hm le_rfl, h.V_le_one (m + 1)]

end Detector
end RingLPN
