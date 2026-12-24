import LovaszSchrijver.Induction.Sequences
import LovaszSchrijver.Induction.Products

/-!
# Preparing the nodes (Section 6.1)

The functions that will be averaged have to be fixed before the frame is drawn, although the row comes last. So thresholds
stand in for the numbers `aᵢ(x)`, and quantiles for the centers of the squares. This file lists the functions and counts
them.
-/

noncomputable section

namespace LSLowerBound
open Finset
open scoped Classical Pointwise

variable {V X Y : Type} [Fintype X] {violates : V → X → Y → Prop}

/-- The columns `S i` that survive the first `i` nodes, the thresholds `Θ` and the quantiles `Q`. -/
structure Preparation (Γ : Sequence violates) where
  S : ℕ → Set Y
  (Θ Q : Finset ℝ)
  antitone : Antitone S
  zero_mem : 0 ∈ Θ
  surrounds : ∀ ξ ∈ Γ.centers, (∃ q ∈ Q, q ≤ ξ) ∧ ∃ q ∈ Q, ξ < q

namespace Preparation
variable {Γ : Sequence violates} (R : Preparation Γ)

/-- The function `(t - bᵢ) ^ e` on the surviving columns with `bᵢ ≤ t`, which are the paper's set `P`. -/
def region (i : ℕ) (t : ℝ) (e : ℕ) : Y → ℝ :=
  fun y => if y ∈ R.S i ∧ (Γ.node i).b y ≤ t then (t - (Γ.node i).b y) ^ e else 0

def regions : Finset (Y → ℝ) := image₂ (fun p t => R.region p.1 t p.2) (range Γ.length ×ˢ range 2) R.Θ

/-- The basic functions: on a region, a product of three excesses over thresholds. -/
def basic : Finset (Y → ℝ) := R.regions * excesses Γ.data R.Θ ^ 3

/-- The positive and negative parts of `(ψ - q)(ψ - q')`, for quantiles `q` and `q'`. -/
def quadratic : Finset (Y → ℝ) :=
  image₂ (fun p q y => max (p.1 * ((p.2 y - q.1) * (p.2 y - q.2))) 0) (({1, -1} : Finset ℝ) ×ˢ Γ.data) (R.Q ×ˢ R.Q)

/-- The test functions, whose averages are to be conical juntas. -/
def tests : Finset (Y → ℝ) := R.basic ∪ R.basic * R.quadratic

/-- All the functions to be averaged: the test functions, and monomials that span the summands of unknown sign. -/
def functions : Finset (Y → ℝ) := R.tests ∪ R.regions * (Γ.data ∪ excesses Γ.data R.Θ) ^ 5

variable {R} {i e : ℕ} {t : ℝ}

theorem region_mem_regions (hi : i < Γ.length) (ht : t ∈ R.Θ) (he : e < 2) : R.region i t e ∈ R.regions :=
  mem_image₂.2 ⟨(i, e), by simp [hi, he], t, ht, rfl⟩

theorem region_mem_tests (hi : i < Γ.length) (ht : t ∈ R.Θ) (he : e < 2) : R.region i t e ∈ R.tests :=
  mem_union_left _ (mem_mul.2 ⟨_, region_mem_regions hi ht he, 1,
    one_mem_pow (mem_excesses_of_nonneg Γ.one_mem_data R.zero_mem fun _ => zero_le_one), mul_one _⟩)

theorem region_nonneg (y : Y) : 0 ≤ R.region i t e y := by
  unfold region
  split_ifs with h
  exacts [pow_nonneg (sub_nonneg.2 h.2) e, le_rfl]

theorem basic_nonneg : ∀ f ∈ R.basic, ∀ y, 0 ≤ f y :=
  forall_mem_image₂.2 <| forall_mem_image₂.2 fun _ _ _ _ g hg y =>
    mul_nonneg (region_nonneg y) (monomials_nonneg excesses_nonneg 3 g hg y)

theorem tests_nonneg : ∀ f ∈ R.tests, ∀ y, 0 ≤ f y :=
  forall_mem_union.2 ⟨basic_nonneg, forall_mem_image₂.2 fun f hf => forall_mem_image₂.2 fun _ _ _ _ y =>
    mul_nonneg (basic_nonneg f hf y) (le_max_right ..)⟩

/-! ## Counting -/

variable {M M' : ℝ}

theorem _root_.LSLowerBound.card_union_le_pow {α : Type} [DecidableEq α] {A B : Finset α} {a b : ℕ} (hM : 2 ≤ M)
    (hA : #A ≤ M ^ a) (hB : #B ≤ M ^ b) : #(A ∪ B) ≤ M ^ (max a b + 1) := by
  have M1 : 1 ≤ M := by linarith
  calc _ ≤ (#A + #B : ℝ) := by exact_mod_cast card_union_le A B
    _ ≤ M ^ max a b * 2 := by
      linarith [pow_le_pow_right₀ M1 (le_max_left a b), pow_le_pow_right₀ M1 (le_max_right a b)]
    _ ≤ _ := by rw [pow_succ]; gcongr

theorem card_regions_le (short : 2 * Γ.length ≤ M) (hΘ : #R.Θ ≤ M ^ 15) : #R.regions ≤ M ^ 16 :=
  card_image₂_le_pow (a := 1) (by simpa [mul_comm] using short) hΘ

theorem card_basic_le (short : 2 * Γ.length ≤ M) (data : #Γ.data ≤ M) (hΘ : #R.Θ ≤ M ^ 15) : #R.basic ≤ M ^ 64 :=
  card_image₂_le_pow (card_regions_le short hΘ)
    (card_monomials_le (A := excesses Γ.data R.Θ) (card_image₂_le_pow (data.trans (pow_one M).ge) hΘ) 3)

theorem card_tests_le (hM : 2 ≤ M') (basic : #R.basic ≤ M') (data : 2 * #Γ.data ≤ M') (hQ : #R.Q ≤ M' ^ 15) :
    #R.tests ≤ M' ^ 33 := by
  have quadratic : #R.quadratic ≤ M' ^ (1 + (15 + 15)) := card_image₂_le_pow
    (by rw [card_product, card_pair (by norm_num)]; simpa using data)
    (by rw [card_product, Nat.cast_mul, pow_add]; gcongr)
  have basic := basic.trans (pow_one M').ge
  exact card_union_le_pow hM basic (card_image₂_le_pow basic quadratic)

theorem card_functions_le (hM : 2 ≤ M) (short : 2 * Γ.length ≤ M) (data : #Γ.data ≤ M) (hΘ : #R.Θ ≤ M ^ 15)
    (hM' : M ^ 101 ≤ M') (tests : #R.tests ≤ M' ^ 33) : #R.functions ≤ M' ^ 34 := by
  have data := data.trans (pow_one M).ge
  have factors : #(Γ.data ∪ excesses Γ.data R.Θ) ≤ M ^ 17 := card_union_le_pow hM data (card_image₂_le_pow data hΘ)
  exact card_union_le_pow (b := 1) (hM.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans hM')) tests
    ((card_image₂_le_pow (card_regions_le short hΘ) (card_monomials_le factors 5)).trans (hM'.trans (pow_one M').ge))

end Preparation
end LSLowerBound
