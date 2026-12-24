import ShannonKEM.BasicScheme.Counting
import ShannonKEM.BasicScheme.OneInstance
import ShannonKEM.BasicScheme.SecretVectors
/-!
# Finding the errors

The solver divides the columns into `2 t` blocks, runs `N` trials for each, and deletes the block if at
least `θ` of them accept. Three things can go wrong: the matrix is atypical (1/8), a count is misleading
(1/4), or the columns of the blocks with errors are dependent (1/16). Otherwise the remaining columns
determine the errors.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Finset Solver

namespace Dimensions
variable (D : Dimensions)

/-- The columns of the solver's instance. -/
abbrev Column : Type := Fin D.k ⊕ Fin D.k

/-- Its rows: those of `Â`, and the additional checks. -/
abbrev Check : Type := Fin D.k ⊕ Fin D.ℓA ⊕ Fin D.c

/-- A distinguisher reads the columns `some j` of a matrix, and one vector `none`. -/
abbrev Sample : Type := Option (Fin D.k) → Bits D.Row

/-- Its probability of accepting a uniform vector. -/
def p₀ (ψ : D.Sample → ℝ) : ℝ := (unif _).ex ψ

/-- Its probability of accepting a syndrome. -/
def p₁ (ψ : D.Sample → ℝ) : ℝ := D.secretVector.ex (syndromeRate ψ)

end Dimensions

variable {D : Dimensions} {Ω : Type}

/-- Whichever blocks have the errors, they hold little more than half of the columns. -/
theorem exists_blocks (pos : 0 < D.t) : ∃ block : D.Column → Fin (2 * D.t),
    ∀ e : D.Secret, (ones e).card = D.t →
      (univ.filter fun j => block j ∈ (ones e).image block).card < D.k + D.t := by
  obtain ⟨w, low, high⟩ : ∃ w, D.k ≤ D.t * w ∧ D.t * w < D.k + D.t :=
    ⟨(D.k + D.t - 1) / D.t, by
      have := Nat.div_add_mod (D.k + D.t - 1) D.t; have := Nat.mod_lt (D.k + D.t - 1) pos; omega⟩
  obtain ⟨place⟩ : Nonempty (D.Column ↪ Fin (2 * D.t) × Fin w) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_assoc]; omega)
  refine ⟨fun j => (place j).1, fun e weight => lt_of_le_of_lt ?_ high⟩
  rw [← card_image_of_injective _ place.injective]
  calc _ ≤ (((ones e).image fun j => (place j).1) ×ˢ (univ : Finset (Fin w))).card :=
        card_le_card fun p hp => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨(mem_filter.1 hj).2, mem_univ _⟩
    _ ≤ _ := by
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (card_image_le.trans weight.le)

/-- The coins of one trial. -/
structure Coins (D : Dimensions) (Ω : Type) where
  π : Equiv.Perm D.Column
  fresh : D.Column → Bits D.Check
  combinations : Fin D.c → Bits D.Row
  distinguisher : Ω

def coins (D : Dimensions) (μ : Law Ω) : Law (Coins D Ω) :=
  (unif _).bind fun π => (unif _).bind fun F => (unif _).bind fun Λ => μ.map fun ω => ⟨π, F, Λ, ω⟩

variable (E : Elimination (Fin D.k) (Fin D.ℓA ⊕ Fin D.c)) (accepts : Ω → D.Sample → Prop)
  (block : D.Column → Fin (2 * D.t)) {N : ℕ}

/-- What the distinguisher reads in a trial for the block `B`. -/
def Coins.sample (ω : Coins D Ω) (B : Fin (2 * D.t)) (H : D.Column → Bits D.Check) (s : Bits D.Check) :
    D.Sample :=
  trial E ω.π.symm (resample (block · = B) ω.fresh H) s ω.combinations

/-- The solver keeps the block `B`. -/
def Keeps (θ : ℕ) (ω : Fin N → Coins D Ω) (H : D.Column → Bits D.Check) (s : Bits D.Check)
    (B : Fin (2 * D.t)) : Prop :=
  count (fun ω : Coins D Ω => accepts ω.distinguisher (ω.sample E block B H s)) ω < θ

/-- The columns in `S` contain the errors, and the linear system on them has no other solution. -/
def Determines (S : D.Column → Prop) (H : D.Column → Bits D.Check) (e : D.Secret) : Prop :=
  (∀ j, e j = 1 → S j) ∧ Independent H S

variable {accepts} {μ : Law Ω} {ψ : D.Sample → ℝ} {θ : ℕ} {d error : ℝ} {e : D.Secret}
  (reliable : E.fail ≤ 1 / 2 ^ D.c) (rate : ∀ M, ψ M = μ.pr (accepts · M)) (d0 : 0 < d)
  (separates : Separates N θ (√(D.p₀ ψ) + d / 8) (√(D.p₁ ψ) - d / 8) error)
  (weight : (ones e).card = D.t) (error0 : 0 ≤ error)
include reliable rate d0 separates weight error0

/-- A block is misjudged only if the count is misleading, or the matrix moves its rate by `d / 8`. -/
theorem misjudged_le (B : Fin (2 * D.t)) :
    ((unif _).ex fun H => ((coins D μ).iid (Fin N)).pr fun ω =>
      ¬ (Keeps E accepts block θ ω H (combine e H) B ↔ B ∈ (ones e).image block)) ≤
      error + 256 / 2 ^ D.c / d ^ 2 := by
  have hψ (M) : 0 ≤ ψ M ∧ ψ M ≤ 1 := by rw [rate]; exact ⟨μ.pr_nonneg _, μ.pr_le_one _⟩
  let ρ H := blockRate E ψ (block · = B) H (combine e H)
  have counts (H) := separates (coins D μ) fun ω =>
    accepts ω.distinguisher (ω.sample E block B H (combine e H))
  have one (H) : ((coins D μ).pr fun ω =>
      accepts ω.distinguisher (ω.sample E block B H (combine e H))) = ρ H := by
    obtain rfl := funext rate; rfl
  simp only [one] at counts
  have markov {wrong : _ → ℝ} {p : ℝ} (le_one : ∀ H, wrong H ≤ 1)
      (typical : ∀ H, |√(ρ H) - √p| ≤ d / 8 → wrong H ≤ error)
      (close : ((unif _).ex fun H => rootGap (ρ H) p) ≤ 2 * (1 / 2 ^ Fintype.card (Fin D.c) + E.fail)) :
      (unif _).ex wrong ≤ error + 256 / 2 ^ D.c / d ^ 2 :=
    calc _ ≤ (unif _).ex fun H => error + rootGap (ρ H) p / (d / 8) ^ 2 := Law.ex_mono _ fun H => by
          rcases le_total |√(ρ H) - √p| (d / 8) with near | far
          · exact le_add_of_le_of_nonneg (typical H near) (div_nonneg (sq_nonneg _) (sq_nonneg _))
          · exact le_add_of_nonneg_of_le error0 ((le_one H).trans ((one_le_div (by positivity)).2
              ((pow_le_pow_left₀ (by positivity) far 2).trans_eq (sq_abs _))))
      _ ≤ error + 4 * (1 / 2 ^ D.c) / (d / 8) ^ 2 := by
          rw [Fintype.card_fin] at close
          rw [Law.ex_add, Law.ex_const, Law.ex_div_const]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by field_simp; ring
  by_cases spoiled : B ∈ (ones e).image block
  · simp only [spoiled, iff_true, Keeps, not_lt]
    obtain ⟨j, hj, inside⟩ := mem_image.1 spoiled
    exact markov (p := D.p₀ ψ) (fun _ => Law.pr_le_one _ _)
      (fun H near => (counts H).1 (by linarith [abs_le.1 near]))
      (rate_with_error E hψ (V := (block · = B)) (mem_filter.1 hj).2 inside)
  · simp only [spoiled, iff_false, Keeps, not_not]
    refine markov (p := D.p₁ ψ) (fun _ => Law.pr_le_one _ _)
      (fun H near => (counts H).2 (by linarith [abs_le.1 near])) ?_
    rw [Dimensions.p₁, ← ex_shuffled D weight]
    exact rate_without_error E hψ fun j hj inside =>
      spoiled (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, inside⟩)

/-- **The solver succeeds with probability 9/16.** -/
theorem kept_columns_determine (hD : D.Admissible)
    (half : (univ.filter fun j => block j ∈ (ones e).image block).card < D.k + D.t)
    (counts : 8 * D.t * error ≤ 1) (checks : 2 ^ 12 * D.t ≤ 2 ^ D.c * d ^ 2) :
    9 / 16 ≤ (unif _).ex fun H => ((coins D μ).iid (Fin N)).pr fun ω =>
      Determines (fun j => Keeps E accepts block θ ω H (combine e H) (block j)) H e := by
  let S := univ.filter fun j => block j ∈ (ones e).image block
  let ν := (unif (D.Column → Bits D.Check)).prod ((coins D μ).iid (Fin N))
  let kept (x : _ × (Fin N → _)) := Keeps E accepts block θ x.2 x.1 (combine e x.1)
  have misjudged : (ν.pr fun x => ∃ B, ¬ (kept x B ↔ B ∈ (ones e).image block)) ≤ 1 / 4 + 1 / 8 := by
    refine (ν.pr_exists_le _).trans <| (sum_le_sum fun B _ =>
      misjudged_le E block reliable rate d0 separates weight error0 B).trans ?_
    have atypical : D.t * (256 / 2 ^ D.c / d ^ 2) ≤ 1 / 16 := by
      rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  have dependent : (ν.pr fun x => ¬ Independent x.1 (· ∈ S)) ≤ 1 / 16 := by
    show ((ν.map Prod.fst).pr fun H => ¬ Independent H (· ∈ S)) ≤ _
    rw [Law.prod_map_fst]
    refine (pr_dependent S).trans ?_
    have : (2 : ℝ) ^ (S.card + 4) ≤ 2 ^ Fintype.card D.Check := pow_le_pow_right₀ one_le_two (by
      have rows := hD.rows.1
      have half : S.card < D.k + D.t := half
      simp only [Fintype.card_sum, Fintype.card_fin, Dimensions.r] at rows ⊢; omega)
    rw [pow_add] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have otherwise (x) (h : ¬ Determines (fun j => kept x (block j)) x.1 e) :
      (∃ B, ¬ (kept x B ↔ B ∈ (ones e).image block)) ∨ ¬ Independent x.1 (· ∈ S) := by
    refine or_iff_not_imp_left.2 fun right independent => h ?_
    replace right (B) := not_not.1 (not_exists.1 right B)
    exact ⟨fun j hj => (right _).2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)),
      fun u inside => independent u fun j hj => mem_filter.2 ⟨mem_univ _, (right _).1 (inside j hj)⟩⟩
  have fails := (ν.pr_mono otherwise).trans (ν.pr_or_le _ _)
  rw [ν.pr_not] at fails
  show _ ≤ ν.pr fun x => Determines (fun j => kept x (block j)) x.1 e
  linarith

end ShannonKEM.KEM.Basic
