import SearchToDecision.Analysis.Fourier
import SearchToDecision.Labels.RandomEquations

/-!
# Isolating a heavy frequency

The total Fourier weight of the frequencies orthogonal to a few given vectors is a mean of products, so a circuit can estimate
it. With noticeable probability, a logarithmic number of random vectors are all orthogonal to a given frequency `b`, while
hardly any weight is left outside the multiples of `b`. This is the idea of the algorithm of Goldreich and Levin.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F V τ : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Paired F V] [Fintype V] [Fintype τ]

open Classical in
/-- The total Fourier weight of the frequencies with the property `P`. -/
def weightWhere (f : V → ℝ) (P : V → Prop) : ℝ := ∑ b, if P b then fourierWeight f b else 0

variable (f : V → ℝ) {P Q : V → Prop} {b : V}

theorem weightWhere_eq (P : V → Prop) [DecidablePred P] : weightWhere f P = ∑ b, if P b then fourierWeight f b else 0 :=
  Finset.sum_congr rfl fun _ _ => by congr

theorem weightWhere_mono (le : ∀ b, P b → Q b) : weightWhere f P ≤ weightWhere f Q := Finset.sum_le_sum fun b _ => by
  split_ifs with hP hQ
  exacts [le_rfl, (hQ (le b hP)).elim, fourierWeight_nonneg f b, le_rfl]

theorem weightWhere_congr (same : ∀ b, P b ↔ Q b) : weightWhere f P = weightWhere f Q :=
  congrArg _ (funext fun b => propext (same b))

theorem weightWhere_nonneg (P : V → Prop) : 0 ≤ weightWhere f P :=
  le_of_eq_of_le (by simp [weightWhere]) (weightWhere_mono f (P := fun _ => False) nofun)

theorem weightWhere_eq_self (b : V) : weightWhere f (· = b) = fourierWeight f b := by
  classical
  simp [weightWhere_eq]

theorem fourierWeight_le_weightWhere (holds : P b) : fourierWeight f b ≤ weightWhere f P :=
  (weightWhere_eq_self f b).ge.trans (weightWhere_mono f fun _ same => same ▸ holds)

theorem weightWhere_split (P Q : V → Prop) :
    weightWhere f P = (weightWhere f fun b => P b ∧ Q b) + weightWhere f fun b => P b ∧ ¬Q b := by
  simp only [weightWhere, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by by_cases hP : P b <;> by_cases hQ : Q b <;> simp [hP, hQ]

theorem ex_weightWhere {Ω : Type} (μ : Law Ω) (P : Ω → V → Prop) :
    (μ.ex fun ω => weightWhere f (P ω)) = ∑ b, (μ.pr fun ω => P ω b) * fourierWeight f b := by
  classical
  simp only [weightWhere_eq, Law.ex_sum, Law.ex_ite, mul_zero, add_zero]

/-- The frequency `b` is orthogonal to all the vectors `H l`. -/
def Orthogonal (H : τ → V) (b : V) : Prop := ∀ l, pair b (H l) = 0

/-- The weight that is orthogonal to `H` is the correlation of `f` with its shift by a random combination of the `H l`. -/
theorem weightWhere_orthogonal [DecidableEq τ] (H : τ → V) :
    weightWhere f (Orthogonal H) = 𝔼 c : τ → F, 𝔼 x, f x * f (x + ∑ l, c l • H l) := by
  classical
  have adjoint (b : V) (c : τ → F) : pair b (∑ l, c l • H l) = pair (fun l => pair b (H l)) c := by
    simp [pair_vector, dotProduct, mul_comm]
  rw [mean_autocorrelation f (fun c : τ → F => ∑ l, c l • H l) (fun b l => pair b (H l)) adjoint, ← weightWhere_eq]
  exact weightWhere_congr f fun b => funext_iff.symm

/-! ## Random vectors isolate a frequency -/

theorem pr_pair_eq (nonzero : b ≠ 0) (c : F) : ℙ[x : V, pair b x = c] = 1 / card F := by
  rw [pr_eq_of_surjective (pair b) (map_add _) (pair_surjective nonzero), Nat.card_eq_fintype_card]

theorem pr_orthogonal_to_both {b' : V} (nonzero : b ≠ 0) (independent : b' ∉ F ∙ b) :
    ℙ[x : V, pair b x = 0 ∧ pair b' x = 0] = (1 / card F) ^ 2 := by
  have onto : Function.Surjective ((pair b).prod (pair b')) := fun c => by
    obtain ⟨x, hx⟩ := pair_surjective nonzero c.1
    obtain ⟨z, zero, one⟩ := exists_pair_separating independent
    exact ⟨x + (c.2 - pair b' x) • z, by simp [pair_comm _ z, hx, zero, one]⟩
  simpa [sq] using pr_eq_of_surjective _ (map_add _) onto 0

/-- The vectors `H` are orthogonal to `b`, and to less than `ε` of the weight outside the multiples of `b`. -/
def Isolates (ε : ℝ) (b : V) (H : τ → V) : Prop :=
  Orthogonal H b ∧ (weightWhere f fun b' => b' ∉ F ∙ b ∧ Orthogonal H b') < ε

theorem le_pr_isolates (bound : ∀ x, |f x| ≤ 1) (nonzero : b ≠ 0) {ε : ℝ} (enough : (1 / card F) ^ card τ ≤ ε / 2) :
    (1 / card F) ^ card τ / 2 ≤ ℙ[H : τ → V, Isolates f ε b H] := by
  have orthogonal : ℙ[H : τ → V, Orthogonal H b] = (1 / card F) ^ card τ := by
    rw [← pr_pair_eq nonzero 0]
    exact pr_unif_forall fun x => pair b x = 0
  let stray (H : τ → V) := weightWhere f fun b' => b' ∉ F ∙ b ∧ ∀ l, pair b (H l) = 0 ∧ pair b' (H l) = 0
  have mean_stray : 𝔼 H, stray H ≤ ((1 / card F) ^ card τ) ^ 2 := by
    refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) (ex_sq_le_one (unif V) bound))
    rw [ex_weightWhere, ← sum_fourierWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_right ?_ (fourierWeight_nonneg f b')
    by_cases multiple : b' ∈ F ∙ b
    · rw [Law.pr_eq_zero _ fun _ h => h.1 multiple]
      exact sq_nonneg _
    · rw [pow_right_comm, ← pr_orthogonal_to_both nonzero multiple, ← pr_unif_forall]
      exact Law.pr_mono _ fun _ h => h.2
  have pos : (0 : ℝ) < (1 / card F) ^ card τ := by positivity
  generalize (1 / card F : ℝ) ^ card τ = p at enough orthogonal mean_stray pos
  have ε_pos : 0 < ε := by linarith
  have markov : ℙ[H, ε ≤ stray H] ≤ p / 2 :=
    calc ℙ[H, ε ≤ stray H] ≤ (𝔼 H, stray H) / ε := Law.pr_ge_le _ (fun _ => weightWhere_nonneg f _) ε_pos
      _ ≤ p * (ε / 2) / ε := by grw [mean_stray, ← enough, sq]
      _ = p / 2 := by field_simp
  have cases : ℙ[H : τ → V, Orthogonal H b] ≤ ℙ[H : τ → V, Isolates f ε b H] + ℙ[H, ε ≤ stray H] :=
    Law.pr_le_add _ fun H hH => (lt_or_ge _ ε).imp (fun small => ⟨hH, small⟩) fun large =>
      large.trans (weightWhere_mono f fun b' h => ⟨h.1, fun l => ⟨hH l, h.2 l⟩⟩)
  linarith only [cases, markov, orthogonal]

end SearchToDecision
