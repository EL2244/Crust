import Shared.Probability.Independence
import Shared.Probability.LeftoverHash
import Shared.Probability.Entropy.Binary
import Shared.Probability.Entropy.Conditional
import Shared.Probability.Entropy.MinEntropy
import Shared.Probability.Divergence.Binary
import Shared.Probability.Divergence.ChiSquared
import Shared.Probability.Divergence.Hellinger
import Shared.Probability.Extractors.Basic
import Shared.Probability.Extractors.UniformGiven

/-!
# Entropy, divergences and extractors

Tests of the Shannon and min-entropies, mutual information, `klDiv`, `binaryKL`, `chiSq`, `hellingerSq`,
`Law.UniformGiven` and `IsStrongExtractor`. They fix the units (bits for entropies, nats for divergences), give textbook
values, and state what the divergences are when the first support does not lie in the second.
-/

noncomputable section

namespace Shared.Sanity.ProbabilityEntropy

open Real

variable {α β : Type*}

/-! ## Entropy -/

/-- Entropy is in bits: `n` fair bits have entropy `n` and min-entropy `n`. -/
theorem entropy_bits (n : ℕ) : (unif (Fin n → Bool)).entropy = n ∧ (unif (Fin n → Bool)).minEntropy = n := by
  simp [Law.entropy_unif, Law.minEntropy_unif, Real.logb_pow]

/-- The law with the probabilities 1/2, 1/4, 1/4. -/
def skewed : Law (Option Bool) := law fun x : Bool × Bool => if x.1 then some x.2 else none

/-- The expectations under `skewed`. -/
theorem ex_skewed (φ : Option Bool → ℝ) : skewed.ex φ = φ none / 2 + φ (some false) / 4 + φ (some true) / 4 := by
  simp [skewed, ex_unif, Fintype.sum_prod_type]
  ring

/-- The probabilities of `skewed`. -/
theorem mass_skewed (a : Option Bool) : skewed.mass a = if a = none then 1 / 2 else 1 / 4 := by
  rw [Law.mass_def, Law.pr_eq, ex_skewed]
  rcases a with _ | _ | _ <;> simp

/-- The law `skewed` has Shannon entropy 3/2 bits, min-entropy 1 bit and collision probability 3/8. -/
theorem entropies_skewed : skewed.entropy = 3 / 2 ∧ skewed.minEntropy = 1 ∧ skewed.collision = 3 / 8 := by
  have four : logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [Law.entropy, ex_skewed, mass_skewed, four]; norm_num
  · rw [Law.minEntropy_eq (a := none) fun b => by rw [mass_skewed, mass_skewed, ite_eq_left rfl]; split_ifs <;> norm_num]
    simp [mass_skewed]
  · simp [Law.collision, ex_skewed, mass_skewed]; norm_num

/-- `h(1/4) = 2 - (3/4) lg 3`, about 0.811. -/
theorem binaryEntropy_quarter : binaryEntropy (1 / 4) = 2 - 3 / 4 * logb 2 3 := by
  have four : logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]; norm_num
  rw [binaryEntropy, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, logb_div (by norm_num) (by norm_num),
    logb_div (by norm_num) (by norm_num), four, logb_one]
  ring

/-- Outside `[0, 1]` the binary entropy function means nothing: at 2 it is negative. -/
theorem binaryEntropy_two : binaryEntropy 2 = -2 := by
  norm_num [binaryEntropy]

/-- A uniform bit sent through a channel that flips it with probability `p` keeps `1 - h(p)` bits of information. -/
theorem mutualInfo_binarySymmetric {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((unif Bool).prod (coin p)).mutualInfo (·.1) (fun w => w.1 ^^ w.2) = 1 - binaryEntropy p := by
  have one : (unif Bool).entropy = 1 := by simp [Law.entropy_unif]
  have output : (((unif Bool).prod (coin p)).map fun w => w.1 ^^ w.2) = unif Bool := Law.ext' fun φ => by
    simp [Law.ex_prod, ex_unif_bool, ex_coin h0 h1]
    ring
  have joint : (((unif Bool).prod (coin p)).map fun w => (w.1, w.1 ^^ w.2)).entropy = 1 + binaryEntropy p := by
    rw [Law.entropy_map_of_injective _ (by decide), Law.entropy_prod, one, Law.entropy_coin h0 h1]
  rw [Law.mutualInfo_eq, output, joint, Law.prod_map_fst, one]
  ring

/-- Two fair bits have no mutual information, and one bit of it given their sum modulo 2. -/
theorem mutualInfo_xor :
    (unif (Bool × Bool)).mutualInfo (·.1) (·.2) = 0 ∧
      (unif (Bool × Bool)).condMutualInfo (·.1) (·.2) (fun w => w.1 ^^ w.2) = 1 := by
  refine ⟨Law.mutualInfo_eq_zero_iff.2 (unif_prod_unif (Ξ := Bool) (Ω := Bool) ▸ Law.indep_fst_snd _ _), ?_⟩
  have given : (unif (Bool × Bool)).condEntropy (·.1) (fun w => (w.2, w.1 ^^ w.2)) = 0 :=
    Law.condEntropy_eq_zero_iff.2 fun a _ b _ =>
      (by decide : ∀ a b : Bool × Bool, (a.2, a.1 ^^ a.2) = (b.2, b.1 ^^ b.2) → a.1 = b.1) a b
  have indep : (unif (Bool × Bool)).Indep (·.1) fun w => w.1 ^^ w.2 := Law.indep_iff.2 fun a b => by
    simp only [Law.pr_eq, ex_unif, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> norm_num
  rw [Law.condMutualInfo, given, indep.condEntropy_eq, ← unif_prod_unif, Law.prod_map_fst]
  simp [Law.entropy_unif]

/-- A fair bit has average min-entropy 0 given itself, and 1 given an independent bit. -/
theorem condMinEntropy_values :
    (unif (Bool × Bool)).condMinEntropy Prod.fst Prod.fst = 0 ∧ (unif (Bool × Bool)).condMinEntropy Prod.fst Prod.snd = 1 := by
  have known : (unif (Bool × Bool)).guessProb Prod.fst Prod.fst = 1 :=
    le_antisymm (Law.guessProb_le_one _ _ _) (by simpa using (unif (Bool × Bool)).pr_le_guessProb Prod.fst Prod.fst id)
  have each (g : Bool → Bool) : ((unif (Bool × Bool)).pr fun x => g x.2 = x.1) = 1 / 2 := by
    rw [pr_unif, show (Finset.univ.filter fun x : Bool × Bool => g x.2 = x.1).card = 2 by revert g; decide]
    norm_num
  have unknown : (unif (Bool × Bool)).guessProb Prod.fst Prod.snd = 1 / 2 :=
    le_antisymm (Law.guessProb_le _ _ _ fun g => (each g).le) (each id ▸ (unif (Bool × Bool)).pr_le_guessProb Prod.fst Prod.snd id)
  simp [Law.condMinEntropy, known, unknown]

/-- A fair bit is shown with probability 1/2. It can then be guessed with probability 3/4, so the average min-entropy
is `lg (4/3)`: neither the worst case, which is 0, nor the conditional Shannon entropy, which is 1/2. -/
theorem halfShown :
    let μ := unif (Bool × Bool)
    let shown (w : Bool × Bool) : Option Bool := if w.2 then some w.1 else none
    μ.guessProb (·.1) shown = 3 / 4 ∧ μ.condMinEntropy (·.1) shown = logb 2 (4 / 3) ∧
      μ.condEntropy (·.1) shown = 1 / 2 := by
  intro μ shown
  have guess : μ.guessProb (·.1) shown = 3 / 4 := by
    refine le_antisymm (μ.guessProb_le _ _ fun g => ?_) (le_trans ?_ (μ.pr_le_guessProb _ _ (·.getD true)))
    · simp only [μ, shown, Law.pr_eq, ex_unif, Fintype.sum_prod_type, Fintype.sum_bool]
      cases h₀ : g none <;> cases h₁ : g (some true) <;> cases h₂ : g (some false) <;> norm_num [h₀, h₁, h₂]
    · simp only [μ, shown, Law.pr_eq, ex_unif, Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
  refine ⟨guess, by rw [Law.condMinEntropy, guess, ← logb_inv]; norm_num, ?_⟩
  have joint : (μ.map fun w => (w.1, shown w)).entropy = 2 := by
    rw [Law.entropy_map_of_injective _ (by decide), Law.entropy_unif,
      show ((Fintype.card (Bool × Bool) : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
    norm_num
  have seen : μ.map shown = skewed := Law.ext' fun φ => by
    simp [μ, shown, ex_skewed, ex_unif, Fintype.sum_prod_type]
    ring
  rw [Law.condEntropy, joint, seen, entropies_skewed.1]
  norm_num

/-- With nothing to condition on, the average min-entropy is the min-entropy. -/
theorem condMinEntropy_const {Ω : Type*} (μ : Law Ω) (X : Ω → α) :
    μ.condMinEntropy X (fun _ => ()) = (μ.map X).minEntropy := by
  rw [Law.condMinEntropy, Law.guessProb_eq_ex]
  simp [logb_rpow]

/-- A finite type has a source of min-entropy `k` exactly when it has at least `2 ^ k` elements. -/
theorem exists_hasMinEntropy_iff [Fintype α] [Nonempty α] {k : ℝ} :
    (∃ X : Law α, X.HasMinEntropy k) ↔ 2 ^ k ≤ (Fintype.card α : ℝ) :=
  ⟨fun ⟨X, h⟩ => h.le_card_support.trans (Nat.cast_le.2 (Finset.card_le_univ _)),
    fun h => ⟨_, (Law.hasMinEntropy_unifOn_iff Finset.univ_nonempty).2 h⟩⟩

/-- A point mass has min-entropy at least `k` exactly when `k ≤ 0`. -/
theorem hasMinEntropy_pure_iff (a : α) {k : ℝ} : (Law.pure a).HasMinEntropy k ↔ k ≤ 0 :=
  ⟨fun h => by simpa using h.le_entropy, (Law.hasMinEntropy_zero _).mono⟩

/-! ## Divergences -/

/-- The divergence of a certain outcome from a fair coin is `ln 2`: the unit is the nat. -/
theorem klDiv_pure_unif : klDiv (Law.pure true) (unif Bool) = log 2 := by
  simp [klDiv, Law.mass_pure, mass_unif]

/-- Where the usual value is infinite, `klDiv`, `binaryKL` and `chiSq` are finite, and `klDiv` may be negative. -/
theorem divergences_without_inclusion :
    klDiv (Law.pure true) (Law.pure false) = 0 ∧ klDiv (unif Bool) (Law.pure false) < 0 ∧ binaryKL 1 0 = 0 ∧
      chiSq (Law.pure true) (Law.pure false) = 1 := by
  refine ⟨by simp [klDiv, Law.mass_pure], ?_, by simp [binaryKL], by simp [chiSq, Law.mass_pure]⟩
  have := log_pos one_lt_two
  simp [klDiv, ex_unif_bool, Law.mass_pure, mass_unif]
  linarith

/-- For different point masses `KLAtMost` and `ChiSqAtMost` fail, whatever the constant. -/
theorem not_atMost_without_inclusion (c : ℝ) :
    ¬KLAtMost (Law.pure true) (Law.pure false) c ∧ ¬ChiSqAtMost (Law.pure true) (Law.pure false) c :=
  ⟨fun h => by simpa using h.1, fun h => by simpa using h.1⟩

/-- The χ² divergence of two coins. -/
theorem chiSq_coin {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    chiSq (coin p) (coin q) = (p - q) ^ 2 / (q * (1 - q)) := by
  have : 1 - q ≠ 0 := (sub_pos.2 q1).ne'
  simp only [chiSq_eq_sum, Fintype.sum_bool, mass_coin p0 p1, mass_coin q0.le q1.le,
    ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- The squared Hellinger distance is 0 only between equal laws, and 1 between different point masses. -/
theorem hellingerSq_ends (μ ν : Law α) {a b : α} (h : a ≠ b) :
    (hellingerSq μ ν = 0 ↔ μ = ν) ∧ hellingerSq (Law.pure a) (Law.pure b) = 1 := by
  classical
  refine ⟨⟨fun zero => statDist_eq_zero_iff.1 ?_, fun e => e ▸ hellingerSq_self μ⟩, ?_⟩
  · have := statDist_sq_le_two_mul_hellingerSq μ ν
    rw [zero, mul_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (sq_nonneg _))
  · simp [hellingerSq, bhattacharyya, Law.mass_pure, h.symm]

/-! ## Extractors -/

/-- A uniform variable is far from uniform given itself. -/
theorem not_uniformGiven_self [Fintype β] [Nonempty β] {ε : ℝ} (lt : ε < 1 - 1 / Fintype.card β) :
    ¬(unif β).UniformGiven id id ε := fun h => by
  classical
  have := h fun w => w.1 = w.2
  rw [Law.map_id', ← Law.collision_eq_pr, Law.pr_map] at this
  simp [Law.collision, funext (mass_unif (Ω := β))] at this
  rw [one_div] at lt
  linarith [le_abs_self (1 - (Fintype.card β : ℝ)⁻¹)]

/-- Without error, being uniform given `Z` is being uniform and independent of `Z`. -/
theorem uniformGiven_zero_iff {Ω ζ : Type*} [Finite β] [Nonempty β] (μ : Law Ω) (A : Ω → β) (Z : Ω → ζ) :
    μ.UniformGiven A Z 0 ↔ μ.map A = unif β ∧ μ.Indep A Z := by
  rw [Law.UniformGiven, close_zero_iff]
  refine ⟨fun h => ⟨by simpa using congrArg (Law.map · Prod.fst) h, Law.indep_of_map_eq_prod h⟩, fun h => ?_⟩
  rw [← h.1]
  exact h.2

/-- A universal hash function is a strong extractor, with the error of the leftover hash lemma. -/
theorem isStrongExtractor_of_isUniversalHash {σ : Type*} [Finite σ] [Nonempty σ] [Fintype β] [Nonempty β]
    {h : σ → α → β} (H : (law h).IsUniversalHash) (k : ℝ) :
    IsStrongExtractor (fun x s => h s x) k (√(Fintype.card β * 2 ^ (-k)) / 2) := fun X source => by
  have := (leftover_hash_minEntropy (κ := unif σ) H source).map Prod.swap
  rw [Law.prod_map_swap] at this
  refine (congrArg₂ (Close _) (Law.ext' fun φ => ?_) ?_).mp this
  · simp only [Law.ex_map, Law.ex_bind, Law.ex_prod']
    rfl
  · exact congrArg _ (Law.prod_map_snd X _).symm

/-- The function that outputs its seed has a uniform output. If there is a source, it is not a strong extractor for any
error below `1 - 1 / |β|`. -/
theorem not_isStrongExtractor_seed [Fintype β] [Nonempty β] {k ε : ℝ} (source : ∃ X : Law α, X.HasMinEntropy k)
    (lt : ε < 1 - 1 / Fintype.card β) : ¬IsStrongExtractor (fun (_ : α) (s : β) => s) k ε := fun h => by
  obtain ⟨X, hX⟩ := source
  refine not_uniformGiven_self lt ?_
  rw [← Law.prod_map_snd X (unif β)]
  exact (Law.uniformGiven_map _).2 (h X hX)

/-- Beyond the length of the source there are no sources, and every function is an extractor. -/
theorem isStrongExtractor_of_card_lt {σ : Type*} [Finite σ] [Nonempty σ] [Finite β] [Nonempty β] [Fintype α]
    [Nonempty α] (Ext : α → σ → β) {k : ℝ} (lt : (Fintype.card α : ℝ) < 2 ^ k) (ε : ℝ) : IsStrongExtractor Ext k ε :=
  fun X h => absurd (exists_hasMinEntropy_iff.1 ⟨X, h⟩) (not_le.2 lt)

end Shared.Sanity.ProbabilityEntropy
