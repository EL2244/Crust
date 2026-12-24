import TestableCodes.Stablest.Sheppard
import TestableCodes.Walk.Influences

/-!
# Testing the statement of Theorem 8.1

The hypothesis of part (c), that all influences are small, is neither too strong nor superfluous. On any space `V` and
with any noise as in parts (a) and (b):

* the majority function meets it once the words are long, and so does a balanced function with no influences at all;
* a dictator, which reads one position, has the influence `1 / 4` there, and violates the conclusion by a margin that
  does not depend on the length.

Nor does part (c) follow from parts (a) and (b). It fails for the noise that stays put or jumps to a uniform word.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset Module

/-! ## Parities -/

section
variable {V : Type} [AddCommGroup V] [Module F₂ V] [Finite V] {w : Dual F₂ V}

/-- A linear functional, as a function with the real values `0` and `1`. -/
def parity (w : Dual F₂ V) (f : V) : ℝ := if w f = 1 then 1 else 0

open Classical in
/-- A parity has only two terms: it is `(χ_0 - χ_w) / 2`. -/
theorem coeff_parity (w w' : Dual F₂ V) :
    coeff (parity w) w' = ((if 0 = w' then 1 else 0) - if w = w' then 1 else 0) / 2 := by
  rw [← orthonormal, ← orthonormal, ← Law.ex_sub, ← Law.ex_div_const]
  refine Law.ex_congr _ fun f => ?_
  rw [parity, LinearMap.zero_apply, bitSign_zero, bitSign_zmod (w f)]
  split_ifs <;> ring

theorem ex_parity (nonzero : w ≠ 0) : (unif V).ex (parity w) = 1 / 2 := by
  rw [← coeff_zero, coeff_parity, ite_eq_left rfl, ite_eq_right nonzero, sub_zero]

theorem sum_coeff_parity_sq_mul (nonzero : w ≠ 0) (g : Dual F₂ V → ℝ) :
    ∑ w', coeff (parity w) w' ^ 2 * g w' = (g 0 + g w) / 4 := by
  rw [Fintype.sum_eq_add 0 w nonzero.symm fun w' ne => by simp [coeff_parity, ne.1.symm, ne.2.symm]]
  simp only [coeff_parity, nonzero, nonzero.symm, ite_true, ite_false]
  ring

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : LinearCode F₂ ι} {d : ℕ} {ρ : ℝ}

/-- The **dictator** that returns the bit at the position `z`. -/
def dictator (V : LinearCode F₂ ι) (z : ι) (f : V) : ℝ := if f.1 z = 1 then 1 else 0

theorem dictator_eq_parity (z : ι) : dictator V z = parity (syndrome V (Pi.single z 1)) :=
  funext fun f => if_congr (by rw [syndrome_apply, dotProduct_single, mul_one]) rfl rfl

variable (distance : (2 * d : ℕ) < V.dual.minDist)
include distance

theorem lowInfluence_parity {w : Dual F₂ V} (nonzero : w ≠ 0) (z : ι) :
    lowInfluence d (parity w) z = if degree w ≤ d ∧ z ∈ errorSet w then 1 / 4 else 0 := by
  have constant : z ∉ errorSet (0 : Dual F₂ V) := by simp [errorSet]
  rw [lowInfluence_eq distance, influence, fourierWeight, sum_coeff_parity_sq_mul nonzero, ite_eq_right (constant ·.2)]
  split_ifs <;> norm_num

/-- When the constants are checks, `d + 1` errors cannot be explained by fewer. An explanation has as many errors
modulo `2`, so a shorter one would leave a codeword of weight at most `2 d`. -/
theorem lt_degree (constants : 1 ∈ V) {x : ι → F₂} (hx : hammingNorm x = d + 1) : d < degree (syndrome V x) := by
  by_contra! few
  have explains : Explains V (errors (syndrome V x)) x := syndrome_eq_iff.1 (syndrome_errors _)
  have count (x : ι → F₂) : 1 ⬝ᵥ x = hammingNorm x := by
    rw [dotProduct_comm, Cube.dotProduct_eq_sum_ones]
    simp [Cube.card_ones]
  have ne : degree (syndrome V x) ≠ d := fun same => by
    have total := explains 1 constants
    rw [count, count, ← degree, same, hx] at total
    simp at total
  have light : hammingNorm (x - errors (syndrome V x)) ≤ 2 * d :=
    (hammingNorm_sub_le _ _).trans (by rw [← degree]; omega)
  have same := sub_eq_zero.1 (lt_minDist_iff.1 distance _ (explains_iff.1 explains) light)
  rw [degree, ← same] at few
  omega

/-- The parity of `d + 1` positions has no influences. -/
theorem exists_parity_without_influence (constants : 1 ∈ V) (long : d < Fintype.card ι) :
    ∃ w : Dual F₂ V, w ≠ 0 ∧ ∀ z, lowInfluence d (parity w) z = 0 := by
  obtain ⟨S, -, size⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := d + 1) long
  obtain ⟨x, rfl⟩ := Cube.ones_bijective.2 S
  have high := lt_degree distance constants ((Cube.card_ones x).symm.trans size)
  have nonzero : syndrome V x ≠ 0 := fun zero => by simp [zero, degree] at high
  exact ⟨_, nonzero, fun z => by rw [lowInfluence_parity distance nonzero, ite_eq_right (high.not_ge ·.1)]⟩

/-- **A balanced Boolean function meets the hypothesis**, however small `τ` is. -/
theorem exists_balanced_without_influence (constants : 1 ∈ V) (long : d < Fintype.card ι) :
    ∃ A : V → ℝ, (∀ f, A f = 0 ∨ A f = 1) ∧ (unif V).ex A = 1 / 2 ∧ ∀ z, lowInfluence d A z = 0 :=
  have ⟨w, nonzero, vanish⟩ := exists_parity_without_influence distance constants long
  ⟨parity w, fun _ => (ite_eq_or_eq _ _ _).symm, ex_parity nonzero, vanish⟩

/-! ## Dictators -/

variable (hd : 1 ≤ d) (z : ι)
include hd

theorem syndrome_single_ne_zero : syndrome V (Pi.single z 1) ≠ 0 := fun zero => by
  have mem : z ∈ errorSet (syndrome V (Pi.single z 1)) := by simp [errorSet_single distance hd]
  simp [zero, errorSet] at mem

/-- **A dictator is balanced.** -/
theorem ex_dictator : (unif V).ex (dictator V z) = 1 / 2 := by
  rw [dictator_eq_parity, ex_parity (syndrome_single_ne_zero distance hd z)]

/-- **Its position has the influence `1 / 4`**, and the others have none, as on the cube. -/
theorem lowInfluence_dictator (z' : ι) : lowInfluence d (dictator V z) z' = if z' = z then 1 / 4 else 0 := by
  rw [dictator_eq_parity, lowInfluence_parity distance (syndrome_single_ne_zero distance hd z)]
  exact if_congr (by simp [← card_errorSet, errorSet_single distance hd, hd]) rfl rfl

/-- **Its noise stability is `(1 + ρ) / 4`**, as on the cube. -/
theorem stability_dictator {𝒟 : Law V} (flips : (𝒟.pr fun c => c.1 z = 1) = (1 - ρ) / 2) :
    stability 𝒟 (dictator V z) = (1 + ρ) / 4 := by
  have constant : eigenvalue 𝒟 0 = 1 := by simp [eigenvalue]
  have single : eigenvalue 𝒟 (syndrome V (Pi.single z 1)) = ρ := by
    simp only [eigenvalue, syndrome_apply, dotProduct_single, mul_one, Law.ex_bitSign, flips]
    ring
  rw [dictator_eq_parity, stability_eq, sum_coeff_parity_sq_mul (syndrome_single_ne_zero distance hd z), constant,
    single]

end

/-- **The hypothesis is needed.** For a small `ε`, every dictator violates the conclusion of part (c). -/
theorem dictator_is_more_stable {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ ε > 0, ∀ (n d : ℕ) (V : LinearCode F₂ (Position n)) (𝒟 : Law V) (z : Position n), 1 ≤ d →
      (2 * d : ℕ) < V.dual.minDist → (𝒟.pr fun c => c.1 z = 1) = (1 - ρ) / 2 →
        gaussianStability ρ ((unif V).ex (dictator V z)) + ε < stability 𝒟 (dictator V z) := by
  obtain ⟨ε, pos, gap⟩ := _root_.exists_between (sub_pos.2 (gaussianStability_half_lt hρ₀ hρ₁))
  refine ⟨ε, pos, fun n d V 𝒟 z hd distance flips => ?_⟩
  rw [ex_dictator distance hd, stability_dictator distance hd z flips]
  linarith

/-! ## Another noise -/

/-- The noise that stays put with probability `ρ`, and otherwise jumps to a uniform point. -/
def lazyNoise (V : Type) [AddCommGroup V] [Finite V] (ρ : ℝ) : Law V :=
  (coin ρ).bind fun stay => if stay then .pure 0 else unif V

theorem eigenvalue_lazyNoise {V : Type} [AddCommGroup V] [Module F₂ V] [Finite V] {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {w : Dual F₂ V} (nonzero : w ≠ 0) : eigenvalue (lazyNoise V ρ) w = ρ := by
  have uniform : ((unif V).ex fun c => bitSign (w c)) = 0 := by simpa [nonzero] using orthonormal w 0
  simp [eigenvalue, lazyNoise, ex_coin hρ₀ hρ₁, uniform]

/-- **Part (c) is a property of the noise.** On any space as in part (a), this noise meets part (b), and a function with
no influences violates the conclusion. -/
theorem lazyNoise_is_more_stable {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ ε > 0, ∀ (n d : ℕ) (V : LinearCode F₂ (Position n)), 1 ≤ d → d < 2 ^ n → 1 ∈ V → (2 * d : ℕ) < V.dual.minDist →
      (∀ z, ((lazyNoise V ρ).pr fun c => c.1 z = 1) = (1 - ρ) / 2) ∧
        ∃ A : V → ℝ, (∀ f, A f = 0 ∨ A f = 1) ∧ (∀ z, lowInfluence d A z = 0) ∧
          gaussianStability ρ ((unif V).ex A) + ε < stability (lazyNoise V ρ) A := by
  obtain ⟨ε, pos, gap⟩ := _root_.exists_between (sub_pos.2 (gaussianStability_half_lt hρ₀ hρ₁))
  refine ⟨ε, pos, fun n d V hd long constants distance => ⟨fun z => ?_, ?_⟩⟩
  · have single := eigenvalue_lazyNoise hρ₀.le hρ₁.le (syndrome_single_ne_zero distance hd z)
    simp only [eigenvalue, syndrome_apply, dotProduct_single, mul_one, Law.ex_bitSign] at single
    linarith
  obtain ⟨w, nonzero, vanish⟩ := exists_parity_without_influence distance constants (by simpa using long)
  have constant : eigenvalue (lazyNoise V ρ) 0 = 1 := by simp [eigenvalue]
  refine ⟨parity w, fun _ => (ite_eq_or_eq _ _ _).symm, vanish, ?_⟩
  rw [ex_parity nonzero, stability_eq, sum_coeff_parity_sq_mul nonzero, constant,
    eigenvalue_lazyNoise hρ₀.le hρ₁.le nonzero]
  linarith

/-! ## Symmetric functions -/

variable {n d : ℕ} {V : LinearCode F₂ (Position n)} (invariant : TranslationInvariant V) {A : V → ℝ}

/-- If translations preserve a function, then all positions have the same influence on it. -/
theorem lowInfluence_sub (symmetric : ∀ t f, A ⟨translate t f.1, invariant t _ f.2⟩ = A f) (z t : Position n) :
    lowInfluence d A (z - t) = lowInfluence d A z := by
  let move (f : V) : V := ⟨translate t f.1, invariant t _ f.2⟩
  have permutes : Function.Bijective move := Function.Injective.bijective_of_finite fun f f' same =>
    Subtype.ext ((Equiv.subRight t).surjective.injective_comp_right (congrArg Subtype.val same))
  have coefficient (S : Finset (Position n)) : ((unif V).ex fun f => A f * Cube.chi S f.1) =
      (unif V).ex fun f => A f * Cube.chi (S.map (Equiv.subRight t).toEmbedding) f.1 := by
    rw [← ex_unif_comp (law_bijective permutes)]
    exact Law.ex_congr _ fun f => by rw [symmetric, Cube.chi, Cube.chi, prod_map]; rfl
  exact (sum_equiv (Equiv.subRight t).finsetCongr (by simp) fun S _ => congrArg (· ^ 2) (coefficient S)).symm

/-- **A symmetric function meets the hypothesis** once the words are long: its influences share a total of `d`. -/
theorem lowInfluence_le_of_symmetric (distance : (2 * d : ℕ) < V.dual.minDist) (bounded : ∀ f, A f ∈ Set.Icc 0 1)
    (symmetric : ∀ t f, A ⟨translate t f.1, invariant t _ f.2⟩ = A f) (z : Position n) :
    lowInfluence d A z ≤ d / 2 ^ n := by
  have same (z' : Position n) : lowInfluence d A z' = lowInfluence d A z := by
    rw [← lowInfluence_sub invariant symmetric z (z - z'), sub_sub_cancel]
  rw [le_div_iff₀' (by positivity)]
  simpa [same] using sum_lowInfluence_le distance bounded

/-- The **majority** of the bits of a word. -/
def majority (V : LinearCode F₂ (Position n)) (f : V) : ℝ := if 2 ^ n < 2 * hammingNorm f.1 then 1 else 0

include invariant in
/-- **Majority has small influences.** -/
theorem lowInfluence_majority_le (distance : (2 * d : ℕ) < V.dual.minDist) (z : Position n) :
    lowInfluence d (majority V) z ≤ d / 2 ^ n := by
  have weight (t : Position n) (x : Word n) : hammingNorm (translate t x) = hammingNorm x :=
    hammingNorm_comp_equiv (Equiv.subRight t) x
  refine lowInfluence_le_of_symmetric invariant distance (fun f => ?_) (fun t f => ?_) z
  · rw [majority]
    split_ifs <;> simp
  · simp only [majority, weight]

end TestableCodes.Walk
