import AffineExtractors.Election.GoodSeeds

/-!
# Any few good candidates jump almost independently

This is Lemma 9.6. A parity of the jumps of a few candidates is a sum of terms, and one of them is private: no other
term has its degree. The private term ignores the terms below it. The terms above it are frozen, by passing to the
subspace on which the short strings that they read are constant.

The seed of the private term must be good for that subspace, which depends on the seeds of the frozen terms. This is why
the degrees of the two rounds run in opposite ways. Whatever outranks the private term in the second round is outranked
by it in the first, so the private seed is almost uniform given the subspace.
-/

noncomputable section

namespace AffineExtractors.Election

open Finset Module

variable {n p d : ℕ} {ι : Type} [Fintype ι]

/-- A few strings of low degree make a choice of low degree. -/
theorem lowDegreeChoice_family {m : ℕ} {F : ι → BitString n → BitString m} (low : ∀ i, MapDegreeLE (F i) d) :
    LowDegreeChoice d (2 ^ (m * Fintype.card ι)) fun x i => F i x := by
  classical
  exact ⟨⟨univ, by simp [pow_mul], fun _ => mem_univ _⟩,
    fun v => (IsVariety.all fun i => .map_eq (low i) (v i)).congr fun _ => funext_iff.symm⟩

/-- The subspace `U'` along which the terms with the seeds `σ i` are frozen. -/
def freeze (E : Election) (U : Submodule 𝔽₂ (BitString n)) (σ : ι → BitString E.m) : Submodule 𝔽₂ (BitString n) :=
  U ⊓ LinearMap.ker (LinearMap.pi fun i => E.shorten (E.split (σ i)))

namespace Fits

variable {E : Election} (fits : E.Fits n) {U : Submodule 𝔽₂ (BitString n)}
include fits

/-- Each term reads only `m²⁶` bits, so freezing leaves a large subspace. -/
theorem le_finrank_freeze (large : E.m ^ 28 ≤ finrank 𝔽₂ U) (few : 2 * Fintype.card ι ≤ E.m ^ 2)
    (σ : ι → BitString E.m) : E.e ≤ finrank 𝔽₂ (E.freeze U σ) := by
  have lost : finrank 𝔽₂ U ≤ Fintype.card ι * E.m ^ 26 + finrank 𝔽₂ (E.freeze U σ) := by
    rw [← Submodule.finrank_map_add_finrank_inf_ker (LinearMap.pi fun i => E.shorten (E.split (σ i))) U]
    exact Nat.add_le_add_right ((Submodule.finrank_le _).trans (by simp [finrank_pi_fintype, length_eq])) _
  have := Nat.mul_le_mul_right (E.m ^ 26) few
  have := fits.absorb 2 25 28
  rw [e]
  linarith

section PrivateTerm

/- A family of terms: the `i`-th belongs to the candidate `z i` and the slot `slot i`. The private one is `i₀`. -/
variable {z : ι → E.Candidate} {slot : ι → ℕ} {i₀ : ι} (large : E.m ^ 28 ≤ finrank 𝔽₂ U)
  (few : 2 * Fintype.card ι ≤ E.m ^ 2) (range : ∀ i, slot i < E.q ^ 2) (good : E.Good U (z i₀)) (x₀ : BitString n)

include large few range good in
/-- Step 1. The private seed outranks the seeds of the frozen terms, so it is almost always good for the subspace that
they leave. -/
theorem private_seed_good :
    ((affineSource x₀ U).pr fun x =>
      ¬E.GoodSeed (E.freeze U fun i : {i // slot i < slot i₀} => E.freshSeed (z i) (slot i) x)
        (E.split (E.freshSeed (z i₀) (slot i₀) x))) ≤ E.η ^ 5 + E.η ^ 8 := by
  have fewer := (Nat.mul_le_mul_left 2 (Fintype.card_subtype_le fun i => slot i < slot i₀)).trans few
  have frozen_seeds := lowDegreeChoice_family (d := 2 * (E.R₀ + slot i₀) + 2)
    (F := fun i : {i // slot i < slot i₀} => E.freshSeed (z i) (slot i))
    fun i => (fits.B_degree le_self_add _).mono (by have := i.2; omega)
  have private_seed : Ignores (affineSource x₀ U) _ _ (E.freshSeed (z i₀) (slot i₀)) :=
    fits.B_ignores le_rfl le_self_add (le_trans (by have := range i₀; unfold R₁; omega) fits.R₁_le)
      (fits.goodSeed_const good) x₀
  refine (frozen_seeds.pr_le (good := fun _ => True) (by positivity) (fun _ _ => private_seed)
    fun σ v => ¬E.GoodSeed (E.freeze U σ) (E.split v)).trans (add_le_add ?_ ?_)
  · exact Law.ex_le_const _ fun x => fits.pr_bad_seed_le (fits.le_finrank_freeze large fewer _)
  · simpa only [not_true, Law.pr_false, zero_add] using fits.price fewer

variable {c : ι → E.Bin} (alone : ∀ i, slot i = slot i₀ → i = i₀) (used : c i₀ ≠ 0)

include range alone used in
/-- Step 2. With fixed seeds, of which the private one is good, the sum of the terms ignores whatever the private term
ignores. -/
theorem fixed_seeds_uncorrelated (σ : ι → BitString E.m)
    (good : E.GoodSeed (E.freeze U fun i : {i // slot i < slot i₀} => σ i) (E.split (σ i₀))) :
    Uncorrelated (affineSource x₀ U) (2 * (E.R₁ - slot i₀) + 2) (2⁻¹ ^ E.m ^ 3) fun x =>
      ∑ i, c i ⬝ᵥ E.B E.binBits (E.R₁ - slot i) (E.split (σ i)) x := by
  classical
  let f (i : ι) (x : BitString n) := c i ⬝ᵥ E.B E.binBits (E.R₁ - slot i) (E.split (σ i)) x
  have low (i) : E.R₀ ≤ E.R₁ - slot i := by have := range i; unfold R₁; omega
  have private_term (x) := fits.B_ignores fits.binBits_le (low i₀) ((Nat.sub_le _ _).trans fits.R₁_le) good x _ used
  have below : HasDegreeLE (fun x => ∑ i with slot i₀ < slot i, f i x) (2 * (E.R₁ - slot i₀) + 2) :=
    .sum fun i h => ((fits.B_degree (low i) _).dotProduct _).mono
      (by have := (mem_filter.1 h).2; have := range i; unfold R₁; omega)
  refine (Uncorrelated.add_frozen (g := fun x => ∑ i with slot i < slot i₀, f i x)
    (fun x => (private_term x).add_lower below) inf_le_left ?above x₀).congr fun x => ?total
  case above =>
    refine fun x w hw => sum_congr rfl fun i h => ?_
    have unread : E.shorten (E.split (σ i)) w = 0 := congrFun (LinearMap.mem_ker.1 hw.2) ⟨i, (mem_filter.1 h).2⟩
    simp only [f, B, map_add, unread, add_zero]
  case total =>
    show f i₀ x + _ + _ = ∑ i, f i x
    rw [← Fintype.sum_ite_eq' i₀ (f · x)]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain lt | eq | gt := lt_trichotomy (slot i) (slot i₀)
    · simp [lt, lt.not_gt, ne_of_apply_ne slot lt.ne]
    · simp [alone i eq]
    · simp [gt, gt.not_gt, ne_of_apply_ne slot gt.ne']

include large few range good alone used in
/-- The real seeds come from the source. But the whole first round has lower degree than the private term, which
therefore does not notice. -/
theorem bias_terms_le : (bias (affineSource x₀ U) fun x => ∑ i, c i ⬝ᵥ E.term (z i) (slot i) x) ≤ E.η ^ 4 := by
  have first_round := lowDegreeChoice_family (d := 2 * (E.R₁ - slot i₀) + 2) (F := fun i => E.freshSeed (z i) (slot i))
    fun i => (fits.B_degree le_self_add _).mono (by have := range i; have := range i₀; unfold R₁; omega)
  calc _ ≤ _ := first_round.bias_le (by positivity) (fits.fixed_seeds_uncorrelated range x₀ alone used)
    _ ≤ E.η ^ 5 + E.η ^ 8 + E.η ^ 8 := add_le_add (fits.private_seed_good large few range good x₀) <|
        le_trans (by gcongr; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)) (fits.price few)
    _ ≤ E.η ^ 4 := by linarith [fits.three_mul_η_pow_le 5 4, fits.three_mul_η_pow_le 8 4]

end PrivateTerm

/-- **Lemma 9.6.** Every nontrivial parity of the jumps of at most `2L` good candidates has bias at most
`2 ^ (-m/2)`. -/
theorem bias_jumps_le (large : E.m ^ 28 ≤ finrank 𝔽₂ U) (x₀ : BitString n) {I : Finset E.Candidate} (few : #I ≤ 2 * E.L)
    (good : ∀ z ∈ I, E.Good U z) (c : I → E.Bin) (nontrivial : c ≠ 0) :
    (bias (affineSource x₀ U) fun x => ∑ z : I, c z ⬝ᵥ E.jump z x) ≤ E.η ^ 4 := by
  obtain ⟨z₀, used⟩ := Function.ne_iff.1 nontrivial
  obtain ⟨p₀, mem, alone⟩ := exists_private_slot I ((Nat.mul_le_mul_right _ few).trans_lt fits.enough_slots) z₀.val
  have count : Fintype.card (Σ z : I, slots E.q z.val) ≤ 2 * E.L * E.q :=
    calc _ ≤ ∑ _z : I, E.q := Fintype.card_sigma.trans_le <| sum_le_sum fun z _ =>
          (Fintype.card_coe _).trans_le (card_image_le.trans (by simp))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right E.q few
  have := fits.bias_terms_le (ι := Σ z : I, slots E.q z.val) (z := (·.1)) (slot := (·.2)) (c := (c ·.1))
    (i₀ := ⟨z₀, p₀, mem⟩) large (by linarith [fits.few_terms]) (fun i => lt_of_mem_slots i.2.2) (good _ z₀.2) x₀
    (by rintro ⟨z, p, h⟩ (rfl : p = p₀); obtain rfl := Subtype.ext (alone z z.2 h); rfl) used
  simpa only [Fintype.sum_sigma, jump, dotProduct_sum, ← sum_coe_sort (slots E.q _)] using this

end Fits

end AffineExtractors.Election
