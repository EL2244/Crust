import ArbitraryGates.Level.Masks
import ArbitraryGates.Level.Weighted

/-! # The same chance for all words (Section 4.2 and Lemma 11.2)

Permuting is linear. So we split the words into three shares, X = X' + X'' + Δ, guess the permuted form of the first
two, and deliver the third as a mask. The first share is uniform and the second differs from it by a step on an
expander, so the two guesses succeed almost independently. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {T A ω ι : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Strings A] [Fintype A] [DecidableEq A]
  [Strings ω] [AddCommGroup ω] [LinearBits ω] {Routable : Labels T A → Prop} {E c : ℕ}

/-- The three shares still add up after they have moved. -/
theorem permuted_shares [Fintype ι] [Nonempty ι] {π : ι → ι} (bijective : Bijective π) (X X' Δ : ι → ω) :
    permuted π X' + permuted π (X' + Δ ∘ π + X) + Δ = permuted π X := by
  show _ + (permuted π X' + permuted π (Δ ∘ π) + permuted π X) + Δ = _
  rw [permuted_comp bijective, add_assoc _ Δ, LinearBits.add_add_cancel_left, LinearBits.add_add_cancel_middle]

/-- **The weight no longer depends on the words.** It becomes the square of its mean over them. -/
theorem split_into_shares [Fintype ω] {q : Labelled T A ω → ℝ} (guess : RunsNear O E (weighted q) c 0)
    (bounded : ∀ x, |q x| ≤ 1) (delivers : DeliversMasks O E Routable ω c)
    (permutes : ∀ a, Routable a → Bijective (goal a)) (short : len (T × A → ω) < c) :
    RunsNear O E (weighted (ω := ω) fun x => 𝟙[Routable x.1] * ((unif _).ex fun X => q (x.1, X)) ^ 2) (20 * c)
      (2 * Fintype.card (T × A) + 7) := by
  obtain ⟨weight, uniform, draws⟩ := delivers
  -- A run consists of the input, the masks at both ends, and the uniform share X'. It makes two guesses and adds up.
  let Run := (Labelled T A ω × (T × A → ω) × (T × A → ω)) × (T × A → ω)
  have third := (draws.near (E := E) uniform.normLE_masks).pre (γ := Labelled T A ω) (s := 0) fun (a, _) => a
  have first := guess.pre (γ := Run) (s := 0) fun (((a, _), _), X') => (a, X')
  have second := guess.pre (γ := Run × (T × A → ω)) (s := 2 * len (T × A → ω)) fun ((((a, X), _, Δ'), X'), _) =>
    (a, X' + Δ' + X)
  have added := second.map (s := 2 * len (T × A → ω)) fun ((((_, Δ, _), _), Y'), Y'') => Y' + Y'' + Δ
  -- Its output is right, and has the weight with which both guesses succeed.
  let both (x : Labelled T A ω) := (unif _).ex fun X' => q (x.1, X') * ∑ Δ, weight Δ * q (x.1, X' + Δ + x.2)
  have program : RunsNear O E (weighted fun x => 𝟙[Routable x.1] * both x) (20 * c) (2 * Fintype.card (T × A) + 6) := by
    refine (third.bind (first.bind added).average).finish (fun (a, X) Y => ?_) (by omega) (by omega)
    rw [sum_masks_mul, weighted, mul_assoc]
    refine ind_mul_congr fun routable => ?_
    have bijective := permutes a routable
    simp only [both, sum_weighted_mul, moves_eq, ind_pos bijective, one_mul, permuted_shares bijective]
    simp only [← Law.ex_const_mul, ← Law.ex_mul_const, ← Law.ex_sum]
    refine Law.ex_congr _ fun X' => ?_
    rw [← uniform.symmetric _ bijective, mul_sum, sum_mul]
    exact sum_congr rfl fun Δ _ => by ring
  -- By the expander mixing lemma, they succeed almost independently.
  refine program.within (within_weighted fun (a, X) _ => ?_)
  have mixing := uniform.fools.mixing (fun X' => bounded (a, X')) fun X'' => bounded (a, X'' + X)
  rw [ex_unif_comp (law_add_right X) fun X => q (a, X), ← sq] at mixing
  rw [← mul_sub]
  exact abs_ind_mul_le mixing

end ArbitraryGates
