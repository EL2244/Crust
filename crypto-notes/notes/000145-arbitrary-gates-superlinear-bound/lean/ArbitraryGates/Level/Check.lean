import ArbitraryGates.Level.Masks
import ArbitraryGates.Level.Weighted

/-! # Guess the words, check the hashes (Sections 3.2 and 4.1)

The hash of a word is its inner product with the mask of its destination. We compare it with the hash of the word that
was guessed there, and change the sign of the run if they differ. A right guess always keeps its weight. For a wrong
one, the signs cancel up to the bias of the masks: exactly for a near miss, and otherwise up to an exponentially small
error. (The paper uses longer hashes and gives a run the weight zero if they differ.) -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {T A ω ι : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Strings A] [Fintype A] [DecidableEq A]
  [Strings ω] [AddCommGroup ω] [LinearBits ω] {Routable : Labels T A → Prop} {E c : ℕ}

/-- The sign of a run is a character of the masks, and it is the trivial character only if the guess `Y` is right. -/
theorem sign_of_hashes [Fintype ι] [Nonempty ι] {π : ι → ι} (bijective : Bijective π) (X Y Δ : ι → ω) :
    character Y Δ * character X (Δ ∘ π) = character (Y + permuted π X) Δ := by
  rw [add_character, character_pi X, character_pi (permuted π X), ← bijective.prod_comp fun p => character _ (Δ p)]
  simp only [permuted_apply bijective, comp_apply]

/-- **Only the right guess survives the check.** -/
theorem check_hashes [Fintype ω] {guess : Labelled T A ω → (T × A → ω) → ℝ} (guesses : Runs O 1 guess c)
    (norm : NormLE guess 1) (delivers : DeliversMasks O E Routable ω c)
    (permutes : ∀ a, Routable a → Bijective (goal a)) (short : len (T × A → ω) < c) :
    RunsNear O E (weighted fun x => 𝟙[Routable x.1] * guess x (permuted (goal x.1) x.2)) (20 * c) 0 := by
  obtain ⟨weight, uniform, draws⟩ := delivers
  let mistake (x : Labelled T A ω) (Y : T × A → ω) := Y + permuted (goal x.1) x.2
  -- A run consists of the input, the guess, and the masks at both ends. It outputs the guess, with a sign.
  let Run := (Labelled T A ω × (T × A → ω)) × (T × A → ω) × (T × A → ω)
  have there := isSignedSum_character (γ := Run) (fun ((_, Y), _) => Y) fun (_, Δ, _) => Δ
  have here := isSignedSum_character (γ := Run) (fun (((_, X), _), _) => X) fun (_, _, Δ') => Δ'
  have output := Runs.of_gates (O := O) (N := 1) (α := Run) (s := 0) fun ((_, Y), _) => Y
  have steps := guesses.bind <| (draws.pre (s := 0) fun ((a, _), _) => a).bind <|
    output.mul (M := 0) (there.mul here) (by simp [abs_mul])
  have program : Runs O 1 (fun x Y => 𝟙[Routable x.1] * (∑ Δ, weight Δ * character (mistake x Y) Δ) * guess x Y)
      (20 * c) := by
    refine steps.finish (fun (a, X) Y => ?_) (by omega)
    refine .trans ?_ (sum_eq_single Y (fun _ _ other => by simp [other.symm]) (by simp)).symm
    rw [sum_masks_mul, mul_comm]
    refine congrArg _ (ind_mul_congr fun routable => ?_)
    simp only [mistake, sign_of_hashes (permutes a routable), ind_true, mul_one]
  -- For uniform masks, the mean of the sign would be 1 for the right guess and 0 for every other.
  have ideal (x Y) : weighted (fun x => 𝟙[Routable x.1] * guess x (permuted (goal x.1) x.2)) x Y =
      𝟙[Routable x.1] * 𝟙[mistake x Y = 0] * guess x Y := by
    rw [weighted, moves_eq, LinearBits.add_eq_zero, mul_assoc, mul_assoc]
    refine ind_mul_congr fun routable => ?_
    rw [ind_pos (permutes _ routable), one_mul, mul_comm]
    exact ind_mul_congr fun right => by rw [right]
  refine ⟨((norm.smul (fun x Y => ?_) zero_le_one).congr ideal).mono (by simp), _, program, ?_⟩
  · exact abs_ind_mul_le ((abs_ind _).trans_le (ind_le_one _))
  -- Our masks fool every character.
  simp only [ideal, ← sub_mul, ← mul_sub]
  exact (norm.smul (fun x Y => abs_ind_mul_le (uniform.fools (mistake x Y))) (by positivity)).mono (by simp)

end ArbitraryGates
