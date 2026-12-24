import WeightedVote.Definitions.Security
import Shared.Cryptography.Basic
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# Two definitions of a weak pseudorandom function

The library compares random examples of the function with those of a uniform function. Definition 3.2 of the paper
compares them with a uniform string. The two differ only when an input is repeated, so asymptotically they agree.
-/

namespace WeightedVote
open Complexity Cryptography Filter

/-- Random examples of a uniform function are uniform, unless an input is repeated. -/
theorem close_examples_unif (N q : ℕ) :
    Close (q ^ 2 / 2 ^ N) ((unif (Str N → F2)).bind (examples q)) (unif (Fin q → Str N × F2)) := by
  have zip : (law fun (p : (Fin q → Str N) × Str q) i => (p.1 i, p.2 i)) = unif _ :=
    law_bijective (Equiv.arrowProdEquivProdArrow (Fin q) _ _).symm.bijective
  have inputs_first : (unif (Str N → F2)).bind (examples q) =
      (unif (Fin q → Str N)).bind fun x => law fun (f : Str N → F2) i => (x i, f (x i)) := Law.bind_comm ..
  rw [inputs_first, ← zip, law_prod]
  refine (Close.of_bad _ (bad := fun x => ¬Function.Injective x) fun x distinct => ?_).mono
    (pr_not_injective.trans (by simp))
  exact law_comp (law_restrict (not_not.1 distinct)) fun (y : Str q) i => (x i, y i)

/-- For circuits far smaller than `2 ^ N`, a statistical distance of `q² / 2 ^ N` does not matter. -/
private theorem replace_ideal {L : Level} [L.IsStandard] {μ ν π : ∀ N q : ℕ, Law (Fin q → Str N × F2)}
    (close : ∀ N q : ℕ, Close (q ^ 2 / 2 ^ N) (ν N q) (π N q)) (h : L fun N S ε => ∀ q ≤ S, μ N q ≈[S, ε] ν N q) :
    L fun N S ε => ∀ q ≤ S, μ N q ≈[S, ε] π N q := by
  refine Level.reduce h (by monotonic) (by monotonic) 4 ?_
  filter_upwards [eventually_ge_atTop 2] with N two S hS small secure q hq
  have le : S ≤ S ^ 4 := Nat.le_self_pow (by omega) S
  have S2 : (2 : ℝ) ≤ S := mod_cast two.trans hS
  have small : (S : ℝ) ^ 4 ≤ 2 ^ N := mod_cast small
  refine ((secure q (hq.trans le)).trans (close N q).indist).mono le ?_
  calc 1 / (S : ℝ) ^ 4 + q ^ 2 / 2 ^ N ≤ S ^ 2 / (S : ℝ) ^ 4 + S ^ 2 / (S : ℝ) ^ 4 := by gcongr; nlinarith
    _ = 2 / (S : ℝ) / S := by field_simp; ring
    _ ≤ 1 / (S : ℝ) := by gcongr; exact (div_le_one (by linarith)).2 S2

/-- The library's notion of a weak pseudorandom function is that of Definition 3.2. -/
theorem isWeakPRF_iff {L : Level} [L.IsStandard] {K : ℕ → Type} [∀ N, Finite (K N)] [∀ N, Nonempty (K N)]
    {F : ∀ N, K N → Str N → F2} :
    IsWeakPRF L F ↔ L fun N S ε => ∀ q ≤ S, Pseudorandom ((law (F N)).bind (examples q)) S ε :=
  ⟨replace_ideal close_examples_unif, replace_ideal fun N q => (close_examples_unif N q).symm⟩

end WeightedVote
