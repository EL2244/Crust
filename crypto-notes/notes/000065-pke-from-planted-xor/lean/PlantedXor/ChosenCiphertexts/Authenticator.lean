import Shared.Cryptography.Definitions.Attackers
import Shared.Cryptography.OneWay.LinearHash

/-! # Many attempts against a one-time authenticator

The authenticator is the library's `affineHash`. Its key is a uniform affine map, whose value at one message says nothing
about its value at another. An attempt is a ciphertext, which `parse` splits into a message and its authenticator. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography

variable {B C : Type} [Bits B] {k Q : ℕ}

/-- Before an authenticator has been seen, each attempt at a valid pair succeeds with probability `2 ^ (-k)`. -/
theorem pr_guess (parse : C → B × Str k) {attempts : List C} (few : attempts.length ≤ Q) :
    ((unif (HashKey B (Fin k))).pr fun κ => ∃ c ∈ attempts, affineHash κ (parse c).1 = (parse c).2) ≤ Q * (1 / 2 ^ k) := by
  classical
  simp only [← List.mem_toFinset]
  grw [Law.pr_exists_mem_le_card_mul _ _ fun c _ => pr_affineHash_eq (parse c).1 (parse c).2, List.toFinset_card_le, few,
    Fintype.card_fin]

/-- After the authenticator of `b` has been seen, so does each attempt at another valid pair. -/
theorem pr_forge [Faithful B] (parse : C ≃ B × Str k) (b : B) (attempts : Str k → List C)
    (few : ∀ σ, (attempts σ).length ≤ Q) :
    ((unif (HashKey B (Fin k))).pr fun κ => ∃ c ∈ attempts (affineHash κ b),
      c ≠ parse.symm (b, affineHash κ b) ∧ affineHash κ (parse c).1 = (parse c).2) ≤ Q * (1 / 2 ^ k) := by
  let attempt (i : Fin Q) (σ : Str k) : B × Str k := ((attempts σ).map parse).getD i (b, σ)
  refine (Law.pr_mono _ ?_).trans
    ((Law.pr_exists_le_card_mul_const _ fun i => pr_affineHash_forged b (attempt i)).trans_eq (by simp))
  rintro κ ⟨c, mem, new, valid⟩
  obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mem
  refine ⟨⟨i, lt.trans_le (few _)⟩, ?_⟩
  rw [show attempt ⟨i, _⟩ (affineHash κ b) = parse c by simp [attempt, lt, eq]]
  exact ⟨fun same => new (parse.eq_symm_apply.2 (Prod.ext same (by rw [← valid, same]))), valid⟩

end PlantedXor
