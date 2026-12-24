import LubyRackoffSix.Distinguishers.SixRounds

/-!
# Theorem 1.1 as a comparison of two counts

This is a check on the definitions. The bound for one user is stated once more, with nothing but Mathlib and this file: the
rounds are written out, an attacker is a function from the answers so far to the next query, and a probability is a fraction.
-/

noncomputable section
namespace LubyRackoffSix.ByCounting
open Cryptography

/-- A key consists of six tables. -/
abbrev Key (G H : Type) := (H → G) × (G → H) × (H → G) × (G → H) × (H → G) × (G → H)

variable {G H Q R Ω : Type} [Group G] [Group H]

/-- Six rounds. -/
def encrypt : Key G H → G × H → G × H
  | (f₁, f₂, f₃, f₄, f₅, f₆), (x₀, x₁) =>
    let x₂ := x₀ * f₁ x₁; let x₃ := x₁ * f₂ x₂; let x₄ := x₂ * f₃ x₃
    let x₅ := x₃ * f₄ x₄; let x₆ := x₄ * f₅ x₅; let x₇ := x₅ * f₆ x₆
    (x₆, x₇)

/-- The same rounds, backward. -/
def decrypt : Key G H → G × H → G × H
  | (f₁, f₂, f₃, f₄, f₅, f₆), (x₆, x₇) =>
    let x₅ := x₇ * (f₆ x₆)⁻¹; let x₄ := x₆ * (f₅ x₅)⁻¹; let x₃ := x₅ * (f₄ x₄)⁻¹
    let x₂ := x₄ * (f₃ x₃)⁻¹; let x₁ := x₃ * (f₂ x₂)⁻¹; let x₀ := x₂ * (f₁ x₁)⁻¹
    (x₀, x₁)

theorem decrypt_encrypt (k : Key G H) (x : G × H) : decrypt k (encrypt k x) = x := by simp [encrypt, decrypt]

/-- The answers of the oracle `O` to `q` queries, each of which `next` chooses from the earlier answers. -/
def answers (next : List R → Q) (q : ℕ) (O : Q → R) : List R := (fun past => O (next past) :: past)^[q] []

/-- The fraction of the elements of `Ω` that satisfy `E`. -/
def fraction (E : Ω → Prop) : ℝ := Nat.card {ω // E ω} / Nat.card Ω

private theorem exists_queryAlg (next : List R → Q) (accept : List R → Bool) (q : ℕ) (start : List R) :
    ∃ D : QueryAlg Q R Bool, D.AtMost q ∧ ∀ O, D.run O = accept ((fun past => O (next past) :: past)^[q] start) := by
  induction q generalizing start with
  | zero => exact ⟨.ret (accept start), trivial, fun _ => rfl⟩
  | succ q ih =>
    choose D few run using ih
    exact ⟨.ask (next start) fun r => D (r :: start), fun _ => few _, fun O => run _ O⟩

/-- An attacker accepts nearly the same fraction of the keys as of all permutations. -/
theorem six_rounds_by_counting [Fintype G] [Fintype H] {N q : ℕ} (size : N = min (Fintype.card G) (Fintype.card H))
    (few : 24 * q ≤ N) (next : List (G × H) → Bool × G × H) (accept : List (G × H) → Bool) :
    |(fraction fun k : Key G H => accept (answers next q fun (forward, x) => if forward then encrypt k x else decrypt k x)) -
      fraction fun π : Equiv.Perm (G × H) => accept (answers next q fun (forward, x) => if forward then π x else π.symm x)| ≤
      100 * q ^ 2 / N ^ 2 := by
  subst size
  obtain ⟨D, short, run⟩ := exists_queryAlg next accept q []
  have keys E : (twoWayOracle (Ψ₆ G H)).pr E =
      (unif (Key G H)).pr fun k => E fun (forward, x) => if forward then encrypt k x else decrypt k x := by
    simp only [Law.pr, ex_unif_pair]
    rfl
  have bound := six_rounds G H q few D short
  simp only [QueryAlg.advantage, keys, idealPermutation, pr_law, run, pr_unif'] at bound
  exact bound

end LubyRackoffSix.ByCounting
