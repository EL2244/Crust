import FeistelBeyondBirthday.Middle.Centring

/-! # Splitting the shifting part by who collides

The tables of the shifting part are `g + ψ`. The key `g` is fixed, and the entries of `ψ` are independent samples from a distribution `U`
with small support. On tests, the transition operator is a sum with one term for each *pattern*, which says for every round which
plaintexts collide in it. This is Step 1 in the proof of Proposition 12.1. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Middle
variable {G : Type} [DecidableEq G] {s t : ℕ}

/-- The plaintexts that share their entry with another, when plaintext `a` reads `y a`. -/
def colliding (y : Fin t → G) : Finset (Fin t) := {a | ∃ a', a' ≠ a ∧ y a' = y a}

variable [AddCommGroup G] [Fintype G] (U : Law G)

/-- The network whose tables are those of `g`, with an independent shift from `U` added to every entry. -/
def shifted (g : Fin s → G → G) : Law (Perm (G × G)) := ((U.iid G).iid (Fin s)).map fun ψ => network feistelRound (g + ψ)

/-- One shifted round, restricted to the tuples in which exactly the plaintexts of `C` collide, and followed by centring. -/
def step (g : G → G) (C : Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) (X : Fin t → G × G) : ℝ :=
  if (colliding fun a => (X a).2) = C then (U.iid G).ex fun ψ => centre φ fun a => feistelRound (g + ψ) (X a) else 0

/-- The term of the pattern `C`. -/
def term : {s : ℕ} → (Fin s → G → G) → (Fin s → Finset (Fin t)) → ((Fin t → G × G) → ℝ) → (Fin t → G × G) → ℝ
  | 0, _, _, φ => φ
  | _ + 1, g, C, φ => step U (g 0) (C 0) (term (Fin.tail g) (Fin.tail C) φ)

omit [DecidableEq G] [Fintype G] in
theorem tail_add_cons (g : Fin (s + 1) → G → G) (ψ : G → G) (ψs : Fin s → G → G) :
    Fin.tail (g + Fin.cons ψ ψs) = Fin.tail g + ψs := funext fun h => by simp [Fin.tail]

omit [DecidableEq G] in
theorem transition_shifted_succ (g : Fin (s + 1) → G → G) (φ : (Fin t → G × G) → ℝ) (X : Fin t → G × G) :
    transition (shifted U g) φ X =
      (U.iid G).ex fun ψ => transition (shifted U (Fin.tail g)) φ fun a => feistelRound (g 0 + ψ) (X a) := by
  simp only [transition, shifted, Law.ex_map, ex_iid_succ, network, firstRounds_tail, tail_add_cons]
  rfl

theorem transition_shifted_eq_sum (g : Fin s → G → G) {φ : (Fin t → G × G) → ℝ} (hφ : IsTest φ) :
    transition (shifted U g) φ = fun X => ∑ C, term U g C φ X := by
  induction s with
  | zero => funext X; simp [transition, shifted, term, network]
  | succ s ih =>
    funext X
    calc _ = (U.iid G).ex fun ψ => centre (transition (shifted U (Fin.tail g)) φ) fun a => feistelRound (g 0 + ψ) (X a) := by
          simp only [transition_shifted_succ, centre_eq_self (hφ.transition _).sum_eq_zero]
      _ = ∑ C₀, ∑ C, step U (g 0) C₀ (term U (Fin.tail g) C φ) X := by
          rw [sum_comm]
          simp only [ih, centre_sum, Law.ex_sum, step, sum_ite_eq, mem_univ, ite_true]
      _ = _ := by
          rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Finset (Fin t)), Fintype.sum_prod_type]
          rfl

end Middle

end FeistelBeyondBirthday
