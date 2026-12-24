import Shared.Quantum.Algorithms.Composition
import Shared.Probability.Concentration.Hoeffding

/-! # Reducing the error of a query algorithm -/

noncomputable section
namespace Shared.Quantum
open Finset
variable {K Q α : Type} [Fintype Q] [DecidableEq Q] [Nonempty α] {O : K → Op Q} {p : K → Law α} {q : ℕ}

/-- If an answer has probability at least 1/2 + ε, then the majority of `n` runs misses it with probability at most e^(-2nε²). -/
theorem HasQueryAlgorithm.majority (hO : ∀ k, IsUnitary (O k)) (h : HasQueryAlgorithm O p q) (n : ℕ) :
    ∃ p' : K → Law α, HasQueryAlgorithm O p' (n * q) ∧
      ∀ k a (ε : ℝ), 0 ≤ ε → 1 / 2 + ε ≤ (p k).pr (· = a) → (p' k).pr (· ≠ a) ≤ Real.exp (-(2 * n * ε ^ 2)) := by
  classical
  have winner (x : Fin n → α) : ∃ b, ∀ a, b ≠ a → 2 * (univ.filter fun i => x i = a).card ≤ n := by
    by_cases some : ∃ b, n < 2 * (univ.filter fun i => x i = b).card
    · obtain ⟨b, hb⟩ := some
      refine ⟨b, fun a hab => ?_⟩
      have := card_le_univ ((univ.filter fun i => x i = b) ∪ univ.filter fun i => x i = a)
      rw [card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' => hab (h.symm.trans h')), Fintype.card_fin] at this
      omega
    · exact ⟨Classical.arbitrary α, fun a _ => not_lt.1 fun h => some ⟨a, h⟩⟩
  choose vote hvote using winner
  refine ⟨_, (h.iid hO n).map vote, fun k a ε hε ha => ?_⟩
  have tail := Law.hoeffding_majority (fun _ : Fin n => p k) (fun _ b => b = a) (fun _ => ha) hε
  rw [Fintype.card_fin] at tail
  rw [Law.pr_map]
  exact le_trans (Law.pr_mono _ fun x hx => hvote x a hx) tail

end Shared.Quantum
