import OneKey.Game.History
import OneKey.Ratio.Paths

/-!
# Keyed permutations, words and chains

A word is a sequence of letters with a keyed permutation, its link, after each. Words here are infinite, and the paper's
words and subwords are their intervals of positions. A chain for a key consists of known entries, one at each position of an
interval, such that each link sends the output of one entry to the input of the next.
-/

noncomputable section
namespace OneKey
open Equiv Finset

variable {ι K X : Type} [DecidableEq X]

/-- At most `μ` keys send a given input to a given output. -/
def Multiplicity [Fintype K] (ψ : K → Perm X) (μ : ℕ) : Prop := ∀ v u, #{k | ψ k v = u} ≤ μ

theorem Multiplicity.symm [Fintype K] {ψ : K → Perm X} {μ : ℕ} (h : Multiplicity ψ μ) :
    Multiplicity (fun k => (ψ k).symm) μ := fun v u =>
  (congrArg card (filter_congr fun k _ => by rw [symm_apply_eq, eq_comm])).trans_le (h u v)

/-- Letters joined by keyed permutations. `link t` leads from position `t` to position `t + 1`. -/
structure Word (ι K X : Type) where
  letter : ℕ → Letter ι
  link : ℕ → K → Perm X

/-- The entries of `Q`, each followed by `ψ`. -/
def linked (Q : Finset (X × X)) (ψ : Perm X) : Finset (X × X) := Q.image fun e => (e.1, ψ e.2)

theorem mem_linked {Q : Finset (X × X)} {ψ : Perm X} {e : X × X} : e ∈ linked Q ψ ↔ (e.1, ψ.symm e.2) ∈ Q := by
  rw [linked, mem_image]
  exact ⟨by rintro ⟨e, he, rfl⟩; simpa using he, fun he => ⟨_, he, by simp⟩⟩

theorem card_linked (Q : Finset (X × X)) (ψ : Perm X) : #(linked Q ψ) = #Q :=
  card_image_of_injective _ fun e e' eq => by simpa [Prod.ext_iff] using eq

theorem contains_linked {Q : Finset (X × X)} {ψ π : Perm X} : Contains (ψ * π) (linked Q ψ) ↔ Contains π Q := by
  simp only [Contains, linked, forall_mem_image, Perm.mul_apply, ψ.injective.eq_iff]

namespace Word

variable [DecidableEq ι] [Fintype X] (w : Word ι K X) (h : History ι X) (k : K)

/-- The known ways to get from an input at position `t` to the input at position `t + 1`, under the key `k`. -/
def edges (t : ℕ) : Finset (X × X) := linked (table h (w.letter t)) (w.link t k)

/-- The number of chains for the key `k` on the positions `i, …, j - 1`. Their length is `j - i`. -/
def chains (i j : ℕ) : ℕ := #(starts (w.edges h k) i j)

variable {h} {ω : World ι X} {i j i' j' : ℕ}

omit [Fintype X] in
theorem isPartialPerm_edges (c : Consistent ω h) (t : ℕ) : IsPartialPerm (w.edges h k t) :=
  (contains_linked.2 (c.contains _)).isPartialPerm

/-- A chain is determined by any part of it. -/
theorem chains_anti (c : Consistent ω h) (hi : i ≤ i') (le : i' ≤ j') (hj : j' ≤ j) : w.chains h k i j ≤ w.chains h k i' j' :=
  card_le_of_paths (fun t _ _ => w.isPartialPerm_edges k c t) ⟨le_rfl, by omega⟩ ⟨hi, le.trans hj⟩ fun _ hx =>
    (mem_starts.1 hx).imp fun p a => ⟨a.1, a.2, mem_starts.2 ⟨p, a.1.mono hi hj, rfl⟩⟩

theorem chains_le_card_table (lt : i < j) : w.chains h k i j ≤ #(table h (w.letter i)) :=
  le_trans (card_le_card fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_starts.1 hx
    exact mem_inputs.2 ⟨_, mem_linked.1 (hp i le_rfl lt)⟩) (card_image_le (f := Prod.fst))

end Word
end OneKey
