import Mathlib

/-!
# Systems of chains, and the three properties

The count of keys is pure combinatorics. All that it knows of chains is that each has a key and an entry at every position,
that the key and any one entry determine it, and that three properties hold. A chain here has an entry at every position,
known or not, so the chains of a subword are the same objects with fewer conditions on them.
-/

namespace OneKey
open Finset

/-- Chains `C` with keys in `K` and entries in `α`. At position `i`, `known i` is the paper's `Qᵢ` and `forward i` is
`Qᵢ⁺`. -/
structure ChainSystem (K C α : Type) where
  key : C → K
  entry : ℕ → C → α
  known : ℕ → Finset α
  forward : ℕ → Finset α
  eq_of_key_of_entry : ∀ i f g, key f = key g → entry i f = entry i g → f = g

/-- The paper's `W`: what one more position costs in the induction. -/
noncomputable def loss (r n : ℕ) : ℝ := (64 * r * n) ^ 3

namespace ChainSystem

variable {K C α : Type} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq α] (c : ChainSystem K C α)

/-- The number of chains with key `k` whose entry at each position `i ∈ I` lies in `U i`. -/
def count (I : Finset ℕ) (U : ℕ → Finset α) (k : K) : ℕ := #{f | c.key f = k ∧ ∀ i ∈ I, c.entry i f ∈ U i}

/-- **Codegree.** At most `bound` known chains with a key in `keys` join two given entries at the positions `s` and `t`. -/
def Codegree (keys : Finset K) (s t bound : ℕ) : Prop :=
  ∀ e e', #{f | c.key f ∈ keys ∧ c.entry s f = e ∧ c.entry t f = e' ∧ ∀ i ∈ Icc s t, c.entry i f ∈ c.known i} ≤ bound

/-- **Sum-capture**, on the positions `s, s + 1, s + 2`, where at most `q` entries are known in the middle. -/
def SumCapture (n q s : ℕ) : Prop :=
  ∀ U : ℕ → Finset α, (∀ i, U i ⊆ c.known i) →
    (∑ k, c.count (Icc s (s + 2)) U k : ℕ) ≤
      n * (4 * q * #(U s) * #(U (s + 2)) / (3 * 2 ^ n) + 4 * √(n * q * #(U s) * #(U (s + 2))))

/-- A sample `S` does not predict the answers in the entries `F` at position `h` much better than chance does, unless it is
large. The positions `A` lie on the side of the query, and the positions `B` on the side of the answer. Only keys with at most
`θL` chains on the first side and `θR` on the second take part, and each answer counts at most `θ` times. -/
def Unpredicted (n h : ℕ) (F : Finset α) (A B : Finset ℕ) : Prop :=
  ∀ S : ℕ → Finset α, (∀ i, S i ⊆ c.known i) → S h = c.known h →
    ∀ θL ∈ Icc 1 (2 ^ n), ∀ θR ∈ Icc 1 (2 ^ n), ∀ θ ∈ Icc 1 (2 ^ n),
      ∑ e ∈ F, min θ #{f | c.entry h f = e ∧ (∀ i ∈ A ∪ B, c.entry i f ∈ S i) ∧
          c.count (insert h A) S (c.key f) ≤ θL ∧ c.count B S (c.key f) ≤ θR} ≤
        2 * θL * θR + 3 * n * (∑ i ∈ A ∪ B, #(S i) + 2) * θ

/-- **Prediction**, at a position `h` between `s` and `t`, for forward queries and for inverse queries. -/
def Prediction (n s h t : ℕ) : Prop :=
  c.Unpredicted n h (c.forward h) (Ico s h) (Ioc h t) ∧ c.Unpredicted n h (c.known h \ c.forward h) (Ioc h t) (Ico s h)

/-- The three properties hold for all subwords of the positions `first, …, last`, with at most `q i` known entries at `i`. -/
structure Typical (keys : Finset K) (r n : ℕ) (q : ℕ → ℕ) (first last : ℕ) : Prop where
  card_known : ∀ i, #(c.known i) ≤ q i
  neighbours : ∀ s, first ≤ s → s + 1 ≤ last → c.Codegree keys s (s + 1) n
  codegree : ∀ s t, first ≤ s → s < t → t ≤ last → c.Codegree keys s t (r * n ^ 2)
  sumCapture : ∀ s, first ≤ s → s + 2 ≤ last → c.SumCapture n (q (s + 1)) s
  prediction : ∀ s h t, first ≤ s → s < h → h < t → t ≤ last → c.Prediction n s h t

end ChainSystem

/-- In every subword of four or more positions, the budget at one end recurs next to the other end. This holds if all
positions but one have the same budget. -/
def EndsRecur (q : ℕ → ℕ) (first last : ℕ) : Prop :=
  ∀ s t, first ≤ s → s + 3 ≤ t → t ≤ last → q s = q (t - 1) ∨ q t = q (s + 1)

end OneKey
