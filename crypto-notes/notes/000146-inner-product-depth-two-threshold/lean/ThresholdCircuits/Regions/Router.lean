import ThresholdCircuits.Regions.Tiles

/-!
# What a router does

Each vertex of a cluster has a string for each other vertex. A router replaces these direct wires by a sum of networks
that use only the edges of the cluster. It takes the place of the paper's reroutings of an orbit, with their outcomes.
`Routers.lean` constructs routers, and the stages use only what is stated here.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {V V' Γ G O : Type} {N : ℕ}

/-- A router for a cluster with vertices `Γ` and generators `G`, and for tokens of `N` bits. -/
structure Router (Γ G : Type) [Fintype Γ] (N : ℕ) where
  Outcome : Type
  [fintype : Fintype Outcome]
  /-- The entry at a vertex depends on its outcome, on the strings that it sends to each vertex of the cluster, on
  those that it receives from each, and on those on its edges. -/
  node : Γ → Outcome → (Γ → List (Bits N)) → (Γ → List (Bits N)) → (G × Bool → List (Bits N)) → ℤ
  counters : Outcome → Counters
  /-- A bound on the string on each edge. -/
  edge : Outcome → G × Bool → ℕ
  /-- A bound on the received strings together. -/
  received : Outcome → ℕ
  /-- A bound on all of these, in terms of which we measure the cost of the node. -/
  volume : Outcome → ℕ
  short : ∀ p o b b' e, node p o b b' e ≠ 0 → (∀ k, (e k).length ≤ edge o k) ∧ ∑ a, (b' a).length ≤ received o
  edge_le : ∀ o k, edge o k ≤ volume o
  received_le : ∀ o, received o ≤ volume o

attribute [instance] Router.fintype

namespace Router

variable [Fintype Γ] (𝓡 : Router Γ G N) (step : G → Γ → Γ)

/-- The value of a term, when `p` sends `b p a` to `a`, and `a` receives `b' p a`. -/
def value (b b' : Γ → Γ → List (Bits N)) {B : ℕ} (t : Γ → Tile 𝓡.Outcome G (Bits N) B) : ℤ :=
  tileValue step (fun p o => 𝓡.node p o (b p) (b' · p)) t

/-- The entries of a node have `H` binary digits for each unit of its squared volume, and degree `m` for each unit of
its volume. There are at most `count` outcomes, and their counters are at most `few`. -/
structure Costs (code : Code (Bits N)) (H s m count few : ℕ) : Prop where
  abs_le : ∀ p o b b' e, |𝓡.node p o b b' e| ≤ 2 ^ (H * 𝓡.volume o ^ 2)
  cheap : ∀ p o {Ω ι : Type} {cells : Ω → ι → ℕ} {b b' : Γ → Ω → List (Bits N)} {e : G × Bool → Ω → List (Bits N)},
    (∀ a, ∃ n, IsString code cells n (b a)) → (∀ a, ∃ n, IsString code cells n (b' a)) →
    (∀ k, ∃ n, IsString code cells n (e k)) →
      Cheap cells s (m * 𝓡.volume o) fun ω => 𝓡.node p o (b · ω) (b' · ω) (e · ω)
  card_le : Fintype.card 𝓡.Outcome ≤ count
  bounded : ∀ o, (𝓡.counters o).Bounded few

variable {𝓡} in
theorem Costs.mono {code : Code (Bits N)} {H H' s s' m m' count count' few : ℕ} (h : 𝓡.Costs code H s m count few)
    (hH : H ≤ H') (hs : s ≤ s') (hm : m ≤ m') (hcount : count ≤ count') : 𝓡.Costs code H' s' m' count' few where
  abs_le p o b b' e := (h.abs_le p o b b' e).trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hH))
  cheap p o _ _ _ _ _ _ hb hb' he := (h.cheap p o hb hb' he).mono hs (Nat.mul_le_mul_right _ hm)
  card_le := h.card_le.trans hcount
  bounded := h.bounded

variable [Fintype G] [Fintype V]

/-- The sum of the squared lengths of the strings at a vertex. -/
def traffic (o : 𝓡.Outcome) : ℕ := ∑ k, 𝓡.edge o k ^ 2 + 𝓡.received o ^ 2

/-- The outcomes `o` are as good as can be expected for a demand of `Y`. Up to the excess, their traffic is at most
`C₀ Y`. The point is that `C₀` does not depend on the cluster, while `C` may. -/
structure Tame (R : Rounds) (C₀ C Y : ℕ) (o : V → 𝓡.Outcome) : Prop where
  traffic : ((∑ v, 𝓡.traffic (o v) : ℕ) : ℝ) ≤ (C₀ * Y + Fintype.card V * C : ℕ) + R.excess (∑ v, 𝓡.counters (o v))
  work : ∑ v, 𝓡.volume (o v) ^ 2 ≤ C * (Y + Fintype.card V)

/-- **The router works** for strings of at most `B` tokens. -/
structure Works [DecidableEq Γ] [DecidableEq G] (R : Rounds) (C₀ C B : ℕ) : Prop where
  volume_le : ∀ o, 𝓡.volume o ≤ C * (B + 1)
  /-- The test that the strings `b'` received are the strings `b` sent expands into the terms. The mass is so small that
  it can be summed over `b'`. -/
  expands : ∀ B' ≥ C * (B + 1), ∀ b b' : Γ → Γ → List (Bits N), (∀ p a, (b p a).length ≤ B) →
    Expands R.count (if b = b' then 1 else 0) (fun t : Γ → Tile 𝓡.Outcome G (Bits N) B' => ∑ p, 𝓡.counters (t p).1)
      (𝓡.value step b b') (2 ^ (2 * N * ∑ p, ∑ a, (b' p a).length))⁻¹
  tame : ∀ {B' b b'} {t : Γ → Tile 𝓡.Outcome G (Bits N) B'}, 𝓡.value step b b' t ≠ 0 →
    𝓡.Tame R C₀ C (Fintype.card Γ * ∑ p, ∑ a, (b p a).length ^ 2) fun p => (t p).1

namespace Tame

variable {𝓡} {R : Rounds} {C₀ C Y Y' : ℕ} {o : V → 𝓡.Outcome}

theorem mono (h : 𝓡.Tame R C₀ C Y o) (le : Y ≤ Y') : 𝓡.Tame R C₀ C Y' o :=
  ⟨h.traffic.trans (add_le_add (Nat.cast_le.2 (by gcongr)) le_rfl), h.work.trans (by gcongr)⟩

theorem of_equiv [Fintype V'] (e : V' ≃ V) (h : 𝓡.Tame R C₀ C Y fun v => o (e v)) : 𝓡.Tame R C₀ C Y o := by
  constructor <;> simp only [← e.sum_comp, ← Fintype.card_congr e]
  exacts [h.traffic, h.work]

/-- The guarantees of several clusters add up. -/
theorem sum [Fintype O] {Y : O → ℕ} {o : V × O → 𝓡.Outcome} (h : ∀ a, 𝓡.Tame R C₀ C (Y a) fun v => o (v, a)) :
    𝓡.Tame R C₀ C (∑ a, Y a) o := by
  constructor <;> simp only [Fintype.sum_prod_type_right, Fintype.card_prod]
  · rw [Nat.cast_sum, Rounds.excess_sum]
    refine (sum_le_sum fun a _ => (h a).traffic).trans_eq ?_
    rw [sum_add_distrib, ← Nat.cast_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul,
      mul_left_comm, mul_assoc]
  · refine (sum_le_sum fun a _ => (h a).work).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card O)]

end Tame

end Router

end ThresholdCircuits
