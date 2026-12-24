import TwoSource.Condenser.Elections
import TwoSource.Condenser.Counting
import TwoSource.GoodSeeds.Definition
import TwoSource.NorCircuits.Circuit

/-!
# What the analysis needs from the components and the parameters
-/

noncomputable section

namespace TwoSource.Elections

variable {α Label Seed Advice β : Type} [Fintype Seed] [Nonempty Seed] [Fintype Advice] [Fintype β] [Nonempty β]

/-- The conditions under which `m` elections are fair and simple on `u` sources of min-entropy `L`. -/
structure Guarantees (E : Elections α Label Seed Advice β) (m u L : ℕ) where
  /-- The labels of each level. -/
  labels : ℕ → Set Label
  /-- The factor by which the products grow at each layer. -/
  g : ℕ
  /-- The number of good voters that are almost independent. -/
  t : ℕ
  /-- A label is bad if more than `e` of its seeds or symbols are. -/
  e : ℕ
  /-- The length of the name of a bad label of each level. -/
  nameLength : ℕ → ℕ
  /-- A bound on the length of every name. -/
  κ : ℕ
  /-- The error of a voter with a good seed. -/
  ε : ℝ
  /-- The voters use a function for which most seeds are good. -/
  voters : MostSeedsGood E.extract L (2 * t) ε
  /-- Few labels of level 1 give many seeds in a given tiny set. -/
  sampler : ∀ B : Seed → Prop, (unif Seed).pr B ≤ u * ε →
    AtMost (2 ^ nameLength 1) fun z => z ∈ labels 1 ∧ ¬AtMost e fun a => a < E.W ∧ B (E.sample z a)
  symbol_mem : ∀ j f c, E.symbol j f c ∈ labels j
  /-- Few codewords have many symbols in a given small set. -/
  list_recovery : ∀ j, 0 < j → j < E.h → ∀ B : Label → Prop, AtMost (2 ^ nameLength j) B →
    AtMost (2 ^ nameLength (j + 1)) fun f => f ∈ labels (j + 1) ∧ ¬AtMost e fun c => c < E.W * E.W ∧ B (E.symbol j f c)
  /-- Two codewords have few symbols in common. -/
  distance : ∀ j < E.h, ∀ f ∈ labels (j + 1), ∀ f' ∈ labels (j + 1), f ≠ f' →
    AtMost e fun c => c < E.W * E.W ∧ E.symbol j f c = E.symbol j f' c
  advice_injective : ∀ k < 2 * (m * E.W ^ (2 * E.h + 1)), ∀ k' < 2 * (m * E.W ^ (2 * E.h + 1)),
    ∀ z ∈ labels 0, ∀ z' ∈ labels 0, E.advice k z = E.advice k' z' → k = k' ∧ z = z'
  /-- A gate is 1 as rarely as a voter, and a root is about fair. -/
  balanced : NorCircuit.Balanced (Fintype.card β : ℝ)⁻¹ t E.W E.W₀
  h_pos : 0 < E.h
  u_pos : 0 < u
  m_pos : 0 < m
  κ_pos : 0 < κ
  ε_nonneg : 0 ≤ ε
  g_ge : E.W ^ 16 ≤ 2 ^ g
  t_ge : u * m * g ^ (2 * E.h + 1) ≤ t
  e_le : t * ((2 * u + 3) * e) ≤ E.W
  ε_le : t * ε ≤ 2⁻¹ ^ (g * t)
  nameLength_le : ∀ j ≤ E.h, nameLength j ≤ κ
  /-- A source, a seed, an advice string, a level and a position also have names of `κ` bits. -/
  short_names : u ≤ 2 ^ κ ∧ Fintype.card Seed ≤ 2 ^ κ ∧ Fintype.card Advice ≤ 2 ^ κ ∧ E.h ≤ 2 ^ κ ∧
    m * E.W ^ (2 * E.h + 1) ≤ 2 ^ κ
  L_ge : 8 * κ * (E.W * t) ≤ L

namespace Guarantees

variable {E : Elections α Label Seed Advice β} {m u L : ℕ} (G : E.Guarantees m u L)

/-- The parameters with which Theorem 8.2 is applied. -/
@[reducible] def parameters : NorCircuit.Parameters where
  H := 2 * E.h + 1
  W := E.W
  W₀ := E.W₀
  g := G.g
  M := u * m
  t := G.t
  p := (Fintype.card β : ℝ)⁻¹
  H_pos := Nat.succ_pos _
  M_pos := Nat.mul_pos G.u_pos G.m_pos
  t_ge := G.t_ge
  g_ge := G.g_ge
  balanced := G.balanced

include G

theorem W_pos : 0 < E.W := lt_of_lt_of_le (by norm_num) G.balanced.three_le

theorem arity_le (i : ℕ) : E.arity i ≤ E.W := by
  unfold arity
  split_ifs
  exacts [G.balanced.fanIn_le, le_rfl]

theorem outputs_le : u * m ≤ G.t := by
  have g_pos : 0 < G.g := Nat.pos_of_ne_zero fun zero => by
    simpa [zero] using (Nat.pow_le_pow_left G.balanced.three_le 16).trans G.g_ge
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos g_pos)).trans G.t_ge

theorem label_mem {y : Label} {j : ℕ} (hy : y ∈ G.labels E.h) (hj : j < E.h) (pos : ℕ) :
    E.label y (2 * j + 2) pos ∈ G.labels (j + 1) := by
  rcases Nat.eq_or_lt_of_le (show j + 1 ≤ E.h from hj) with top | lower
  · rwa [label_top (by omega), top]
  · rw [label_eq, ← Nat.mul_add_one, childLabel_even j.succ_pos lower]
    exact G.symbol_mem _ _ _

end Guarantees

end TwoSource.Elections
