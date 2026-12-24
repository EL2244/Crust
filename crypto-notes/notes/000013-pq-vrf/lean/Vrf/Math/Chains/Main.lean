import Vrf.Math.Chains.Statement
import Vrf.Math.Chains.Proof.Dilworth
import Vrf.Math.Chains.Proof.Pieces
/-! # Chains that cover an order, and greedy colouring -/
namespace Vrf.Math.Chains
open Finset
variable {α : Type} [Fintype α] [PartialOrder α] {W L : ℕ}

/-- Dilworth's theorem: W chains cover a finite order of width at most W. -/
theorem dilworth (h : WidthLe α W) : ∃ c : α → Fin W, ∀ a b, c a = c b → a ≤ b ∨ b ≤ a := by
  classical
  obtain ⟨c, h1, h2⟩ := colours (univ : Finset α) W fun A _ => h A
  exact ⟨fun a => ⟨c a, h1 a (mem_univ a)⟩, fun a b e => h2 a (mem_univ a) b (mem_univ b) (congrArg Fin.val e)⟩

/-- W + N / L chains of length at most L cover it. -/
theorem short_chains (h : WidthLe α W) (hL : 0 < L) : ∃ c : α → Fin (W + Fintype.card α / L),
    (∀ a b, c a = c b → a ≤ b ∨ b ≤ a) ∧ ∀ x, (univ.filter (c · = x)).card ≤ L := by
  obtain ⟨c, hc⟩ := dilworth h
  obtain ⟨d, h1, h2⟩ := pieces hL c
  exact ⟨d, fun a b e => hc a b (h1 a b e), h2⟩

/-- Each element gets its own place on one of W + N / L chains of length L, and places on a chain follow the order. -/
theorem layout (h : WidthLe α W) (hL : 0 < L) : ∃ f : α → Fin (W + Fintype.card α / L) × Fin L,
    Function.Injective f ∧ ∀ a b, (f a).1 = (f b).1 → ((f a).2 ≤ (f b).2 ↔ a ≤ b) := by
  obtain ⟨d, h1, h2⟩ := short_chains h hL
  obtain ⟨p, hp⟩ := places d h1 h2
  refine ⟨fun a => (d a, p a), fun a b e => ?_, hp⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact le_antisymm ((hp a b e1).1 e2.le) ((hp b a e1.symm).1 e2.ge)

/-- If each element names fewer than T earlier ones, T colours tell every element from those it names. -/
theorem greedy {ι : Type} [Preorder ι] [WellFoundedLT ι] {T : ℕ} (f : ι → Finset ι) (hf : ∀ i, ∀ j ∈ f i, j < i)
    (hT : ∀ i, (f i).card < T) : ∃ c : ι → Fin T, ∀ i, ∀ j ∈ f i, c j ≠ c i := greedy_proof f hf hT
end Vrf.Math.Chains
