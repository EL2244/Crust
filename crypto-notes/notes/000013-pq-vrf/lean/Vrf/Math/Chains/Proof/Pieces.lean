import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Range
import Mathlib.Order.WellFounded
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith
/-! # Pieces of bounded length, and greedy colouring -/
namespace Vrf.Math.Chains
open Finset

/-- List the elements class by class, and start a new piece at each new class and after every L positions. -/
theorem pieces {α : Type} [Fintype α] {W L : ℕ} (hL : 0 < L) (c : α → Fin W) :
    ∃ d : α → Fin (W + Fintype.card α / L), (∀ a b, d a = d b → c a = c b) ∧
      ∀ x, (univ.filter (d · = x)).card ≤ L := by
  let e := Fintype.equivFin α
  let key : α → Fin W ×ₗ Fin (Fintype.card α) := fun a => toLex (c a, e a)
  let p : α → ℕ := fun a => (univ.filter (key · < key a)).card
  have mono : ∀ a b, key a < key b → p a < p b := fun a b h =>
    card_lt_card ⟨fun z hz => by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans h,
      fun s => by simpa using s (mem_filter.2 ⟨mem_univ a, h⟩)⟩
  have inj : ∀ a b, p a = p b → a = b := fun a b h => by
    rcases lt_trichotomy (key a) (key b) with l | l | l
    · exact absurd h (mono a b l).ne
    · exact e.injective (congrArg (fun x => (ofLex x).2) l)
    · exact absurd h (mono b a l).ne'
  have up : ∀ a b, c a < c b → p a / L ≤ p b / L := fun a b h =>
    Nat.div_le_div_right (mono a b (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))).le
  have same : ∀ a b, (c a).val + p a / L = (c b).val + p b / L → c a = c b := fun a b h => by
    rcases lt_trichotomy (c a) (c b) with l | l | l
    · have := up a b l; rw [Fin.lt_def] at l; omega
    · exact l
    · have := up b a l; rw [Fin.lt_def] at l; omega
  refine ⟨fun a => ⟨c a + p a / L, ?_⟩, fun a b h => same a b (congrArg Fin.val h), fun x => ?_⟩
  · have : p a / L ≤ Fintype.card α / L := Nat.div_le_div_right (card_le_univ _)
    have := (c a).2
    omega
  · refine le_trans (card_le_card_of_injOn (t := range L) (fun a => p a % L)
      (fun a _ => by simpa using Nat.mod_lt _ hL) fun a ha b hb h => inj a b ?_) (card_range L).le
    have h1 := congrArg Fin.val ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 hb)).2.symm)
    simp only at h1 h
    have h2 := congrArg Fin.val (same a b h1)
    rw [← Nat.div_add_mod (p a) L, ← Nat.div_add_mod (p b) L, h, show p a / L = p b / L by omega]

/-- Number each member of a chain by the members below it. -/
theorem places {α K : Type} [Fintype α] [PartialOrder α] [DecidableEq K] {L : ℕ} (d : α → K)
    (chain : ∀ a b, d a = d b → a ≤ b ∨ b ≤ a) (short : ∀ x, (univ.filter (d · = x)).card ≤ L) :
    ∃ p : α → Fin L, ∀ a b, d a = d b → (p a ≤ p b ↔ a ≤ b) := by
  classical
  let below : α → Finset α := fun a => univ.filter fun z => d z = d a ∧ z < a
  have mono : ∀ a b, d a = d b → a < b → (below a).card < (below b).card := fun a b e h =>
    card_lt_card ⟨fun z hz => by
        simp only [below, mem_filter, mem_univ, true_and] at hz ⊢; exact ⟨hz.1.trans e, hz.2.trans h⟩,
      fun s => by simpa [below] using s (mem_filter.2 ⟨mem_univ a, e, h⟩)⟩
  refine ⟨fun a => ⟨(below a).card, lt_of_lt_of_le (card_lt_card ⟨fun z hz => ?_, fun s => ?_⟩) (short (d a))⟩,
    fun a b e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [below, mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1
  · simpa [below] using s (mem_filter.2 ⟨mem_univ a, rfl⟩)
  · refine (chain a b e).elim id fun l => l.lt_or_eq.elim (fun l => ?_) fun q => q.ge
    exact absurd (mono b a e.symm l) (not_lt.2 h)
  · exact h.lt_or_eq.elim (fun l => (mono a b e l).le) fun q => by subst q; exact le_rfl

theorem greedy_proof {ι : Type} [Preorder ι] [WellFoundedLT ι] {T : ℕ} (f : ι → Finset ι) (hf : ∀ i, ∀ j ∈ f i, j < i)
    (hT : ∀ i, (f i).card < T) : ∃ c : ι → Fin T, ∀ i, ∀ j ∈ f i, c j ≠ c i := by
  have free : ∀ s : Finset (Fin T), s.card < T → ∃ x, x ∉ s := fun s h => by
    by_contra! n
    rw [eq_univ_iff_forall.2 n] at h
    simp at h
  choose g hg using free
  let F : ∀ i, (∀ j, j < i → Fin T) → Fin T := fun i rec =>
    g ((f i).attach.image fun j => rec j.1 (hf i j.1 j.2)) (card_image_le.trans_lt (by simpa using hT i))
  refine ⟨wellFounded_lt.fix F, fun i j hj e => ?_⟩
  rw [WellFounded.fix_eq _ F i] at e
  exact hg ((f i).attach.image fun j => wellFounded_lt.fix F j.1) _ (mem_image.2 ⟨⟨j, hj⟩, mem_attach _ _, e⟩)
end Vrf.Math.Chains
