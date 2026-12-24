import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
/-! # Dilworth's theorem, by Galvin's induction -/
namespace Vrf.Math.Chains
open Finset
variable {α : Type} [PartialOrder α] [DecidableEq α]

/-- No antichain inside s has more than W members. -/
def Narrow (s : Finset α) (W : ℕ) : Prop := ∀ A ⊆ s, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ W
/-- c gives the members of s colours below W, and members of one colour are comparable. -/
def Colours (s : Finset α) (W : ℕ) (c : α → ℕ) : Prop :=
  (∀ a ∈ s, c a < W) ∧ ∀ a ∈ s, ∀ b ∈ s, c a = c b → a ≤ b ∨ b ≤ a

theorem Colours.meets {s A : Finset α} {W : ℕ} {c : α → ℕ} (h : Colours s W c) (hA : A ⊆ s)
    (ha : IsAntichain (· ≤ ·) (A : Set α)) (hW : W ≤ A.card) {i : ℕ} (hi : i < W) : ∃ z ∈ A, c z = i := by
  have inj : Set.InjOn c A := fun x hx y hy e => by_contra fun n =>
    (h.2 x (hA hx) y (hA hy) e).elim (ha hx hy n) (ha hy hx (Ne.symm n))
  have : A.image c = range W := eq_of_subset_of_card_le
    (fun i hi => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hi; exact mem_range.2 (h.1 z (hA hz)))
    (by rwa [card_image_of_injOn inj, card_range])
  exact mem_image.1 (this ▸ mem_range.2 hi)

/-- A chain through a maximal element whose removal lowers the width. -/
theorem exists_chain {s : Finset α} {a : α} {k : ℕ} {c : α → ℕ} (ha : a ∈ s) (max : ∀ x ∈ s, a ≤ x → x ≤ a)
    (hs : Narrow s (k + 1)) (hc : Colours (s.erase a) (k + 1) c) :
    ∃ K : Finset α, a ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x) ∧ Narrow (s \ K) k := by
  classical
  by_cases h0 : Narrow (s \ {a}) k
  · exact ⟨{a}, by simp, by simp, h0⟩
  let Big : α → Prop := fun z => ∃ A ⊆ s.erase a, IsAntichain (· ≤ ·) (A : Set α) ∧ k + 1 ≤ A.card ∧ z ∈ A
  let M := (s.erase a).filter fun x => Big x ∧ ∀ z, Big z → c z = c x → z ≤ x
  have top : ∀ i < k + 1, ∃ x ∈ M, c x = i := fun i hi => by
    simp only [Narrow, not_forall, not_le, sdiff_singleton_eq_erase] at h0
    obtain ⟨A, hA, an, hk⟩ := h0
    obtain ⟨z, hz, hi⟩ := hc.meets hA an hk hi
    obtain ⟨x, hx⟩ := ((s.erase a).filter fun z => Big z ∧ c z = i).exists_maximal
      ⟨z, mem_filter.2 ⟨hA hz, ⟨A, hA, an, hk, hz⟩, hi⟩⟩
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx.1
    refine ⟨x, mem_filter.2 ⟨h1, h2, fun y hy e => ?_⟩, h3⟩
    have hy' : y ∈ s.erase a := by obtain ⟨B, hB, -, -, h⟩ := hy; exact hB h
    exact (hc.2 y hy' x h1 e).elim id (hx.2 (mem_filter.2 ⟨hy', hy, e.trans h3⟩))
  have anti : IsAntichain (· ≤ ·) (M : Set α) := fun x hx y hy n le => by
    obtain ⟨x1, x2, x3⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨-, ⟨A, hA, an, hk, hyA⟩, -⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨z, hz, e⟩ := hc.meets hA an hk (hc.1 x x1)
    have zx := x3 z ⟨A, hA, an, hk, hz⟩ e
    obtain rfl : z = y := by_contra fun m => an hz hyA m (zx.trans le)
    exact n (le_antisymm le zx)
  have big : k + 1 ≤ M.card := by
    refine le_trans ?_ (card_image_le (f := c))
    refine le_trans (card_range _).ge (card_le_card fun i hi => mem_image.2 (top i (mem_range.1 hi)))
  have aM : a ∉ M := fun h => by simpa using (mem_filter.1 h).1
  have Ms : ∀ x ∈ M, x ∈ s := fun x h => mem_of_mem_erase (mem_filter.1 h).1
  obtain ⟨x, hx, xa⟩ : ∃ x ∈ M, x ≤ a := by
    by_contra! n
    have := hs (insert a M) (insert_subset ha Ms) (by
      rw [coe_insert]
      exact anti.insert (fun b hb _ => n b hb) fun b hb _ le => n b hb (max b (Ms b hb) le))
    rw [card_insert_of_notMem aM] at this
    omega
  refine ⟨insert a ((s.erase a).filter fun z => c z = c x ∧ z ≤ x), mem_insert_self _ _, fun y hy z hz => ?_,
    fun A hA an => ?_⟩
  · simp only [mem_insert, mem_filter] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact Or.inl le_rfl
    · exact Or.inr (hz.2.2.trans xa)
    · exact Or.inl (hy.2.2.trans xa)
    · exact hc.2 y hy.1 z hz.1 (hy.2.1.trans hz.2.1.symm)
  · by_contra! hk
    have hA' : A ⊆ s.erase a := fun z hz => by
      have := mem_sdiff.1 (hA hz)
      exact mem_erase.2 ⟨fun e => this.2 (e ▸ mem_insert_self _ _), this.1⟩
    obtain ⟨x1, -, x3⟩ := mem_filter.1 hx
    obtain ⟨z, hz, e⟩ := hc.meets hA' an hk (hc.1 x x1)
    exact (mem_sdiff.1 (hA hz)).2
      (mem_insert_of_mem (mem_filter.2 ⟨hA' hz, e, x3 z ⟨A, hA', an, hk, hz⟩ e⟩))

theorem colours (s : Finset α) : ∀ W, Narrow s W → ∃ c, Colours s W c := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro W hs
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp [Colours]⟩
    obtain ⟨a, ha, max⟩ := s.exists_maximal ne
    obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := by
      have := hs {a} (singleton_subset_iff.2 ha) (by simp [IsAntichain])
      exact ⟨W - 1, by rw [card_singleton] at this; omega⟩
    obtain ⟨c, hc⟩ := ih (s.erase a) (erase_ssubset ha) _ fun A hA => hs A (hA.trans (erase_subset _ _))
    obtain ⟨K, aK, chain, hK⟩ := exists_chain ha (fun x hx => max hx) hs hc
    obtain ⟨d, hd⟩ := ih (s \ K) ⟨sdiff_subset, fun h => (mem_sdiff.1 (h ha)).2 aK⟩ _ hK
    have lt : ∀ x ∈ s, x ∉ K → d x < k := fun x hx n => hd.1 x (mem_sdiff.2 ⟨hx, n⟩)
    refine ⟨fun x => if x ∈ K then k else d x, fun x hx => ?_, fun x hx y hy e => ?_⟩
    · by_cases n : x ∈ K
      · simp [n]
      · have := lt x hx n
        simp only [n, if_false]; omega
    · by_cases n : x ∈ K <;> by_cases m : y ∈ K <;> simp only [n, m, if_true, if_false] at e
      · exact chain x n y m
      · exact absurd (lt y hy m) (by omega)
      · exact absurd (lt x hx n) (by omega)
      · exact hd.2 x (mem_sdiff.2 ⟨hx, n⟩) y (mem_sdiff.2 ⟨hy, m⟩) e
end Vrf.Math.Chains
