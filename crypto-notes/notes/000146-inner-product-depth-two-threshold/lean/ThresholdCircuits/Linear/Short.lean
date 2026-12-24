import ThresholdCircuits.Networks.Heights

/-!
# Short networks in the plane

For the networks of the first grid we record only two numbers: a length, and a size that bounds both the number of
wires and the heights of the nodes.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {ι ι' κ α : Type} {P P' : Finset Plane} {loc : ι → Plane} {n n' : ℕ} {L L' : ℝ} {G : (ι → Bool) → ℤ}

/-- `G` has a network of size at most `n` and length at most `L`, with nodes only at the points of `P`. -/
def IsShort (P : Finset Plane) (loc : ι → Plane) (n : ℕ) (L : ℝ) (G : (ι → Bool) → ℤ) : Prop :=
  ∃ y, Drawing P loc y n G ∧ Within y P ∧ y.card ≤ n ∧ len dist y ≤ L

theorem len_dist_nonneg (y : Load Plane) : 0 ≤ len dist y := len_nonneg (fun _ _ => dist_nonneg) y

namespace IsShort

theorem mono (h : IsShort P loc n L G) (hn : n ≤ n') (hL : L ≤ L') : IsShort P loc n' L' G :=
  let ⟨y, drawn, within, few, short⟩ := h; ⟨y, drawn.mono subset_rfl le_rfl hn, within, few.trans hn, short.trans hL⟩

theorem rename {loc' : ι' → Plane} (h : IsShort P loc n L G) (ρ : ι → ι') (hρ : ∀ i, loc' (ρ i) = loc i) :
    IsShort P loc' n L fun x => G fun i => x (ρ i) :=
  let ⟨y, drawn, rest⟩ := h; ⟨y, drawn.rename ρ hρ, rest⟩

theorem prod [Fintype α] {L : α → ℝ} {G : α → (ι → Bool) → ℤ} (h : ∀ a, IsShort P loc n (L a) (G a)) :
    IsShort P loc (Fintype.card α * n) (∑ a, L a) fun x => ∏ a, G a x := by
  choose y drawn within few short using h
  refine ⟨_, .prod drawn, .sum _ within, ?_, (len_sum ..).trans_le (sum_le_sum fun a _ => short a)⟩
  rw [Multiset.card_sum]
  exact (sum_le_sum fun a _ => few a).trans (by simp)

theorem contract [Fintype κ] [DecidableEq κ] {loc' : κ → Plane} {F : (ι ⊕ κ → Bool) → ℤ} {G : (κ → Bool) → ℤ}
    (hF : IsShort P (Sum.elim loc loc') n L F) (hG : IsShort P loc' n' L' G) (hP : ∀ k, loc' k ∈ P) :
    IsShort P loc (n + n' + Fintype.card κ) (L + L') fun x => ∑ z, F (Sum.elim x z) * G z := by
  obtain ⟨y, drawn, within, few, short⟩ := hF
  obtain ⟨y', drawn', within', few', short'⟩ := hG
  exact ⟨_, drawn.contract drawn' hP, within.add within', by rw [Multiset.card_add]; omega,
    (len_add ..).trans_le (add_le_add short short')⟩

/-- Bare wires of length at most `Δ`, from the legs `i a` to the legs `j a`. -/
theorem wires [Fintype α] {Δ : ℝ} (i j : α → ι) (hi : ∀ a, loc (i a) ∈ P) (hj : ∀ a, loc (j a) ∈ P)
    (near : ∀ a, dist (loc (i a)) (loc (j a)) ≤ Δ) :
    IsShort P loc (Fintype.card α) (Fintype.card α * Δ) fun x => if ∀ a, x (i a) = x (j a) then 1 else 0 := by
  refine ⟨_, ⟨_, Net.wires i j hi hj, by simp⟩, fun _ he => ?_, (card_loadOf _).le, ?_⟩
  · obtain ⟨a, rfl⟩ := mem_loadOf.1 he
    exact ⟨hi a, hj a⟩
  · simp only [loadOf, len_sum, len_singleton]
    exact (sum_le_sum fun a _ => near a).trans (by simp)

/-- A map that multiplies distances by `c` multiplies the length by `c`. -/
theorem scale (h : IsShort P loc n L G) (π : Plane → Plane) (hP : ∀ v ∈ P, π v ∈ P') {c : ℝ} (c0 : 0 ≤ c)
    (similar : ∀ u v, dist (π u) (π v) = c * dist u v) : IsShort P' (fun i => π (loc i)) ((#P + 1) * n) (c * L) G := by
  obtain ⟨y, drawn, within, few, short⟩ := h
  rw [add_one_mul]
  refine ⟨_, (drawn.push π hP).mono subset_rfl le_rfl le_self_add, fun _ he => ?_, by rw [card_push]; omega, ?_⟩
  · obtain ⟨e, mem, rfl⟩ := mem_push.1 he
    exact (within e mem).imp (hP _) (hP _)
  · simp only [len_push, similar, len_const_mul]
    exact mul_le_mul_of_nonneg_left short c0

end IsShort

end ThresholdCircuits
