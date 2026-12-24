import RandomShortening.Basic.Naming
import RandomShortening.Basic.Parameters

/-! # Counting in bits -/

namespace RandomShortening

open Finset

variable {α β : Type} {σ σ' : ℝ} {S S' : Set α}

/-- The set has at most `2 ^ σ` members. -/
def Few (σ : ℝ) (S : Set α) : Prop := CanName σ S Eq

namespace Few

theorem of_card {s : Finset α} (h : #s ≤ (2 : ℝ) ^ σ) : Few σ (s : Set α) := ⟨s, h, fun x hx => ⟨x, hx, rfl⟩⟩

theorem of_card_nat {s : Finset α} {n : ℕ} (h : #s ≤ 2 ^ n) : Few n (s : Set α) :=
  of_card (by rw [Real.rpow_natCast]; exact_mod_cast h)

theorem exists_finset (h : Few σ S) : ∃ s : Finset α, ↑s = S ∧ #s ≤ (2 : ℝ) ^ σ := by
  classical
  obtain ⟨s, card, all⟩ := h
  refine ⟨{x ∈ s | x ∈ S}, Set.ext fun x => ?_, (Nat.cast_le.2 (card_filter_le _ _)).trans card⟩
  simpa using fun hx => by simpa using all x hx

theorem mono (h : Few σ S) (hσ : σ ≤ σ') : Few σ' S := CanName.mono h hσ

theorem subset (h : Few σ S) (hS : S' ⊆ S) : Few σ S' := CanName.subset h hS

theorem singleton (x : α) : Few 0 ({x} : Set α) := CanName.const x fun _ => id

theorem union (h : Few σ S) (h' : Few σ S') : Few (σ + 1) (S ∪ S') := CanName.union h h'

theorem pair (x y : α) : Few 1 ({x, y} : Set α) := ((singleton x).union (singleton y)).mono (zero_add 1).le

/-- A member of a small set can be named. -/
theorem canName {T : Set β} {R : α → β → Prop} (h : Few σ T) (serve : ∀ x ∈ S, ∃ y ∈ T, R x y) : CanName σ S R := by
  obtain ⟨s, rfl, card⟩ := h.exists_finset
  exact ⟨s, card, serve⟩

/-- Say which of a few cases holds, and then give the name for that case. -/
theorem canName_of_cases {γ : Type} {case : α → Set β} {T : Set β} {R : β → γ → Prop} (h : Few σ S)
    (each : ∀ x ∈ S, CanName σ' (case x) R) (cover : ∀ y ∈ T, ∃ x ∈ S, y ∈ case x) : CanName (σ + σ') T R :=
  (h.canName (R := fun y x => x ∈ S ∧ y ∈ case x) fun y hy => by simpa using cover y hy).bind fun x =>
    .of_nonempty fun _ hy => (each x hy.2.1).subset fun _ hz => hz.2.2

theorem biUnion {T : α → Set β} (h : Few σ S) (each : ∀ x ∈ S, Few σ' (T x)) : Few (σ + σ') (⋃ x ∈ S, T x) :=
  h.canName_of_cases each fun y hy => by simpa using hy

theorem image (h : Few σ S) (f : α → β) : Few σ (f '' S) :=
  (h.canName (R := fun y x => f x = y) fun _ => id).map f fun _ _ _ => Eq.symm

/-- A set is small if each member is determined by a short name. -/
theorem of_unique {R : α → β → Prop} (h : CanName σ S R) (unique : ∀ x x' y, R x y → R x' y → x = x') : Few σ S :=
  (h.bind fun y => .of_nonempty fun x hx => .const x fun x' hx' => unique x' x y hx'.2 hx.2).mono (add_zero σ).le

theorem tuples (h : Few σ S) (n : ℕ) : Few (σ * n) {u : Fin n → α | ∀ i, u i ∈ S} := by
  classical
  obtain ⟨s, rfl, card⟩ := h.exists_finset
  refine (of_card (s := Fintype.piFinset fun _ : Fin n => s) ?_).subset fun u hu => by simpa using hu
  rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
  simpa using pow_le_pow_left₀ (Nat.cast_nonneg _) card n

theorem numbers (K : ℕ) : Few K {k | k ≤ K} :=
  (of_card_nat (s := range (K + 1)) (by rw [card_range]; exact K.lt_two_pow_self)).subset fun k hk =>
    mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le hk))

end Few

/-- The names that are actually used form a small set. -/
theorem CanName.exists_few {R : α → β → Prop} (h : CanName σ S R) :
    ∃ T : Set β, Few σ T ∧ (∀ x ∈ S, ∃ y ∈ T, R x y) ∧ ∀ y ∈ T, ∃ x ∈ S, R x y := by
  obtain ⟨s, card, serve⟩ := h
  refine ⟨{y | y ∈ s ∧ ∃ x ∈ S, R x y}, (Few.of_card card).subset fun _ => And.left, fun x hx => ?_, fun _ => And.right⟩
  obtain ⟨y, hy, hR⟩ := serve x hx
  exact ⟨y, ⟨hy, x, hx, hR⟩, hR⟩

/-! ## Powers of `D` absorb constants -/

namespace Params

variable {F : Type} (p : Params F)

theorem absorb (c c' K : ℕ) (h : c < c' := by decide) : 100 * ((p.D : ℝ) ^ c * K) ≤ (p.D : ℝ) ^ c' * K := by
  have : 100 * p.D ^ c ≤ p.D ^ c' :=
    (Nat.mul_le_mul_right _ (le_trans (by decide) p.D_large)).trans
      (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right p.D_pos h)
  rw [← mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right K this

theorem inv_pow_pos (c : ℕ) : 0 < (p.D : ℝ)⁻¹ ^ c := pow_pos (inv_pos.2 p.D_pos_real) c

theorem absorb_inv (c c' : ℕ) (h : c < c' := by decide) : 100 * (p.D : ℝ)⁻¹ ^ c' ≤ (p.D : ℝ)⁻¹ ^ c := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos p.D_pos_real _) (pow_pos p.D_pos_real _)]
  simpa using p.absorb c c' 1 h

/-- A gap of `D ^ c'` is also a gap of `D ^ c`. -/
theorem gap {x y c' : ℕ} (c : ℕ) (h : x * p.D ^ c' ≤ y) (le : c ≤ c' := by decide) : x * p.D ^ c ≤ y :=
  (Nat.mul_le_mul_left x (Nat.pow_le_pow_right p.D_pos le)).trans h

theorem le_of_gap {x y c : ℕ} (h : x * p.D ^ c ≤ y) : x ≤ y := (Nat.le_mul_of_pos_right x (Nat.pow_pos p.D_pos)).trans h

theorem pow_le_of_gap {x y c' : ℕ} (c : ℕ) (hx : 1 ≤ x) (h : x * p.D ^ c' ≤ y) (le : c ≤ c' := by decide) : p.D ^ c ≤ y :=
  (Nat.le_mul_of_pos_left _ hx).trans (p.gap c h le)

end Params

end RandomShortening
