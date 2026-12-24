import ManyRounds.Hint.Plaintexts

/-! # Partners, spare cells and allowed states -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u}

theorem card_special_le : #(univ.filter fun c : Fin D => Special c) ≤ 3 :=
  (card_le_card_of_injOn (t := range 3) Fin.val (fun c hc => mem_range.2 (show Special c by simpa using hc))
    Fin.val_injective.injOn).trans (card_range 3).le

/-- At most six cells of a column are fed by special columns. -/
theorem Design.card_restricted_le (C : Design D u) (j : ℕ) (c : Fin D) :
    #(univ.filter fun β => C.column j β = c ∧ ¬Unrestricted β) ≤ 6 := by
  refine (card_le_card (t := univ.biUnion fun s : Fin 2 => (univ.filter fun k => Special k).image (C.cell j c s))
    fun β hβ => ?_).trans ((card_biUnion_le_card_mul _ _ 3 fun s _ => card_image_le.trans card_special_le).trans (by simp))
  obtain ⟨rfl, h⟩ := (mem_filter.1 hβ).2
  obtain ⟨s, hs⟩ := not_forall.1 h
  exact mem_biUnion.2 ⟨s, mem_univ _, mem_image.2 ⟨β s, mem_filter.2 ⟨mem_univ _, not_not.1 hs⟩, C.cell_column j s β⟩⟩

namespace Large
variable (large : Large R D u)
include large

private theorem partner_spec (c : Fin D) : Injective (partner c) ∧ ∀ k, Special (partner c k) ∧ partner c k ≠ c := by
  have wide := large.wide
  have h : ∃ ν : Fin 2 → Fin D, Injective ν ∧ ∀ k, Special (ν k) ∧ ν k ≠ c := by
    refine ⟨fun k => ⟨(c.val + k.val + 1) % 3, by omega⟩, fun k k' h => ?_,
      fun k => ⟨Nat.mod_lt _ (by decide), fun h => ?_⟩⟩ <;>
    · have := congrArg Fin.val h
      simp only at this
      omega
  rw [partner, dite_eq_left h]
  exact h.choose_spec

theorem partner_injective (c : Fin D) : Injective (partner c) := (partner_spec large c).1

theorem special_partner (c : Fin D) (k : Fin 2) : Special (partner c k) := ((partner_spec large c).2 k).1

theorem partner_ne (c : Fin D) (k : Fin 2) : partner c k ≠ c := ((partner_spec large c).2 k).2

private theorem spare_spec (j : ℕ) (c : Fin D) :
    Injective (C.spare j c) ∧ ∀ k, C.column j (C.spare j c k) = c ∧ Unrestricted (C.spare j c k) := by
  have many : 4 ≤ #(univ.filter fun β => C.column j β = c ∧ Unrestricted β) := by
    have split := card_filter_add_card_filter_not (s := univ.filter fun β => C.column j β = c) Unrestricted
    rw [filter_filter, filter_filter, C.card_column] at split
    have := C.card_restricted_le j c
    have := large.wide
    omega
  obtain ⟨β, mem⟩ := Embedding.exists_of_card_le_finset ((Fintype.card_fin 4).trans_le many)
  have h : ∃ β : Fin 4 → Cell D, Injective β ∧ ∀ k, C.column j (β k) = c ∧ Unrestricted (β k) :=
    ⟨β, β.injective, fun k => (mem_filter.1 (mem ⟨k, rfl⟩)).2⟩
  rw [Design.spare, dite_eq_left h]
  exact h.choose_spec

theorem spare_injective (j : ℕ) (c : Fin D) : Injective (C.spare j c) := (spare_spec large j c).1

theorem column_spare (j : ℕ) (c : Fin D) (k : Fin 4) : C.column j (C.spare j c k) = c := ((spare_spec large j c).2 k).1

theorem unrestricted_spare (j : ℕ) (c : Fin D) (k : Fin 4) : Unrestricted (C.spare j c k) :=
  ((spare_spec large j c).2 k).2

end Large

theorem Allowed.zero : Allowed (0 : State D C.K) := fun _ _ _ => rfl

theorem Allowed.add {x y : State D C.K} (hx : Allowed x) (hy : Allowed y) : Allowed (x + y) := fun β s h => by
  simp [hx β s h, hy β s h]

theorem Allowed.update {x : State D C.K} (hx : Allowed x) {β : Cell D} (free : Unrestricted β) (w : Word C.K) :
    Allowed (Function.update x β w) := fun γ s h => by
  rw [update_of_ne fun same : γ = β => free s (same ▸ h)]
  exact hx γ s h

theorem Allowed.single {β : Cell D} (free : Unrestricted β) (w : Word C.K) : Allowed (Pi.single β w : State D C.K) :=
  Allowed.update Allowed.zero free w

variable {kept : ℕ → Finset (Word C.K)} {key : C.Key R} {i j : ℕ} {p x : State D C.K}

theorem Retained.allowed_round (h : Retained kept j x) (S : Layer D C.K) : Allowed (C.round j S x) := fun β s special => by
  rw [C.round_congr (x' := 0) fun γ hγ => (h γ).2 (hγ ▸ special), C.round_zero]
  rfl

theorem Alive.mono (h : Alive kept key j p) (le : i ≤ j) : Alive kept key i p := ⟨h.1, fun k hk => h.2 k (by omega)⟩

theorem alive_succ : Alive kept key (j + 1) p ↔ Alive kept key j p ∧ Retained kept j (key.state j p) := by
  simp only [Alive, Nat.forall_lt_succ_right, and_assoc]

theorem Alive.allowed (h : Alive kept key j p) : Allowed (key.state j p) := by
  cases j with
  | zero => exact h.1
  | succ j => exact (alive_succ.1 h).2.allowed_round _

theorem mem_candidates {ρ : Request C} :
    p ∈ candidates kept key j ρ ↔ Alive kept key j p ∧ ρ.MetBy j (key.state j p) := by
  simp only [candidates, mem_filter, mem_univ, true_and]

end ManyRounds
