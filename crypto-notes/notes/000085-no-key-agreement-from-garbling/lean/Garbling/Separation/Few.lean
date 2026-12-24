import Garbling.Separation.Rare
import Garbling.Separation.Strings

/-! # There are few games and few advice strings -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

variable {α β : Type} {P P' : α → Prop} {a b : ℕ}

/-- At most `2 ^ b` things have the property `P`, so that `b` bits describe any of them. -/
def Few (P : α → Prop) (b : ℕ) : Prop := ∃ s : Finset α, s.card ≤ 2 ^ b ∧ ∀ x, P x → x ∈ s

namespace Few

theorem mono (h : Few P a) (sub : ∀ x, P' x → P x) (le : a ≤ b) : Few P' b :=
  h.imp fun _ h => ⟨h.1.trans (Nat.pow_le_pow_right (by omega) le), fun x hx => h.2 x (sub x hx)⟩

theorem bind {Q : α → β → Prop} (h : Few P a) (each : ∀ x, P x → Few (Q x) b) :
    Few (fun y => ∃ x, P x ∧ Q x y) (a + b) := by
  obtain ⟨s, card, mem⟩ := h
  have (x : α) : ∃ t : Finset β, t.card ≤ 2 ^ b ∧ ∀ y, P x → Q x y → y ∈ t :=
    if hx : P x then (each x hx).imp fun _ h => ⟨h.1, fun y _ => h.2 y⟩ else ⟨∅, by simp, fun _ h => (hx h).elim⟩
  choose t card' mem' using this
  refine ⟨s.biUnion t, (s.card_biUnion_le_card_mul t _ fun x _ => card' x).trans ?_,
    fun y ⟨x, hx, hy⟩ => Finset.mem_biUnion.2 ⟨x, mem x hx, mem' x y hx hy⟩⟩
  simpa [pow_add] using card

theorem or (h : Few P b) (h' : Few P' b) : Few (fun x => P x ∨ P' x) (b + 1) := by
  obtain ⟨s, card, mem⟩ := h
  obtain ⟨s', card', mem'⟩ := h'
  exact ⟨s ∪ s', (Finset.card_union_le _ _).trans (by omega), fun x hx => Finset.mem_union.2 (hx.imp (mem x) (mem' x))⟩

theorem single (x : α) : Few (· = x) 0 := ⟨{x}, by simp, by simp⟩

theorem prod {Q : β → Prop} (h : Few P a) (h' : Few Q b) : Few (fun p : α × β => P p.1 ∧ Q p.2) (a + b) :=
  (h.bind fun x _ => h'.bind fun y _ => single (x, y)).mono (fun p hp => ⟨p.1, hp.1, p.2, hp.2, rfl⟩) le_rfl

theorem comap {f : β → α} (h : Few P b) (inj : Function.Injective f) : Few (fun y => P (f y)) b :=
  let ⟨s, card, mem⟩ := h
  ⟨s.preimage f inj.injOn, (s.card_preimage f _).trans_le ((s.card_filter_le _).trans card),
    fun _ hy => Finset.mem_preimage.2 (mem _ hy)⟩

theorem nat (n : ℕ) : Few (· ≤ n) n := ⟨Finset.Iic n, by simpa using Nat.lt_two_pow_self, by simp⟩

theorem word {k : ℕ} (le : k ≤ b) : Few (fun _ : Word k => True) b :=
  ⟨Finset.univ, by simpa using Nat.pow_le_pow_right two_pos le, by simp⟩

theorem string (n : ℕ) : Few (fun l : List Bool => l.length ≤ n) (n + 1) :=
  (exists_short_strings n).imp fun _ => And.imp_left le_of_lt

theorem shape (n : ℕ) : Few (fun ι : Shape => ι.unary ≤ n) (4 * n) := by
  have inj : Function.Injective fun ι : Shape => (ι.κ, ι.size, ι.inputs, ι.outputs) := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  exact (((nat n).prod ((nat n).prod ((nat n).prod (nat n)))).comap inj).mono
    (fun ι le => by unfold Shape.unary at le; dsimp only; omega) (by omega)

/-- A game of size `n` is described by `O(n)` bits. -/
theorem game {ℓ : Lengths} (L : Language ℓ) (blind : Bool) (n : ℕ) :
    Few (fun g : Game blind => (withGarbling L blind).size g ≤ n) (6 * n + 2) := by
  have oneWayness := (nat n).bind fun κ _ => single (.oneWayness κ : Game blind)
  have privacy := (shape n).bind fun ι le =>
    (word (k := ι.size) (b := n) (by unfold Shape.unary at le; omega)).bind fun C _ =>
    (word (k := ι.inputs) (b := n) (by unfold Shape.unary at le; omega)).bind fun x _ =>
    single (.privacy ι C x : Game blind)
  have blindness :=
    (shape n).bind fun ι _ => single (if h : blind = true then .blindness ι h else .oneWayness 0 : Game blind)
  refine ((oneWayness.mono (fun _ => id) (by omega)).or (privacy.or (blindness.mono (fun _ => id) (by omega)))).mono ?_
    (by omega)
  rintro (κ | ⟨ι, C, x⟩ | ⟨ι, h⟩) le
  exacts [.inl ⟨κ, le, rfl⟩, .inr (.inl ⟨ι, le, C, trivial, x, trivial, rfl⟩), .inr (.inr ⟨ι, le, (dite_eq_left h).symm⟩)]

/-- The union bound. -/
theorem rare {mode : Mode} {E : α → Table → Prop} (h : Few P a) (each : ∀ x, P x → Rare mode (E x) (1 / 2 ^ (a + b))) :
    Rare mode (fun H => ∃ x, P x ∧ E x H) (1 / 2 ^ b) := by
  obtain ⟨s, card, mem⟩ := h
  refine (Rare.exists_mem (s := s.filter P) fun x hx => each x (Finset.mem_filter.1 hx).2).mono
    (fun H ⟨x, hx, h⟩ => ⟨x, Finset.mem_filter.2 ⟨mem x hx, hx⟩, h⟩) ?_
  have : ((s.filter P).card : ℝ) ≤ 2 ^ a := by exact_mod_cast (Finset.card_filter_le _ _).trans card
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by rw [pow_add]; field_simp))

end Few

end Garbling.Separation
