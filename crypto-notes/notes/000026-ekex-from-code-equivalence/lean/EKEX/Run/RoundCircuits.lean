import EKEX.Run.Circuits
import EKEX.Run.Shown

/-! # Gate counts for a round -/

noncomputable section
namespace EKEX.Schedule
open Complexity Matrix Run Chart
set_option synthInstance.maxSize 4000
variable {S : Schedule} {r : ℕ} {p : ℕ} [Modulus p]

instance {I : Type} : Nonempty (Commitment p I) := ⟨⟨⊥, 0⟩⟩

instance : Nonempty (S.Reply r p) := ⟨⟨0, 0, ⊥, 0⟩⟩

instance nonempty_past : Nonempty (S.Past p r) := by
  induction r with
  | zero => exact ⟨()⟩
  | succ r ih => exact (inferInstance : Nonempty (S.Past p r × S.Offer r p × S.Reply r p))

theorem Sized.bounds (sized : S.Sized r) :
    Fintype.card (S.Coord r) ≤ 10000 ∧ S.marked ≤ 10000 ∧ S.n r ≤ 10000 ∧ S.bodyLength r ≤ 2 ^ 24 := by
  have long : S.marked + S.n r ≤ 10000 := sized.2.2
  have card := sized.card
  simp only [Fintype.card_sum, Fintype.card_fin, bodyLength, start] at card ⊢
  generalize S.hullDim r - 24 = g at card ⊢
  have : g * S.headerLength r + g * g ≤ 25000000 := by nlinarith [Nat.zero_le (S.headerLength r ^ 2)]
  have := Nat.mul_le_mul_left g (Nat.sub_le (S.headerLength r) 24)
  have := Nat.mul_le_mul_left g (Nat.sub_le g 1)
  omega

theorem Sized.chart_bounds (sized : S.Sized r) : S.headerLength r ≤ 10000 ∧ S.hullDim r - 24 ≤ 5000 ∧
    Fintype.card ((Fin (S.hullDim r - 24) × Bool) ⊕ Fin (S.headerLength r)) ≤ 10000 := by
  have := sized.card ▸ sized.bounds.1
  simp; omega

theorem Steps.bounds (steps : S.Steps r) : S.added r ≤ 250 ∧ S.joined r ≤ 250 ∧ S.punctured r ≤ 250 ∧ S.pairs r ≤ 125 := by
  obtain ⟨-, _, -, _⟩ := steps
  omega

theorem Valid.len_past (valid : S.Valid) (le : r ≤ S.last) : len (S.Past p r) ≤ 2 ^ 38 := by
  suffices len (S.Past p r) ≤ r * 2 ^ 31 by have := valid.1; omega
  induction r with
  | zero => exact Size.len_unit.trans (Nat.zero_le _)
  | succ r ih =>
    obtain ⟨_, _, _, _⟩ := (valid.2.1 r (by omega)).bounds
    obtain ⟨_, -⟩ := (valid.2.1 _ le).bounds
    obtain ⟨_, _, _, _⟩ := (valid.2.2 r le).bounds
    have round : len (S.Offer r p × S.Reply r p) ≤ 2 ^ 31 := by circuit
    exact (Size.len_prod (ih (by omega)) round).trans (by omega)

theorem circuit_entry (k : ℕ) : HasCirc (fun β : S.Body r p => S.entry r β k) 100 := by circuit [entry]

@[circuit] theorem Sized.circuit_decode (sized : S.Sized r) :
    HasCirc (fun x : Code p (Fin (S.headerLength r)) × S.Body r p => S.decode r x.1 x.2) (5 * 2 ^ 62) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  obtain ⟨hR, hg, _⟩ := sized.chart_bounds
  have := circuit_matrices hR hg (S.entry (p := p) r) circuit_entry
  have : HasCirc (fun C : Code p (S.Coord r) => ofHull (S.excess r) C) (2 ^ 60) := by circuit
  circuit [sized.decode_eq]

@[circuit] theorem Sized.circuit_body (sized : S.Sized r) :
    HasCirc (fun x : Code p (S.Coord r) × S.Body r p => sized.body x.1 x.2) (15 * 2 ^ 62) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  obtain ⟨hR, hg, _⟩ := sized.chart_bounds
  have wire (k : ℕ) : HasCirc (fun c : Slot (S.headerLength r) (S.hullDim r - 24) → ZMod p => Function.extend Slot.place c 0 k) 0 := by
    by_cases h : ∃ s : Slot (S.headerLength r) (S.hullDim r - 24), s.place = k
    · exact Circuit.congr (Circuit.entry Circuit.input h.choose) fun c => by rw [Function.extend_def, dite_eq_left h]
    · exact Circuit.congr (Circuit.const 0) fun c => Function.extend_apply' _ _ _ h
  have := circuit_selection (p := p) hR
  have parts : HasCirc (fun x : Code p (S.Coord r) × S.Body r p => (reduce (sized.hull x.1), matricesOf (sized.hull x.1))) (2 ^ 64) := by
    circuit [reduce_eq, matricesOf, Sized.hull]
  have body : HasCirc (fun w : (Code p (S.Coord r) × S.Body r p) × Code p _ × Shear p _ _ =>
      w.1.2 + S.pad r (entries w.2.1 w.2.2 - S.unpad r w.1.2)) (5 * 2 ^ 62) := by
    have := circuit_entry (S := S) (r := r) (p := p)
    have unpad (β : S.Body r p) : S.unpad r β = fun s => S.entry r β s.place := rfl
    have pad (β : S.Body r p) (c) : β + S.pad r c = fun k =>
      ((β k).1 + Function.extend Slot.place c 0 (2 * k), (β k).2 + Function.extend Slot.place c 0 (2 * k + 1)) := rfl
    have rows (Z) (t : Shear p (Fin (S.headerLength r)) (Fin (S.hullDim r - 24))) :
      entries Z t = fun s => Sum.elim (fun m => selection Z m ⬝ᵥ t.1 s.1.1) (fun j => t.2 s.1.1 j) s.1.2 := rfl
    circuit [pad, unpad, rows]
  have check : HasCirc (fun w :
        ((Code p (S.Coord r) × S.Body r p) × Code p _ × Shear p (Fin (S.headerLength r)) (Fin (S.hullDim r - 24))) × S.Body r p =>
      open Classical in if SelfOrthogonal 24 w.1.2.1 ∧ S.decode r w.1.2.1 w.2 = w.1.1.1 then w.2 else 0) (6 * 2 ^ 62) := by
    circuit [SelfOrthogonal]
  exact Circuit.share _ _ parts (Circuit.share _ _ body check)

@[circuit] theorem Sized.samples_bodyOf (sized : S.Sized r) : Samples (fun C : Code p (S.Coord r) => S.bodyOf r C) (2 ^ 66) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  circuit [sized.bodyOf_eq]

@[circuit] theorem Sized.circuit_record (sized : S.Sized r) :
    HasCirc (fun x : S.Stage r p × S.Reply r p => S.record r x.1 x.2) (2 ^ 50) := by
  obtain ⟨_, -⟩ := sized.bounds
  have : HasCirc (fun x : S.Stage r p × S.Reply r p => (x.1.1.1, (x.1.1.2, commit x.1.2.1 x.1.2.2), x.2)) (2 ^ 50) := by circuit
  exact this

@[circuit] theorem Sized.samples_remask (sized : S.Sized r) : Samples (fun o : S.Opened r p => S.remask r o) (2 ^ 60) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  circuit [remask]

variable (valid : S.Valid) (lt : r < S.last)
include valid lt

@[circuit] theorem Valid.circuit_replyOf : HasCirc (fun x : (Fin (S.added r) → S.Coord r → ZMod p) × (S.Coord r → ZMod p) ×
    (S.Coord (r + 1) → ZMod p) × Code p (S.Wide r) => S.replyOf r x.1 x.2.1 x.2.2.1 x.2.2.2) (2 ^ 60) := by
  obtain ⟨_, _, _, _⟩ := (valid.2.1 r lt.le).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.1 (r + 1) lt).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  circuit [replyOf, deletedEntry.eq_unfold, temporary]

@[circuit] theorem Valid.samples_answer : Samples (fun x : Matrix (Fin S.marked) (Fin S.marked) (ZMod p) × (Fin S.marked → ZMod p) ×
    S.Opened r p => S.answer r x.1 x.2.1 x.2.2) (21 * 2 ^ 64) := by
  obtain ⟨_, _, _, _⟩ := (valid.2.1 r lt.le).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.1 (r + 1) lt).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have widen : HasCirc (fun x : (Fin (S.added r) → S.Coord r → ZMod p) × Code p (S.Coord r) =>
      push (S.widening r x.1).mulVecLin x.2) (2 ^ 60) := by
    have this (b : Fin _ → S.Coord r → ZMod p) : S.widening r b =
        of (Sum.elim (fun k : Fin (S.pairs r) × Bool => S.temporary r b (S.joined r + S.punctured r + 2 * k.1 + k.2.toNat)) <|
          Sum.elim (fun k : Fin (S.punctured r) => S.temporary r b (S.joined r + k))
            (Sum.elim (fun i => Pi.single (.inl i) 1) fun j => S.keptEntry r b j)) := by
      ext (_ | _ | _ | _) <;> rfl
    circuit [this, keptEntry, temporary]
  have mask : HasCirc (fun x : Mask (S.n (r + 1)) × Code p (S.Wide r) => push (signed (S.wideMask r x.1)) x.2) (2 ^ 60) := by
    have this (g) (z : S.Wide r → ZMod p) : signed (S.wideMask r g) z =
        Sum.elim (fun k => z (.inl k)) (Sum.elim (fun k => z (.inr (.inl k))) (Mask.apply g fun i => z (.inr (.inr i)))) := by
      ext (_ | _ | _ | _) <;> first | exact one_mul _ | rfl
    circuit [push_eq, this]
  have turn : HasCirc (fun x : Matrix _ _ (ZMod p) × Code p (S.Wide r) => push (S.wideTurn r x.1) x.2) (2 ^ 60) := by
    have this (M) (z : S.Wide r → ZMod p) : S.wideTurn r M z = Sum.elim (fun k => z (.inl k)) (Sum.elim (fun k => z (.inr (.inl k))) <|
        Sum.elim (M *ᵥ fun i => z (.inr (.inr (.inl i)))) fun j => z (.inr (.inr (.inr j)))) := by ext (_ | _ | _ | _) <;> rfl
    circuit [push_eq, this]
  have masks : S.bobMasks r = (shuffle (S.joining r)).prod (Law.pi fun j => (unif Bool).cond fun s => j ∈ S.joining r → s = false) := by
    have some : ∃ s : Fin (S.n (r + 1)) → Bool, ∀ j ∈ S.joining r, s j = false := ⟨fun _ => false, fun _ _ => rfl⟩
    rw [← Law.pi_cond fun j => pr_unif_pos ⟨false, fun _ => rfl⟩, ← unif_pi, ← uniformOn_eq_cond some, shuffle,
      uniformOn_prod ⟨1, fun _ _ => rfl⟩ some]
    exact uniformOn_congr fun _ => forall₂_and
  circuit [answer, masks, carried]

end EKEX.Schedule
