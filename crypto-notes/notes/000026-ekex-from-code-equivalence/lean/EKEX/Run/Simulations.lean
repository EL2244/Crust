import EKEX.Run.Shown
import EKEX.Observers
import EKEX.Run.AssemblyCircuits

/-! # The simulations of the rounds have small circuits -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
set_option synthInstance.maxSize 4000
variable {S : Schedule} {r : ℕ} {p : ℕ} [Modulus p]

theorem Sized.cheap_flips (sized : S.Sized r) (s s' : S.Coord r → Bool) :
    Cheap fun U : Code p (S.Coord r) × Code p (S.Coord r) =>
      .pure (Run.flip s (ofHull (S.excess r) U.1), Run.flip s' (ofHull (S.excess r) U.2)) := by
  obtain ⟨_, -⟩ := sized.bounds
  cheap

theorem Sized.cheap_blank (sized : S.Sized 0) (z : S.Coord 0 → ZMod p) :
    Cheap fun B : Commitment p (S.Coord 0) => S.withBody 0 () (B.code, B.syndrome + z) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  have : Complexity.len (S.Past p 0) ≤ 0 := Size.len_unit
  cheap [withBody]

set_option hygiene false in
/-- Collects the bounds on all sizes in a round. -/
local macro "round_sizes" valid:ident lt:ident : tactic => `(tactic| (
  have sized := ($valid).2.1 r (Nat.le_of_lt $lt)
  have sized' := ($valid).2.1 (r + 1) $lt
  obtain ⟨_, _, _, _⟩ := sized.bounds
  obtain ⟨_, _, _, _⟩ := sized'.bounds
  obtain ⟨_, _, _, _⟩ := (($valid).2.2 r $lt).bounds
  have before := Valid.len_past (p := p) $valid (Nat.le_of_lt $lt)
  have before' := Valid.len_past (p := p) (r := r + 1) $valid $lt))

variable (valid : S.Valid) (lt : r < S.last)
include valid lt

theorem Valid.cheap_duals : Cheap fun Y : Code p (S.Wide r) × Code p (S.Wide r) => .pure (Y.1.dual, Y.2.dual) := by
  round_sizes valid lt
  cheap

theorem Valid.cheap_tell (z : S.Coord r → ZMod p) (y s s') : Cheap fun Y : Code p (S.Wide r) × Code p (S.Wide r) =>
    .pure ((valid.2.2 r lt).tell z y (Run.flip s Y.1) (Run.flip s' Y.2)) := by
  round_sizes valid lt
  cheap [Steps.tell]

theorem Valid.cheap_unrelay (z : S.Coord r → ZMod p) (y y' : S.Coord (r + 1) → ZMod p) (g : Signed (S.Wide r)) :
    Cheap fun x : Code p (S.Coord (r + 1)) × Code p (S.Coord (r + 1)) => (S.unrelay r x.1).map fun Y =>
      ((valid.2.2 r lt).tell z y ((Run.flip g.2 Y).restrict g.1.symm) Y, x.2, y') := by
  round_sizes valid lt
  cheap [Steps.tell, unrelay]

theorem Valid.cheap_next (alice : AliceScript p S.marked) :
    Cheap fun t : S.Shown r p => (S.next r alice t.2).map fun o => (t, o) := by
  round_sizes valid lt
  cheap [next, relayed, freshOpened, roundLaw, codeLaw]

theorem Valid.cheap_appendRound (past : S.Past p r) : Cheap fun x : S.Shown r p × S.Opened (r + 1) p =>
    (S.appendRound r past x.1).bind fun past' => S.withBody (r + 1) past' x.2 := by
  round_sizes valid lt
  cheap [appendRound, withBody]

theorem Valid.cheap_advance (σ : S.Scripts p) : Cheap (S.advance r σ) := by
  round_sizes valid lt
  have own (o : Option (S.Body (r + 1) p)) : ownBody o = o.elim (unif _) fun β => .pure β := by cases o <;> rfl
  obtain ⟨c, form⟩ : ∃ c, S.advance r σ = fun s => singly (S.prescribes (r + 1)) (draftOn c s) fun x β => completeOn c x β :=
    ⟨cueOf (X := Unit) (r + 1) (.inl σ), rfl⟩
  cheap [form, singly, own, prescribes]

end EKEX.Schedule
