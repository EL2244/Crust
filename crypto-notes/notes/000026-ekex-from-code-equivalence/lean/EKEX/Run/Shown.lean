import EKEX.Run.Wide
import EKEX.Run.Bodies
import EKEX.Run.Assembly

/-! # A round that starts from a fresh commitment

Here we rewrite such a round, with both of its openings in sight, as a function of the pairs of codes that appear in
`EKEX.Hiding`. No observer is involved yet. -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p]

/-- A uniform code of round `r`. -/
abbrev roundLaw (p : ℕ) [Modulus p] : Law (Code p (S.Coord r)) := codeLaw p _ (S.excess r)

/-- A fresh commitment to `v`, with its opening. -/
def freshOpened (v : Fin S.marked → ZMod p) : Law (S.Opened r p) :=
  (unif _).bind fun w => (S.roundLaw r p).map fun C => (C, opening v w)

/-- A commitment with its opening, Bob's answer, and the opening that Alice would relay. -/
abbrev Shown (p : ℕ) [Modulus p] : Type := S.Opened r p × S.Reply r p × (S.Coord (r + 1) → ZMod p)

/-- Bob answers a commitment on a uniform code with the opening `z`. -/
def shown (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) (c : Fin S.marked → ZMod p) (z : S.Coord r → ZMod p) :
    Law (S.Shown r p) :=
  (S.roundLaw r p).bind fun C => (S.answer r M c (C, z)).map fun a => ((C, z), a)

/-- Alice sends a commitment with the body of its code. -/
def withBody (past : S.Past p r) (o : S.Opened r p) : Law (S.Stage r p) := (S.bodyOf r o.1).map fun β => ((past, β), o)

/-- Adds a round to the earlier messages. -/
def appendRound (past : S.Past p r) (t : S.Shown r p) : Law (S.Past p (r + 1)) :=
  (S.withBody r past t.1).map fun s => S.record r s t.2.1

/-- Alice's next commitment. -/
def next (alice : AliceScript p S.marked) (a : S.Reply r p × (S.Coord (r + 1) → ZMod p)) : Law (S.Opened (r + 1) p) :=
  if alice.relays (r + 1) then S.relayed r (alice.value (r + 1)) a else S.freshOpened (r + 1) (alice.value (r + 1))

/-- The signs that an opening carries into the next round. -/
def keptSigns (w : Fin (S.n r) → Bool) (j : Fin (S.n (r + 1))) : Bool :=
  if h : j < S.joined r then false else w ⟨j - S.joined r + S.setAside r, by simp only [joined, setAside] at h ⊢; omega⟩

theorem carried_opening (v v' : Fin S.marked → ZMod p) (w) : S.carried r v' (opening v w) = opening v' (S.keptSigns r w) := by
  ext (i | j)
  · rfl
  · simp only [carried, opening, keptSigns, Sum.elim_inr]
    split_ifs
    exacts [rfl, S.unit_dot r _ _]

/-- The coordinates that Bob's mask leaves in place. -/
def wideMarked : Finset (S.Wide r) := Finset.univ.disjSum (Finset.univ.disjSum (Finset.univ.disjSum (S.joining r)))

def wideSigns (w : Fin (S.n (r + 1)) → Bool) : S.Wide r → Bool := signsAfter _ (signsAfter _ (signsAfter _ w))

/-- A uniform wide code, and a shuffled copy with `M` applied to the value, as far as the added pairs keep them. -/
def turnedPair (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) : Law (Code p (S.Wide r) × Code p (S.Wide r)) :=
  (S.wideLaw r p).bind fun U => (shuffle (S.wideMarked r)).map fun π =>
    (keptBy (S.addedPair r) U, keptBy (S.addedPair r) (push (S.wideTurn r M) (U.restrict π)))

theorem wideTurn_one : S.wideTurn r (1 : Matrix _ _ (ZMod p)) = .id := by
  refine LinearMap.ext fun z => funext ?_
  rintro (k | k | i | j)
  exacts [rfl, rfl, congrFun (one_mulVec fun j => z (.inr (.inr (.inl j)))) i, rfl]

theorem push_wideTurn_flip (M : Matrix _ _ (ZMod p)) (w) (Y : Code p (S.Wide r)) :
    push (S.wideTurn r M) (Run.flip (S.wideSigns r w) Y) = Run.flip (S.wideSigns r w) (push (S.wideTurn r M) Y) := by
  have asPush (Y : Code p (S.Wide r)) : Run.flip (S.wideSigns r w) Y = push (signed (1, S.wideSigns r w)) Y := by
    rw [push_signed]; exact congrArg _ (Submodule.map_id Y).symm
  rw [asPush, asPush, push_push, push_push]
  refine congrArg (push · Y) (LinearMap.ext fun z => funext ?_)
  rintro (k | k | i | j)
  any_goals rfl
  show (M *ᵥ fun j => 1 * z (.inr (.inr (.inl j)))) i = 1 * (M *ᵥ fun j => z (.inr (.inr (.inl j)))) i
  simp only [one_mul]

variable {S r}

/-- The scripts make Alice's commitment of round `r` hold `x r`, and make Bob change that as the script `ideal` would. -/
structure Tells (σ : S.Scripts p) (x : ℕ → Fin S.marked → ZMod p) (ideal : BobScript p S.marked) : Prop where
  fresh : ∀ r ≤ S.last, ¬σ.1.relays r → σ.1.value r = x r
  changed : ∀ r < S.last, σ.2.turn r *ᵥ x r + σ.2.shift r = ideal.turn r *ᵥ x r + ideal.shift r
  relayed : ∀ r < S.last, σ.1.relays (r + 1) → ideal.turn r *ᵥ x r + ideal.shift r + σ.1.value (r + 1) = x (r + 1)
  blank : σ.1.relays 0 → ¬σ.1.relays 1
  permutes : ∀ r, ∃ t, S.wideTurn r (ideal.turn r) = signed t

/-- A round, drawn from its wide code. -/
def Steps.shownFrom (steps : S.Steps r) (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) (z : S.Coord r → ZMod p) (y : S.Coord (r + 1) → ZMod p) :
    Law (S.Shown r p) :=
  (S.bobMasks r).bind fun g => (S.wideLaw r p).map fun Y =>
    steps.tell z (g.apply y) Y (push (S.wideTurn r M) (push (signed (S.wideMask r g)) Y))

theorem Steps.close_shown (steps : S.Steps r) (sized : S.Sized r) (M c) (v : Fin S.marked → ZMod p) (w) :
    Close slip (S.shown r M c (opening v w)) (steps.shownFrom M (opening v w) (opening (M *ᵥ v + c) (S.keptSigns r w))) := by
  have close := (steps.close_wide (p := p) sized).bind_left fun Y => (S.bobMasks r).map fun g =>
    steps.tell (opening v w) (g.apply (opening (M *ᵥ v + c) (S.keptSigns r w))) Y
      (push (S.wideTurn r M) (push (signed (S.wideMask r g)) Y))
  refine (congrArg₂ (Close slip) ?_ (Law.bind_comm ..)).mp close
  rw [Law.bind_bind]
  refine Law.bind_congr _ fun C => ?_
  rw [answer, Law.map_bind, Law.bind_map]
  refine Law.bind_congr_support _ fun b frame => ?_
  simp only [steps.tell_widening frame, carried_opening]; rfl

/-- With the signs taken out, Bob's mask is a shuffle. -/
theorem Steps.shownFrom_eq (steps : S.Steps r) (M z) (v : Fin S.marked → ZMod p) (w) :
    steps.shownFrom M z (opening v (S.keptSigns r w)) = (signsOff (S.joining r)).bind fun w' => (S.turnedPair r M).map fun Y =>
      steps.tell z (opening v w') (Run.flip (S.wideSigns r (S.keptSigns r w)) Y.1) (Run.flip (S.wideSigns r w') Y.2) := by
  rw [Steps.shownFrom, bobMasks, masks_eq (w := S.keptSigns r w) (S.joining r) fun j hj => dite_eq_left (Finset.mem_filter.1 hj).2, Law.bind_bind]
  refine Law.bind_congr _ fun w' => ?_
  simp only [turnedPair, wideMarked, shuffle_after, Law.map_map, Law.bind_map, Law.map_bind]
  refine Eq.trans (Law.bind_congr _ fun π => ?_) (Law.bind_comm ..)
  conv_lhs => rw [wideLaw, ← codeLaw_flip (S.wideSigns r (S.keptSigns r w)), Law.map_map]
  refine Law.map_congr _ fun U => ?_
  have mask : S.wideMask r (carrying π (S.keptSigns r w) w') = carrying
      ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr π)))
      (S.wideSigns r (S.keptSigns r w)) (S.wideSigns r w') := by simp only [wideMask, after_carrying, wideSigns]
  dsimp only
  rw [carrying_apply, mask, push_carrying, push_wideTurn_flip, ← steps.tell_keptBy, keptBy_flip fun _ => rfl, keptBy_flip fun _ => rfl]

variable (S r) in
/-- A uniform code, and its image under a mask that turns the signs `w` into `w'`. -/
def maskedPair (p : ℕ) [Modulus p] (w w' : Fin (S.n r) → Bool) : Law (Code p (S.Coord r) × Code p (S.Coord r)) :=
  (S.roundLaw r p).bind fun C => law fun π => (C, push (signed (after _ (carrying π w w'))) C)

/-- The same for Alice's mask, and for the last one. -/
theorem maskedPair_eq (w w') : S.maskedPair r p w w' = (S.roundLaw r p).bind fun U =>
    (shuffle (Finset.univ.disjSum ∅)).map fun π : Equiv.Perm (S.Coord r) =>
      (Run.flip (signsAfter _ w) U, Run.flip (signsAfter _ w') (U.restrict π)) := by
  conv_lhs => rw [maskedPair, roundLaw, ← codeLaw_flip (signsAfter _ w), Law.map_bind]
  refine Law.bind_congr _ fun U => ?_
  simp only [shuffle_after, Law.map_map, after_carrying, push_carrying]
  rw [shuffle, uniformOn_of_all (by simp)]; rfl

theorem remask_opening (C) (v : Fin S.marked → ZMod p) (w) : S.remask r (C, opening v w) =
    (unif _).bind fun w' => law fun π => (push (signed (after _ (carrying π w w'))) C, opening v w') := by
  rw [remask, law, show unif (Mask (S.n r)) = _ from unif_masks w]
  simp only [Law.bind_map, law_map, carrying_apply]

/-- If Alice does not relay, what follows depends on the commitment and not on its opening. -/
theorem advance_congr {σ : S.Scripts p} (h : ¬σ.1.relays (r + 1)) (m : S.Sent r p) {C} {z z' : S.Coord r → ZMod p}
    (same : commit C z = commit C z') : S.advance r σ (m, C, z) = S.advance r σ (m, C, z') := by
  have this (z) : S.draft r σ (m, C, z) = (S.reply r σ.2 (commit C z)).map fun a => ((m.1, (m.2, commit C z), a), none) := by
    rw [S.reply_commit r σ.2 (C, z)]; simp only [draft, ite_eq_right h]; rfl
  rw [advance, advance, this, this, same]

theorem Sized.close_complete (sized : S.Sized r) (alice : AliceScript p S.marked) (past : S.Past p r) :
    Close slip ((unif _).bind (S.complete r alice (past, none)))
      (((S.roundLaw r p).prod (S.newOpening r alice)).bind (S.withBody r past)) := by
  have close := (sized.close_fresh (p := p)).bind_left fun x => (S.newOpening r alice).map fun z => ((past, x.1), x.2, z)
  refine (congrArg (Close slip _) ?_).mp close
  rw [Law.prod_bind, Law.bind_bind]
  exact Law.bind_congr _ fun C => Law.bind_comm (S.bodyOf r C) (S.newOpening r alice) fun β z => .pure ((past, β), C, z)

theorem freshOpened_eq {alice : AliceScript p S.marked} (h : ¬alice.relays r) :
    (S.roundLaw r p).prod (S.newOpening r alice) = S.freshOpened r (alice.value r) := by
  rw [newOpening, ite_eq_right h]
  exact Law.bind_comm (S.roundLaw r p) (unif _) fun C w => .pure (C, opening (alice.value r) w)

theorem Sized.close_advance (sized : S.Sized (r + 1)) (σ : S.Scripts p) (s : S.Stage r p) :
    Close slip (S.advance r σ s) ((S.answer r (σ.2.turn r) (σ.2.shift r) s.2).bind fun a =>
      (S.next r σ.1 a).bind (S.withBody (r + 1) (S.record r s a.1))) := by
  rw [advance, singly, draft, Law.bind_bind]
  refine Close.bind _ fun a => ?_
  unfold next
  split_ifs with relays
  · exact .of_eq rfl slip_pos.le
  · rw [← freshOpened_eq relays]
    exact sized.close_complete σ.1 _

end EKEX.Schedule
