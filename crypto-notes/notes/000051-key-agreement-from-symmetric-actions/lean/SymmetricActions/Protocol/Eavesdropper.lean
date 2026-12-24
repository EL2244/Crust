import SymmetricActions.Protocol.Opening
import SymmetricActions.Protocol.Sifting

/-! # The eavesdropper who has a solver (Proposition 15.5)

She calls the solver several times on every object of gadget 0, reads the cards, and computes Alice's key as Alice does. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity
set_option synthInstance.maxSize 2000

variable {n m N R : ℕ} {I J X : Type} [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I] [Coded I]
  [Fintype J] [DecidableEq J] [Coded J]

/-- What Eve knows about the common input: for each program, whether it is active, which shares add up to its secret, and
transversals for the claims of its premise. -/
abbrev Knowledge (n : ℕ) (I J : Type) : Type := J → Bool × Finset I × (Leaf n I → Transversals n)

/-- The place of a card of gadget 0: request or reply, the run, and the commitment. -/
abbrev Place (n : ℕ) (I T : Type) : Type := Bool × T × Commitment n I × F2

/-- The card at a place of gadget 0, as Eve reads it from the messages. -/
def cardAt (view : View n I m (J × Fin (N + 1)) X) (place : Place n I (J × Fin (N + 1))) : Card n X :=
  (read (if place.1 then view ⟨2, by omega⟩ else view ⟨1, by omega⟩)).1 place.2

variable (P : J → Program n I m)

open Classical in
/-- The side that Eve sees on a card, given the solver's answers. -/
def seenSide (known : Knowledge n I J) (x : X) (view : View n I m (J × Fin (N + 1)) X)
    (answers : Place n I (J × Fin (N + 1)) × Fin R → Perm (Fin n)) (place : Place n I (J × Fin (N + 1))) : F2 :=
  let ρ := (P place.2.1.1).premise.claim place.2.2.1.1
  if ∃ i, shuffle (recover ((known place.2.1.1).2.2 place.2.2.1.1) ρ (cardAt view place).2.1 (answers (place, i))) (face x ρ 0) =
    cardAt view place then 0 else 1

/-- Eve's guess at the key, given the sides that she sees. -/
def decipher (known : Knowledge n I J) (view : View n I m (J × Fin (N + 1)) X) (see : Place n I (J × Fin (N + 1)) → F2) : F2 :=
  sumOfKeys (fun j => (known j).1) fun j => majority fun i =>
    (read (view (Fin.last _))).2 (j, i) + ∑ z ∈ (known j).2.1, overhear (fun isReply k => see (isReply, (j, i), k)) z

theorem cardAt_publish (x : X) (w : J × Fin (N + 1) → Transcript n I m X × F2) (place) :
    cardAt (publish P x w) place = opening (w place.2.1).1 place.1 place.2.2 := by
  obtain ⟨_ | _, o⟩ := place <;> simp [cardAt, publish, script, opening]

/-- If the solver has succeeded once on each object, then Eve has Alice's key. -/
theorem exists_knowledge (valid : ∀ j, (P j).Valid) (opens : ∀ j, (P j).Opens) (x : X) : ∃ known : Knowledge n I J,
    ∀ (p : SessionCoins n I m J N) (answers : _ × Fin R → Perm (Fin n)), let view := viewOf P x p
      (∀ place, ∃ i, answers (place, i) • x = (cardAt view place).1) →
        decipher known view (seenSide P known x view answers) = aliceKey P x p := by
  classical
  choose table recovers using exists_recover (n := n) x
  choose! T sum using fun j (h : active P x j) => (opens j).exists_overhear (valid j) (x := x) (by simpa [active] using h)
  refine ⟨fun j => (active P x j, T j, fun e => table ((P j).premise.claim e)), ?_⟩
  rintro ⟨keys, ω⟩
  intro answers view solved
  refine Finset.sum_congr rfl fun j _ => ite_congr rfl (fun h => congrArg majority (funext fun i => ?_)) fun _ => rfl
  refine congrArg₂ (· + ·) ?_ (.trans (Finset.sum_congr rfl fun z _ => ?_) (sum j h _ (ω (j, i)).2.1 (ω (j, i)).2.2))
  · simp [view, viewOf, publish, script_last, session, show active P x j from h]
  refine congrArg (overhear · z) (funext₂ fun isReply k => if_congr ?_ rfl rfl)
  rw [← show cardAt view (isReply, (j, i), k) = opening ((P j).run x _ (ω (j, i)).2.1 (ω (j, i)).2.2) isReply k from cardAt_publish ..]
  exact ⟨fun ⟨_, h⟩ => alike_iff.2 ⟨_, h.symm⟩, fun alike => (solved _).imp fun _ h => recovers _ _ _ h alike⟩

end SymmetricActions.Cards
