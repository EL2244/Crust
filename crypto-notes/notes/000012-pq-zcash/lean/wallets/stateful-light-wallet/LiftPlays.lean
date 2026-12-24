import LiftQuorums
/-! Proposition 11.3 in the model of LiftLemma: two more steps keep every derived item true, and the lift lemma fails. -/
namespace Lift
variable {A : Type}

/-- Der with two more steps. wk n a is a witness for action n at anchor a that lacks tau and s. -/
inductive DerX (E : Env A) (wk : Nat → A → Prop) : W A → Option A → Prop
  | rel {y a} : E.rel y a → DerX E wk y (some a)
  | pay {n a} : E.own n a → DerX E wk (.v n) (some a)
  | zero {a} : DerX E wk .zero a
  | opn {y a0 a} : DerX E wk y a0 → Opens E a0 a → DerX E wk y a
  | okFree {m b a0 a} : DerX E wk (.ok m b) a0 → DerX E wk (.ok m b) a
  | sign {m b a} : E.sig m b → DerX E wk (.ok m b) a
  | auth {n b a} : DerX E wk (.ok (E.msg n) b) a → (b = none ∨ b = a) → DerX E wk (.s n) a
  | join {x y a} : DerX E wk x a → DerX E wk y a → DerX E wk (.jn x y) a
  | left {x y a} : DerX E wk (.jn x y) a → DerX E wk x a
  | right {x y a} : DerX E wk (.jn x y) a → DerX E wk y a
  | move {n a0 a} : DerX E wk (.v n) a0 → wk n a → DerX E wk (.v n) (some a)
  | float {n a0 a} : DerX E wk (.s n) a0 → DerX E wk (.s n) a

/-- An item is true if a whole witness exists, whoever knows it: sec n says that tau and s of action n exist,
    sgd m that the message m was signed. -/
def True' (E : Env A) (wk : Nat → A → Prop) (sec sgd : Nat → Prop) : W A → Option A → Prop
  | .zero, _ => True
  | .v n, a => sec n ∧ At E (wk n) a
  | .s n, _ => sgd (E.msg n)
  | .ok m _, _ => sgd m
  | .jn x y, a => True' E wk sec sgd x a ∧ True' E wk sec sgd y a

theorem True'.opn {E : Env A} {wk sec sgd} : ∀ (x : W A) {a0 a}, True' E wk sec sgd x a0 → Opens E a0 a → True' E wk sec sgd x a
  | .zero, _, _, _, _ => trivial
  | .v _, _, _, h, o => ⟨h.1, h.2.opn o⟩
  | .s _, _, _, h, _ => h
  | .ok _ _, _, _, h, _ => h
  | .jn x y, _, _, h, o => ⟨True'.opn x h.1 o, True'.opn y h.2 o⟩

/-- if releases, fresh witnesses and signatures are true, so is all that the longer system derives -/
theorem derX_true {E : Env A} {wk sec sgd} (hr : ∀ y a, E.rel y a → True' E wk sec sgd y (some a))
    (ho : ∀ n a, E.own n a → sec n ∧ wk n a) (hs : ∀ m b, E.sig m b → sgd m) {x a} (d : DerX E wk x a) :
    True' E wk sec sgd x a := by
  induction d with
  | rel r => exact hr _ _ r
  | pay h => exact ⟨(ho _ _ h).1, _, _, rfl, (ho _ _ h).2, .refl _⟩
  | zero => trivial
  | opn _ o ih => exact True'.opn _ ih o
  | okFree _ ih => exact ih
  | sign h => exact hs _ _ h
  | auth _ _ ih => exact ih
  | join _ _ i1 i2 => exact ⟨i1, i2⟩
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2
  | move _ h ih => exact ⟨ih.1, _, _, rfl, h, .refl _⟩
  | float _ ih => exact ih

/-- two branches and one release, on the branch 'true'; the adversary has no secret and no signature -/
def E1 : Env Bool := ⟨fun _ _ => False, fun y a => y = .jn (.v 0) (.s 0) ∧ a = true, fun _ _ => False,
  fun _ _ => False, fun _ _ => False, fun _ _ => False, id⟩

/-- the longer system moves the payment to the branch 'false', where nothing was released; its steps are true;
    the system of LiftLemma derives it on 'true' and not on 'false' -/
theorem sound_steps_move :
    DerX E1 (fun _ _ => True) (.jn (.v 0) (.s 0)) (some false) ∧ (∀ y, ¬ E1.rel y false) ∧
    (∀ x a, DerX E1 (fun _ _ => True) x a → True' E1 (fun _ _ => True) (· = 0) (· = 0) x a) ∧
    Der E1 (.jn (.v 0) (.s 0)) (some true) ∧ ¬ Der E1 (.jn (.v 0) (.s 0)) (some false) := by
  have r : E1.rel (.jn (.v 0) (.s 0)) true := ⟨rfl, rfl⟩
  refine ⟨.join (.move (.left (.rel r)) trivial) (.float (.right (.rel r))), fun _ h => Bool.noConfusion h.2, fun x a d => ?_, .rel r, fun d => ?_⟩
  · refine derX_true (E := E1) ?_ (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) d
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨⟨rfl, _, _, rfl, trivial, .refl _⟩, rfl⟩
  · have nc : NoCount E1 := by
      rintro _ _ m b ⟨rfl, rfl⟩ u
      cases u with
      | l u => cases u
      | r u => cases u
    obtain ⟨z, b, h, _, c, _⟩ := action_under_release (C := (· = false)) nc (fun _ _ h => False.elim h) d rfl (.l (.refl _))
      (fun _ h => h) (fun _ h => h)
    rw [c] at h; cases h.2

/-- a quorum of 2 of 3 with one open place: the hypotheses of bound_quorum_anchor hold on the tested branch, and with two
    open places the payment reaches the other branch -/
def sigQ (opn : List Nat) (p : Nat) : Msg Bool → Prop
  | .plain _ => p ∈ opn
  | .anc _ a => p ∈ opn ∨ a = true
  | .root .. => False
def EQ (opn : List Nat) : Env Bool := mk (fun _ _ => False) (fun _ _ => True) (fun _ _ => False) id (sigQ opn) (fun _ p => p < 3) 2 id
theorem quorum_plays : Der (EQ [0]) (.s 0) (some true) ∧ ¬ Der (EQ [0]) (.s 0) (some false) ∧ Der (EQ [0, 1]) (.s 0) (some false) := by
  refine ⟨.auth (b := some true) (.sign ⟨[0, 1], by decide, by decide, fun p hp => ⟨by simp at hp; omega, .inr ⟨true, rfl, .inr rfl⟩⟩⟩) (.inr rfl),
    fun d => ?_, .auth (b := none) (.sign ⟨[0, 1], by decide, by decide, fun p hp => ⟨by simp at hp; omega, .inl hp⟩⟩) (.inl rfl)⟩
  obtain ⟨b, t, c, _⟩ := bound_quorum_anchor (C := (· = false)) (Tested := (· = true)) [0] (by decide) (fun _ _ h => h.elim) d rfl (.refl _)
    fun p _ hn => ⟨hn, fun b h => h.resolve_left hn⟩
  rw [t] at c; cases c
/-- a planted key that signed on the branch 'true' only: the action is derived there and not on 'false' -/
def ET : Env Bool := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => True, fun _ a => a = true, fun _ _ => True, id⟩
theorem token_plays : Der ET (.v 0) (some true) ∧ ¬ Der ET (.v 0) (some false) :=
  ⟨.keyed (a0 := true) trivial (.inl rfl) rfl, fun d => by
    obtain ⟨b, t, c, _⟩ := token_anchor (E := ET) (C := (· = false)) (R := fun _ a => a = true) (fun _ _ h => h) (fun _ _ h => h.elim) d rfl
      (.refl _) (fun _ h => h) fun _ h => h
    rw [t] at c; cases c⟩
/-- the moves that the adversary has on a release: split, rejoin, lift -/
theorem der_moves {E : Env A} {x y z a b} (d : Der E (.jn x y) (some a)) (e : Der E z (some b)) (l : E.lift a b) :
    Der E (.jn y z) (some b) ∧ Der E (.jn z x) (some b) :=
  ⟨.join (.opn (.right d) (.inr l)) e, .join e (.opn (.left d) (.inr l))⟩
end Lift
