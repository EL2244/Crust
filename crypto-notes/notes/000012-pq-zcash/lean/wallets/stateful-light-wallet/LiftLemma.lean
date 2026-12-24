/- Deterministic core of the lift argument: der_good, and the case splits for items under a release, for bound signatures and for tokens.
   Words are free terms (a clean list of calls). The steps pay, mix, copy, with ends at released roots, and the binding and token forms. No probability. -/
namespace Lift
variable {A : Type}   -- anchors other than 0

inductive W (A : Type) where
  | zero | v (n : Nat) | s (n : Nat) | ok (m : Nat) (b : Option A) | jn (x y : W A)

/-- x lies under y by joins -/
inductive Under : W A → W A → Prop
  | refl (x) : Under x x
  | l {x y z} : Under x y → Under x (.jn y z)
  | r {x y z} : Under x z → Under x (.jn y z)

structure Env (A : Type) where
  lift : A → A → Prop                 -- one lift
  rel  : W A → A → Prop               -- released roots it(y, a), a ≠ 0
  own  : Nat → A → Prop               -- a fresh V table with all secrets (tau, s, lam)
  owe  : Nat → A → Prop               -- token form: a fresh V table without lam
  tok  : Nat → A → Prop               -- token form: signature under kap on it(v n, a)
  sig  : Nat → Option A → Prop        -- t signatures on msg (none) or on H_b(msg, a) (binding form)
  msg  : Nat → Nat                    -- message of item s n

inductive Reach (E : Env A) : A → A → Prop
  | refl (a) : Reach E a a
  | step {a b c} : Reach E a b → E.lift b c → Reach E a c

def Opens (E : Env A) : Option A → Option A → Prop
  | none, _ => True
  | some a0, some a => a0 = a ∨ E.lift a0 a
  | some _, none => False

/-- words a step may take at output anchor a (none = anchor 0); closed under all moves -/
inductive Der (E : Env A) : W A → Option A → Prop
  | rel {y a} : E.rel y a → Der E y (some a)
  | pay {n a} : E.own n a → Der E (.v n) (some a)
  | keyed {n a0 a} : E.owe n a0 → (a0 = a ∨ E.lift a0 a) → E.tok n a → Der E (.v n) (some a)
  | zero {a} : Der E .zero a
  | opn {y a0 a} : Der E y a0 → Opens E a0 a → Der E y a
  | okFree {m b a0 a} : Der E (.ok m b) a0 → Der E (.ok m b) a
  | sign {m b a} : E.sig m b → Der E (.ok m b) a
  | auth {n b a} : Der E (.ok (E.msg n) b) a → (b = none ∨ b = a) → Der E (.s n) a
  | join {x y a} : Der E x a → Der E y a → Der E (.jn x y) a
  | left {x y a} : Der E (.jn x y) a → Der E x a
  | right {x y a} : Der E (.jn x y) a → Der E y a

def Held (E : Env A) (x : W A) (a : Option A) : Prop := ∃ y a0 a1, a = some a1 ∧ E.rel y a0 ∧ Under x y ∧ Reach E a0 a1
def At (E : Env A) (P : A → Prop) (a : Option A) : Prop := ∃ a0 a1, a = some a1 ∧ P a0 ∧ Reach E a0 a1

def Good (E : Env A) : W A → Option A → Prop
  | .zero, _ => True
  | .v n, a => Held E (.v n) a ∨ At E (E.own n) a ∨ At E (E.tok n) a
  | .s n, a => Held E (.s n) a ∨ E.sig (E.msg n) none ∨ At E (fun b => E.sig (E.msg n) (some b)) a
  | .ok m b, _ => E.sig m b
  | .jn x y, a => Good E x a ∧ Good E y a

/-- duty: no count leaves a host (counts are replies) -/
def NoCount (E : Env A) : Prop := ∀ y a m b, E.rel y a → Under (.ok m b) y → E.sig m b

theorem Under.trans {x y z : W A} (h1 : Under x y) (h2 : Under y z) : Under x z := by
  induction h2 with
  | refl => exact h1
  | l _ ih => exact .l ih
  | r _ ih => exact .r ih

theorem reach_open {E : Env A} {a0 a1 : A} {a : Option A} (h : Reach E a0 a1) (o : Opens E (some a1) a) :
    ∃ a2, a = some a2 ∧ Reach E a0 a2 := by
  cases a with
  | none => exact o.elim
  | some a2 => rcases o with e | l
               · exact ⟨a2, rfl, e ▸ h⟩
               · exact ⟨a2, rfl, .step h l⟩

theorem Held.opn {E : Env A} {x a0 a} (h : Held E x a0) (o : Opens E a0 a) : Held E x a := by
  obtain ⟨y, b, c, rfl, r, u, t⟩ := h
  obtain ⟨d, e, t'⟩ := reach_open t o
  exact ⟨y, b, d, e, r, u, t'⟩

theorem At.opn {E : Env A} {P a0 a} (h : At E P a0) (o : Opens E a0 a) : At E P a := by
  obtain ⟨b, c, rfl, p, t⟩ := h
  obtain ⟨d, e, t'⟩ := reach_open t o
  exact ⟨b, d, e, p, t'⟩

theorem Good.opn {E : Env A} : ∀ (x : W A) {a0 a}, Good E x a0 → Opens E a0 a → Good E x a
  | .zero, _, _, _, _ => trivial
  | .v _, _, _, h, o => h.elim (fun h => .inl (h.opn o)) fun h => h.elim (fun h => .inr (.inl (h.opn o))) fun h => .inr (.inr (h.opn o))
  | .s _, _, _, h, o => h.elim (fun h => .inl (h.opn o)) fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (h.opn o))
  | .ok _ _, _, _, h, _ => h
  | .jn x y, _, _, h, o => ⟨Good.opn x h.1 o, Good.opn y h.2 o⟩

theorem good_rel {E : Env A} (nc : NoCount E) {y a} (r : E.rel y a) : ∀ x, Under x y → Good E x (some a)
  | .zero, _ => trivial
  | .v _, u => .inl ⟨y, a, a, rfl, r, u, .refl a⟩
  | .s _, u => .inl ⟨y, a, a, rfl, r, u, .refl a⟩
  | .ok m b, u => nc y a m b r u
  | .jn x z, u => ⟨good_rel nc r x ((Under.l (.refl x)).trans u), good_rel nc r z ((Under.r (.refl z)).trans u)⟩

/-- the lift lemma, with the binding and token forms -/
theorem der_good {E : Env A} (nc : NoCount E) {x a} (d : Der E x a) : Good E x a := by
  induction d with
  | rel r => exact good_rel nc r _ (.refl _)
  | pay h => exact .inr (.inl ⟨_, _, rfl, h, .refl _⟩)
  | keyed _ _ t => exact .inr (.inr ⟨_, _, rfl, t, .refl _⟩)
  | zero => trivial
  | opn _ o ih => exact Good.opn _ ih o
  | okFree _ ih => exact ih
  | sign h => exact h
  | @auth n b a _ hb ih =>
    rcases hb with e | e
    · subst e; exact .inr (.inl ih)
    · subst e
      cases b with
      | none => exact .inr (.inl ih)
      | some c => exact .inr (.inr ⟨c, c, rfl, ih, .refl c⟩)
  | join _ _ i1 i2 => exact ⟨i1, i2⟩
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2

theorem Good.under {E : Env A} {x y : W A} {a} (u : Under x y) (g : Good E y a) : Good E x a := by
  induction u with
  | refl => exact g
  | l _ ih => exact ih g.1
  | r _ ih => exact ih g.2

/-- lifts come from anchors of the chain -/
theorem onChain {E : Env A} {C : A → Prop} (hlift : ∀ a b, E.lift a b → C b → C a) {a b} (t : Reach E a b) (c : C b) : C a := by
  induction t with
  | refl => exact c
  | step _ l ih => exact ih (hlift _ _ l c)

/-- action items: no fresh table, no token: the item lies under a release on C that lifts to a -/
theorem action_under_release {E : Env A} {C : A → Prop} (nc : NoCount E) (hlift : ∀ a b, E.lift a b → C b → C a) {y a n}
    (d : Der E y (some a)) (c : C a) (u : Under (.v n) y) (no : ∀ b, ¬ E.own n b) (nt : ∀ b, ¬ E.tok n b) :
    ∃ z b, E.rel z b ∧ Under (.v n) z ∧ C b ∧ Reach E b a := by
  rcases (der_good nc d).under u with ⟨z, b, a1, e, r, u', t⟩ | ⟨b, _, _, p, _⟩ | ⟨b, _, _, p, _⟩
  · cases e; exact ⟨z, b, r, u', onChain hlift t c, t⟩
  · exact (no b p).elim
  · exact (nt b p).elim

/-- whole derivations (no released ends), any V tables; only bound signatures, on tested anchors -/
theorem bound_sig_anchor {E : Env A} {C Tested : A → Prop} (whole : ∀ y a, ¬ E.rel y a) (hlift : ∀ a b, E.lift a b → C b → C a) {y a n}
    (d : Der E y (some a)) (c : C a) (u : Under (.s n) y)
    (np : ¬ E.sig (E.msg n) none) (bd : ∀ b, E.sig (E.msg n) (some b) → Tested b) : ∃ b, Tested b ∧ C b ∧ Reach E b a := by
  rcases (der_good (fun y a _ _ r _ => (whole y a r).elim) d).under u with ⟨z, b, _, _, r, _, _⟩ | p | ⟨b, a1, e, p, t⟩
  · exact (whole z b r).elim
  · exact (np p).elim
  · cases e; exact ⟨b, bd b p, onChain hlift t c, t⟩

/-- whole derivations, any signatures; lam unfound; tokens on released (item, anchor) only -/
theorem token_anchor {E : Env A} {C : A → Prop} {R : Nat → A → Prop} (whole : ∀ y a, ¬ E.rel y a) (hlift : ∀ a b, E.lift a b → C b → C a) {y a n}
    (d : Der E y (some a)) (c : C a) (u : Under (.v n) y)
    (no : ∀ b, ¬ E.own n b) (tk : ∀ b, E.tok n b → R n b) : ∃ b, R n b ∧ C b ∧ Reach E b a := by
  rcases (der_good (fun y a _ _ r _ => (whole y a r).elim) d).under u with ⟨z, b, _, _, r, _, _⟩ | ⟨b, _, _, p, _⟩ | ⟨b, a1, e, p, t⟩
  · exact (whole z b r).elim
  · exact (no b p).elim
  · cases e; exact ⟨b, tk b p, onChain hlift t c, t⟩

/-- the swapped inputs exist in the binding form -/
theorem swap_bound {E : Env A} {n k a0 a} (h : E.own n a0) (l : a0 = a ∨ E.lift a0 a) (g : E.sig (E.msg k) (some a)) :
    Der E (.jn (.v n) (.s k)) (some a) :=
  .join (.opn (.pay h) l) (.auth (.sign g) (.inr rfl))
def TrueV (E : Env A) : W A → Option A → Prop
  | .v n, a => At E (fun b => E.own n b ∨ E.owe n b) a
  | .jn x y, a => TrueV E x a ∧ TrueV E y a
  | _, _ => True
theorem TrueV.opn {E : Env A} : ∀ (x : W A) {a0 a}, TrueV E x a0 → Opens E a0 a → TrueV E x a
  | .zero, _, _, _, _ => trivial
  | .v _, _, _, h, o => At.opn h o
  | .s _, _, _, _, _ => trivial
  | .ok _ _, _, _, _, _ => trivial
  | .jn x y, _, _, h, o => ⟨TrueV.opn x h.1 o, TrueV.opn y h.2 o⟩
/-- where the plan's bit p falls (or in group 0 with p = 0), every witness has shown = 1 -/
theorem shown_forced (first new shown p' p : Bool) (hp : p = ((new || p') && !shown)) (hf : first = true → new = true)
    (plan : p = false ∧ (first = true ∨ p' = true)) : shown = true := by
  revert hp hf plan; cases first <;> cases new <;> cases shown <;> cases p' <;> cases p <;> simp

/-- non-vacuity: two branches, a bound signature on 'true'; the form exists there and not on 'false' -/
def E0 : Env Bool := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ b => b = some true, id⟩
example : Der E0 (.jn (.v 0) (.s 0)) (some true) := swap_bound (a0 := true) trivial (.inl rfl) rfl
example : ¬ Der E0 (.jn (.v 0) (.s 0)) (some false) := fun d => by
  obtain ⟨b, t, c, _⟩ := bound_sig_anchor (E := E0) (C := fun a => a = false) (Tested := fun a => a = true) (fun _ _ h => h) (fun _ _ h => False.elim h) d rfl (.r (.refl _))
    (by intro h; cases h) (by intro b h; cases h; rfl)
  rw [t] at c; cases c

end Lift
