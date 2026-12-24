import SumOfPermutations.Programming.Elementary

/-!
# Procedures that are programs

A family of procedures is `Programmable` if it is built from constant-time pieces by queries, sequencing, branching and
loops. Then one program mirrors all of them. The tactic `program` takes a procedure apart along these rules.
-/

noncomputable section
namespace SumOfPermutations
open Family (G K)
open Data
variable {ι : Type 1} [Family ι]

/-- The procedures that are built from constant-time pieces. -/
inductive Programmable {X Y : ι → Type} [Data X] [Data Y] :
    ∀ {A B : ι → Type} [Data A] [Data B], (∀ i, A i → Proc (X i) (Y i) (B i)) → Prop
  | protected pure {A B} [Data A] [Data B] {f : ∀ i, A i → B i} (h : Elementary f) : Programmable fun i a => pure (f i a)
  | sample {A B} [Data A] [Data B] {μ : ∀ i, A i → Law (B i)} (h : Drawable μ) : Programmable fun i a => .sample (μ i a)
  | query {A} [Data A] {x : ∀ i, A i → X i} (h : Elementary x) : Programmable fun i a => .query (x i a)
  | comp {A B C} [Data A] [Data B] [Data C] {p : ∀ i, B i → Proc (X i) (Y i) (C i)} {f : ∀ i, A i → B i}
    (h : Programmable p) (hf : Elementary f) : Programmable fun i a => p i (f i a)
  | protected bind {A B C} [Data A] [Data B] [Data C] {p : ∀ i, A i → Proc (X i) (Y i) (B i)}
    {k : ∀ i, A i → B i → Proc (X i) (Y i) (C i)} (h : Programmable p)
    (next : Programmable fun i (r : A i × B i) => k i r.1 r.2) : Programmable fun i a => p i a >>= k i a
  | protected ite {A B} [Data A] [Data B] {P : ∀ i, A i → Prop} {dec : ∀ i a, Decidable (P i a)}
    {p p' : ∀ i, A i → Proc (X i) (Y i) (B i)} (h : Elementary fun i a => decide (P i a)) (yes : Programmable p)
    (no : Programmable p') : Programmable fun i a => if P i a then p i a else p' i a
  | loop {A B} [Data A] [Data B] {test : ∀ i, A i → B i → Bool} {body : ∀ i, A i → B i → Proc (X i) (Y i) (B i)}
    {credit : ∀ i, A i → ℕ} {start : ∀ i, A i → B i} (ht : Elementary fun i (r : A i × B i) => test i r.1 r.2)
    (hb : Programmable fun i (r : A i × B i) => body i r.1 r.2) (hc : Elementary credit) (hs : Elementary start) :
    Programmable fun i a => .loop (test i a) (body i a) (credit i a) (start i a)

variable {X Y X' Y' A B M : ι → Type} [Data X] [Data Y] [Data X'] [Data Y'] [Data A] [Data B] [Data M]

/-! ## Optional values -/

/-- A value that a program can write down, to fill an empty place. -/
class Blank (A : ι → Type) [Data A] where
  blank : ∀ i, A i
  elementary : Elementary fun i (_ : Unit) => blank i

open Blank (blank)

theorem Elementary.blank [Blank B] : Elementary fun i (_ : A i) => (blank i : B i) := Blank.elementary.comp (.const ())

instance : Blank fun _ : ι => ℕ := ⟨_, .nat 0⟩
instance : Blank fun i : ι => G i := ⟨_, .zero⟩
instance {α : Type} [Choice α] [Inhabited α] : Blank fun _ : ι => α := ⟨_, .const default⟩
instance [Blank A] [Blank B] : Blank fun i => A i × B i := ⟨_, .pair .blank .blank⟩

instance Data.option [Blank A] : Data fun i => Option (A i) := via fun i o => (o.isSome, o.getD (blank i))

namespace Elementary
variable [Blank B] {f : ∀ i, A i → B i} {o : ∀ i, A i → Option (B i)}

protected theorem none : Elementary fun i (_ : A i) => (none : Option (B i)) :=
  encode (fun i (o : Option (B i)) => (o.isSome, o.getD (Blank.blank i))) (pair (const false) blank)

protected theorem some (h : Elementary f) : Elementary fun i a => some (f i a) :=
  encode (fun i (o : Option (B i)) => (o.isSome, o.getD (Blank.blank i))) (pair (const true) h)

theorem isSome (h : Elementary o) : Elementary fun i a => (o i a).isSome :=
  (decode (fun i (o : Option (B i)) => (o.isSome, o.getD (Blank.blank i))) h).fst

theorem getD (h : Elementary o) (hf : Elementary f) : Elementary fun i a => (o i a).getD (f i a) :=
  (Elementary.ite (dec := fun _ _ => instDecidableEqBool _ _) (h.isSome.same (const true))
    (decode (fun i (o : Option (B i)) => (o.isSome, o.getD (Blank.blank i))) h).snd hf).congr fun i a => by cases o i a <;> rfl

end Elementary

open Lean Meta Elab Tactic in
/-- Apply `Elementary.pair` if the function is written as a pair. Every value of a product type is one up to eta. -/
elab "split_pair" : tactic => withMainContext do
  let .app _ f := (← getMainTarget).consumeMData | failure
  forallBoundedTelescope (← inferType f) (some 2) fun xs _ => do guard ((← whnfCore (f.beta xs)).isAppOf ``Prod.mk)
  evalTactic (← `(tactic| apply Elementary.pair))

/-- Prove a goal `Elementary f`, `Drawable f` or `Programmable f` by following the syntax of `f`. Extra rules go in
brackets. -/
syntax "program" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| program) => `(tactic| program [])
  | `(tactic| program [$rules,*]) => do
    let rules := rules.getElems
    `(tactic| repeat' with_reducible first
      | apply Elementary.id | apply Elementary.fst | apply Elementary.snd | assumption
      $[| apply $rules]*
      | apply Elementary.const | apply Elementary.nat | apply Elementary.zero | apply Elementary.blank
      | apply Drawable.ite | apply Drawable.map | apply Drawable.bind | apply Drawable.element | apply Drawable.rational
      | apply Elementary.pure
      | apply Programmable.pure | apply Programmable.sample | apply Programmable.query | apply Programmable.bind
      | apply Programmable.ite | apply Programmable.loop
      | apply Elementary.ite | apply Elementary.not | apply Elementary.and | apply Elementary.or
      | apply Elementary.same | apply Elementary.sameElement | apply Elementary.lt
      | apply Elementary.add | apply Elementary.neg | apply Elementary.card | apply Elementary.log
      | apply Elementary.add_const | apply Elementary.sub | apply Elementary.div
      | apply Elementary.none | apply Elementary.some | apply Elementary.isSome | apply Elementary.getD
      | apply Elementary.writeNumber | apply Elementary.writeElement | apply Elementary.writeKey
      | apply Elementary.newByNumber | apply Elementary.newByElement | apply Elementary.newByKey
      | split_pair)

/-! ## Subroutines -/

namespace Proc
variable {X Y X' Y' α β σ : Type} (sub : σ → X → Proc X' Y' (Y × σ))

private theorem handle_bind (p : Proc X Y α) (f : α → Proc X Y β) (s : σ) :
    (p >>= f).handle sub s = p.handle sub s >>= fun r => (f r.1).handle sub r.2 := by
  induction p generalizing s <;> simp [handle, *]

private theorem handle_loop (test : α → Bool) (body : α → Proc X Y α) (c : ℕ) (a : α) (s : σ) :
    (loop test body c a).handle sub s =
      loop (fun r => test r.1) (fun r => (body r.1).handle sub r.2) c (a, s) >>= fun r => pure ((r.1, r.2.1), r.2.2) := by
  induction c generalizing a s with
  | zero => rfl
  | succ c ih =>
    rw [loop_succ, loop_succ]
    split_ifs
    · simp only [handle, handle_bind, ih, tick_bind, bind_assoc]
    · rfl

private theorem rename_eq_handle (p : Proc X Y α) (f : X → X') :
    p.rename f = p.handle (fun _ x => query (f x) >>= fun y => pure (y, ())) () >>= fun r => pure r.1 := by
  induction p with
  | ret a => rfl
  | tick next ih => exact congrArg tick ih
  | ask x next ih => exact congrArg (ask _) (funext ih)
  | draw μ next ih => exact congrArg (draw μ) (funext ih)

end Proc

namespace Programmable
variable {p : ∀ i, A i → Proc (X i) (Y i) (B i)}

theorem congr {p' : ∀ i, A i → Proc (X i) (Y i) (B i)} (h : Programmable p) (same : ∀ i a, p' i a = p i a) :
    Programmable p' := by
  rwa [funext₂ same]

/-- Queries can be answered by a subroutine with a memory of its own. -/
theorem handle (h : Programmable p) {sub : ∀ i, M i → X i → Proc (X' i) (Y' i) (Y i × M i)}
    (hsub : Programmable fun i (r : M i × X i) => sub i r.1 r.2) :
    Programmable fun i (r : A i × M i) => (p i r.1).handle (sub i) r.2 := by
  induction h with
  | pure h => exact .pure ((h.comp Elementary.id.fst).pair Elementary.id.snd)
  | @sample A _ _ _ _ h =>
    exact (sample (h.comp Elementary.id.fst)).bind (k := fun i (r : A i × M i) b => pure (b, r.2)) (by program)
  | query h => exact (hsub.comp (Elementary.id.snd.pair (h.comp Elementary.id.fst))).bind (.pure Elementary.id.snd)
  | comp _ hf ih => exact ih.comp ((hf.comp Elementary.id.fst).pair Elementary.id.snd)
  | @bind A B _ _ _ _ _ _ _ _ first next =>
    simp only [Proc.handle_bind]
    exact first.bind (next.comp (f := fun i (r : (A i × M i) × B i × M i) => ((r.1.1, r.2.1), r.2.2)) (by program))
  | ite h _ _ yes no =>
    simp only [apply_ite (Proc.handle _), ite_apply]
    exact .ite (h.comp Elementary.id.fst) yes no
  | @loop A B _ _ _ _ _ _ ht _ hc hs body =>
    simp only [Proc.handle_loop]
    refine .bind (.loop ?_ ?_ (hc.comp Elementary.id.fst) ((hs.comp Elementary.id.fst).pair Elementary.id.snd)) (by program)
    · exact ht.comp (f := fun i (r : (A i × M i) × B i × M i) => (r.1.1, r.2.1)) (by program)
    · exact body.comp (f := fun i (r : (A i × M i) × B i × M i) => ((r.1.1, r.2.1), r.2.2)) (by program)

theorem rename (h : Programmable p) {f : ∀ i, X i → X' i} (hf : Elementary f) :
    Programmable fun i a => (p i a).rename (f i) := by
  simp only [Proc.rename_eq_handle]
  exact .bind ((h.handle (sub := fun i _ x => .query (f i x) >>= fun y => pure (y, ())) (by program [hf.comp])).comp
    (Elementary.id.pair (.const ()))) (by program)

/-! ## The program -/

theorem exists_program (h : Programmable p) : ∃ code : Program (shape X) (shape Y) (shape A) (shape B), ∀ i a,
    Proc.Mirrors (write i) (write i) (write i) (code.toProc (G i) (K i) (write i a)) (p i a) := by
  have compute {A B : ι → Type} [Data A] [Data B] {f : ∀ i, A i → B i} (h : Elementary f) :
      ∃ code : Program (shape X) (shape Y) (shape A) (shape B), ∀ i a,
        Proc.Mirrors (write (A := X) i) (write (A := Y) i) (write i) (code.toProc (G i) (K i) (write i a)) (pure (f i a)) :=
    (h.pure.program _ _).imp fun _ h i a σ _ O' clock _ φ => h i a σ O' clock φ
  -- To run a program and keep its argument.
  have keep {s t : Shape} (code : Program (shape X) (shape Y) s t) (i : ι) (a) {σ} (O : Proc.Oracle _ _ σ) (clock φ) :
      ((Program.both (.operation .copy) code).toProc (G i) (K i) a).mean O clock φ =
        (code.toProc (G i) (K i) a).mean O clock fun b => φ (a, b) := Proc.mean_bind (code.toProc _ _ a) _
  induction h with
  | pure h => exact compute h
  | sample h => exact (h.program _ _).imp fun _ h i a σ _ O' clock _ φ => h i a σ O' clock φ
  | query h =>
    obtain ⟨code, h⟩ := compute h
    exact ⟨code.andThen .query, fun i a => (h i a).bind (f := .query) fun x _ _ _ _ same φ => same x φ⟩
  | comp _ hf ih =>
    obtain ⟨code, h⟩ := compute hf
    obtain ⟨code', h'⟩ := ih
    exact ⟨code.andThen code', fun i a => (h i a).bind (h' i)⟩
  | bind _ _ first next =>
    obtain ⟨code, h⟩ := first
    obtain ⟨code', h'⟩ := next
    exact ⟨.andThen (.both (.operation .copy) code) code', fun i a => .bind (w := fun b => (write i a, write i b))
      (fun σ O O' clock same φ => (keep ..).trans (h i a σ O O' clock same _)) fun b => h' i (a, b)⟩
  | @ite _ _ _ _ P _ p p' h _ _ yes no =>
    obtain ⟨test, h⟩ := compute h
    obtain ⟨code, yes⟩ := yes
    obtain ⟨code', no⟩ := no
    refine ⟨.switch test fun b => cond b code code', fun i a => ?_⟩
    dsimp only
    rw [← Bool.cond_decide]
    exact (h i a).bind (f := fun b => cond b (p i a) (p' i a)) (Bool.rec (no i a) (yes i a))
  | @loop A B _ _ test body _ _ ht _ hc hs ih =>
    obtain ⟨setUp, h⟩ := compute (hc.pair (Elementary.id.pair hs))
    obtain ⟨check, ht⟩ := compute ht
    obtain ⟨pass, hb⟩ := ih
    obtain ⟨tidy, last⟩ := compute (f := fun i (r : ℕ × A i × B i) => (r.1, r.2.2)) (by program)
    refine ⟨setUp.andThen (.andThen (.loop check (.both (.operation .first) pass)) tidy), fun i a =>
      (h i a).bind (f := fun r => .loop (test i r.2.1) (body i r.2.1) r.1 r.2.2) fun ⟨c, a, b⟩ => ?_⟩
    rw [← bind_pure (Proc.loop ..)]
    refine (Proc.Mirrors.loop (w := fun b => (write i a, write i b)) (fun b => ht i (a, b)) (fun b => ?_) c b).bind
      fun r => last i (r.1, a, r.2)
    exact fun σ O O' clock same φ => (Proc.mean_bind (pass.toProc _ _ _) _).trans (hb i (a, b) σ O O' clock same _)

end Programmable

/-- A family of programmable procedures is one simulator program. Where queries and answers are tuples of words and
alternatives, `write` is the identity on them, and the conclusion is `SimulatorProgram.Implements`. -/
theorem Procedure.exists_program {Q R : ι → Type} [Data Q] [Data R] (P : ∀ i, Procedure (X i) (Y i) (Q i) (R i) (M i))
    (start : Elementary fun i (_ : Unit) => (P i).start) (answer : Programmable fun i (r : M i × Q i) => (P i).answer r.1 r.2) :
    ∃ S : SimulatorProgram (shape X) (shape Y) (shape Q) (shape R), ∀ i, ∃ store : M i → S.memory.Value (G i) (K i),
      Proc.Mirrors (write (A := X) i) (write (A := Y) i) store (S.start.toProc (G i) (K i) ()) (pure (P i).start) ∧
      ∀ m a, Proc.Mirrors (write i) (write i) (Prod.map (write i) store) (S.answer.toProc (G i) (K i) (store m, write i a))
        ((P i).answer m a) := by
  obtain ⟨first, h⟩ := (Programmable.pure (X := X) (Y := Y) start).exists_program
  obtain ⟨next, h'⟩ := answer.exists_program
  exact ⟨⟨shape M, first, next⟩, fun i => ⟨write i, h i (), fun m a => h' i (m, a)⟩⟩

/-- The family of all finite groups, without keys. Unlike Mathlib's `FiniteAddGrp`, a member carries the `Fintype` instance
with which the program is run. -/
structure FiniteGroup : Type 1 where
  G : Type
  [addGroup : AddGroup G]
  [fintype : Fintype G]

instance : Family FiniteGroup := @Family.mk _ (·.G) (fun _ => Unit) (·.addGroup) (·.fintype)

end SumOfPermutations
