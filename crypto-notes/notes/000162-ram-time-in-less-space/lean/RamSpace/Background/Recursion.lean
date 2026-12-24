import RamSpace.Background.Recursion.Stack

/-!
# Recursive procedures need only the space of their registers and their stack

The basic operations of a procedure may use as much scratch space as the whole computation has, since only one of them is
under way at any time. The procedure is translated into a flowchart (`Recursion.Flowcharts`), which an interpreter runs with
a stack of frames (`Recursion.Stack`).
-/

namespace RamSpace.Context

open Flowchart

/-- The procedures `p a` have one program text, whose basic operations are computed in space `O(Γ.space)` plus a constant
times the size of the registers and of the variables in scope. -/
inductive Uniform : ∀ {α : Type} (_ : Context α) {G C β : α → Type}
    [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)], (∀ a, Proc (G a) (C a) (β a)) → Prop
  | read {α} {Γ : Context α} {G C β : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]
      {f : ∀ a, G a → β a} : ((Γ.ext G).Computes fun q => f q.1 q.2) → Uniform Γ (C := C) fun a => .read (f a)
  | update {α} {Γ : Context α} {G C : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)]
      {f : ∀ a, G a → G a} : ((Γ.ext G).Computes fun q => f q.1 q.2) → Uniform Γ (C := C) fun a => .update (f a)
  | call {α} {Γ : Context α} {G C : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)]
      {c : ∀ a, C a} : Γ.Computes c → Uniform Γ (G := G) fun a => .call (c a)
  | bind {α} {Γ : Context α} {G C β γ : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]
      [∀ a, Numbered (γ a)] {p : ∀ a, Proc (G a) (C a) (β a)} {k : ∀ a, β a → Proc (G a) (C a) (γ a)} :
      Uniform Γ p → (Uniform (Γ.ext β) fun q => k q.1 q.2) → Uniform Γ fun a => (p a).bind (k a)
  | fold {α} {Γ : Context α} {G C β : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]
      {n : α → ℕ} {start : ∀ a, β a} {step : ∀ a, Fin (n a) → β a → Proc (G a) (C a) (β a)} :
      Γ.Computes n → Γ.Computes start →
      (Uniform ((Γ.ext fun a => Fin (n a)).ext fun q => β q.1) fun q => step q.1.1 q.1.2 q.2) →
      Uniform Γ fun a => .fold (n a) (start a) (step a)
  | ite {α} {Γ : Context α} {G C β : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]
      {t : α → Prop} [∀ a, Decidable (t a)] {p q : ∀ a, Proc (G a) (C a) (β a)} :
      Γ.Decides t → Uniform Γ p → Uniform Γ q → Uniform Γ fun a => if t a then p a else q a

attribute [space_rule] Uniform.read Uniform.update Uniform.call Uniform.bind Uniform.fold Uniform.ite

variable {α : Type} {Γ : Context α} {G C β : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]

theorem Uniform.pull {p : ∀ a, Proc (G a) (C a) (β a)} (h : Γ.Uniform p) {α' : Type} {Δ : Context α'} {φ : α' → α}
    (e : Δ.Extends Γ φ) : Δ.Uniform fun a => p (φ a) := by
  induction h generalizing α' with
  | read h => exact .read (h.pull (e.lift _))
  | update h => exact .update (h.pull (e.lift _))
  | call h => exact .call (h.pull e)
  | bind _ _ first second => exact .bind (first e) (second (e.lift _))
  | fold hn start _ step => exact .fold (hn.pull e) (start.pull e) (step ((e.lift _).lift _))
  | ite test _ _ yes no => exact .ite (test.pull e) (yes e) (no e)

@[space_rule] theorem Uniform.forEach [∀ a, Counted (β a)] {p : ∀ a, β a → Proc (G a) (C a) Unit} (small : Γ.Small β)
    (h : (Γ.ext β).Uniform fun q => p q.1 q.2) : Γ.Uniform fun a => .forEach (p a) :=
  .fold (step := fun a i _ => p a (nth i)) small (.const ())
    (h.pull ((Extends.refl.weaken (δ := fun a => Fin (count (β a)))).ext (β := β) (.nth .var)).weaken)

/-- A procedure has a flowchart whose steps are computed. -/
theorem Uniform.exists_flowchart {p : ∀ a, Proc (G a) (C a) (β a)} (h : Γ.Uniform p) :
    ∃ P : ∀ a, Flowchart (G a) (C a) (β a), Γ.Follows P ∧ ∀ a, (P a).Implements (p a) := by
  induction h with
  | read h => exact ⟨_, .read h, fun _ => implements_read _⟩
  | update h => exact ⟨_, .once h .none, fun _ => implements_update _⟩
  | call h => exact ⟨_, .once (f := fun _ g => g) .var h.some, fun _ => implements_call _⟩
  | bind _ _ first second =>
    obtain ⟨P, hP, first⟩ := first
    obtain ⟨Q, hQ, second⟩ := second
    exact ⟨_, hP.join (Q := fun a b => Q ⟨a, b⟩) (W := fun _ => .bind) hQ (fun _ b => show size b ≤ 2 * size b + 1 by omega)
      .none (.sumInr .var) (.sumInl .var), fun a => (first a).bind fun b => second ⟨a, b⟩⟩
  | @fold _ _ _ _ β _ _ _ n start _ hn hstart _ step =>
    obtain ⟨Q, hQ, step⟩ := step
    refine ⟨fun a => .join (.read fun _ => start a) (fun x => Q ⟨⟨a, x.1⟩, x.2⟩) (.fold (n a)),
      .join (.read hstart.weaken) ?_ (fun a x => ?_) .none ?_ ?_, fun a => .fold _ fun i b => step ⟨⟨a, i⟩, b⟩⟩
    · exact hQ.pull (((Extends.refl.weaken (δ := fun a => Fin (n a) × β a)).ext (β := fun a => Fin (n a)) (.fst .var)).ext
        (β := fun q => β q.1) (.snd .var))
    · have : size x.1 ≤ size (n a) := Nat.size_le_size x.1.2.le
      exact (size_pair_le x.1 x.2).trans (show _ ≤ 2 * (size (n a) + size x.2) + 1 by omega)
    all_goals dsimp only [Wiring.fold]; space
  | @ite _ _ _ _ _ _ _ _ t _ _ _ test _ _ yes no =>
    obtain ⟨P, hP, yes⟩ := yes
    obtain ⟨Q, hQ, no⟩ := no
    exact ⟨_, hP.join (Q := fun a _ => Q a) (W := fun a => .ite (t a)) hQ.weaken (fun _ _ => Nat.zero_le _)
      (.ite test .none (.const _)) (.sumInl .var) (.sumInl .var), fun a => .ite _ (yes a) (no a)⟩

/-- **The space of a recursion.** If the stack `s` of a run and the size `m` of the registers fit, its result is computed. -/
theorem Computes.of_runs {body : ∀ a, C a → Proc (G a) (C a) Unit} {p : ∀ a, Proc (G a) (C a) (β a)} {g g' : ∀ a, G a}
    {r : ∀ a, β a} {s m : α → ℕ} (runs : ∀ a, Proc.Runs (body a) (p a) (g a) (r a) (g' a) (s a)) (hs : Γ.Fits s)
    (room : Γ.Fits m) (small : ∀ a (g : G a), size g ≤ m a) (hg : Γ.Computes g) (hp : Γ.Uniform p)
    (hbody : (Γ.ext C).Uniform fun q => body q.1 q.2) : Γ.Computes r := by
  obtain ⟨P, hP, main⟩ := hp.exists_flowchart
  obtain ⟨Q, hQ, routine⟩ := hbody.exists_flowchart
  have both : Γ.Follows fun a => (P a).join (fun c => Q ⟨a, c⟩) .main := by
    refine hP.join (Q := fun a c => Q ⟨a, c⟩) hQ (fun _ c => show size c ≤ 2 * size c + 1 by omega) ?_ ?_ ?_
    all_goals dsimp only [Wiring.main]; space
  suffices result : Γ.Computes fun a => some (r a) from (result.num.sub (.const 1)).of_num fun _ => rfl
  refine both.computes (enter := fun a c => .inr ⟨c, (Q ⟨a, c⟩).start⟩) (body := body) (g' := g')
    ?_ (fun a c _ _ _ run => ⟨none, ?_⟩) (fun a => ?_) hs room small hg
  · exact Follows.enter (X := C) (δ := fun _ => Unit) (Q := fun a c => Q ⟨a, c⟩) hQ fun a => (P a).Frame
  · exact Ends.right (P := P a) (Q := fun c : C a => Q ⟨a, c⟩) (W := .main) (x := c) (routine ⟨a, c⟩ run) le_rfl ⟨rfl, rfl⟩
  · exact (main a (runs a)).left ⟨rfl, rfl⟩

end RamSpace.Context
