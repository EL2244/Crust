import SixRounds.Simulators.Cache
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.Efficient

/-!
# Algorithms with an oracle in polynomial time

`PQuery` extends the library's calculus of polynomial time to algorithms with an oracle. With the rules below, the tactic `ptime`
proves it for code that is built from queries, sequencing and branching. A loop needs a bound on the size of its state as well.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

universe u v
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y β γ ι : α → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (ι a)]

/-- Given the code `e a` and any stored answers, the next query or the output of `A a` can be computed in polynomial time. -/
def PQuery (e : α → Tree) {X Y β : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (β a)]
    (A : ∀ a, QueryAlg (X a) (Y a) (β a)) : Prop :=
  PTime (ext e fun a => List (X a × Y a)) fun p => replay p.2 (A p.1)

/-- An output that is computed from stored answers is the output for some oracle. -/
theorem exists_run_of_replay {X Y β : Type} [Nonempty Y] {τ : List (X × Y)} {A : QueryAlg X Y β} {b : β}
    (h : replay τ A = .inr b) : ∃ f, A.run f = b := by
  classical
  refine ⟨fun x => (τ.lookup x).getD (Classical.arbitrary Y), ?_⟩
  induction A with
  | ret a => exact Sum.inr.inj h
  | ask x k ih =>
    rw [replay] at h
    rw [QueryAlg.run_ask]
    revert h
    cases τ.lookup x with
    | none => simp
    | some y => exact ih y

namespace PQuery
variable {A B : ∀ a, QueryAlg (X a) (Y a) (β a)}

theorem congr (h : PQuery e A) (eq : ∀ a, B a = A a) : PQuery e B := (funext eq : B = A) ▸ h

/-- The parameters may be computed from other parameters. -/
theorem pull (h : PQuery e A) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PQuery e' fun a => A (φ a) :=
  PTime.pull h (fun p : Σ a, List (X (φ a) × Y (φ a)) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => List (X a × Y a))

/-- A computed value is substituted for the last variable. -/
theorem subst {A : ∀ a, ι a → QueryAlg (X a) (Y a) (β a)} {i : ∀ a, ι a} (h : PQuery (ext e ι) fun p => A p.1 p.2)
    (hi : PTime e i) : PQuery e fun a => A a (i a) := h.pull (fun a => ⟨a, i a⟩) hi.ptree_ext

/-- The definition, with the stored answers put before the last variable. -/
theorem swap {k : ∀ a, γ a → QueryAlg (X a) (Y a) (β a)} (h : PQuery (ext e γ) fun p => k p.1 p.2) :
    PTime (ext (ext e fun a => List (X a × Y a)) fun p => γ p.1) fun p => replay p.1.2 (k p.1.1 p.2) :=
  PTime.pull h (fun p : Σ p : Σ a, List (X a × Y a), γ p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap

@[ptime] theorem ret {b : ∀ a, β a} (h : PTime e b) : PQuery e fun a => (.ret (b a) : QueryAlg (X a) (Y a) (β a)) :=
  PTime.inr h.weaken

@[ptime] theorem bind {A : ∀ a, QueryAlg (X a) (Y a) (γ a)} {k : ∀ a, γ a → QueryAlg (X a) (Y a) (β a)} (hA : PQuery e A)
    (hk : PQuery (ext e γ) fun p => k p.1 p.2) : PQuery e fun a => (A a).bind (k a) :=
  (PTime.sumElim (f := fun _ => Sum.inl) (g := fun p c => replay p.2 (k p.1 c)) hA PTime.var.inl hk.swap).congr
    fun _ => replay_bind _ _ _

@[ptime] theorem query {x : ∀ a, X a} (h : PTime e x) : PQuery e fun a => (.query (x a) : QueryAlg (X a) (Y a) (Y a)) := by
  simp only [PQuery, QueryAlg.query, replay]
  ptime

@[ptime] theorem ask {x : ∀ a, X a} {k : ∀ a, Y a → QueryAlg (X a) (Y a) (β a)} (hx : PTime e x)
    (hk : PQuery (ext e Y) fun p => k p.1 p.2) : PQuery e fun a => .ask (x a) (k a) := (query hx).bind hk

@[ptime] theorem map {g : ∀ a, β a → γ a} (hA : PQuery e A) (hg : PTime (ext e β) fun p => g p.1 p.2) :
    PQuery e fun a => (A a).map (g a) := hA.bind (k := fun a b => .ret (g a b)) (ret hg)

@[ptime] theorem pure {b : ∀ a, β a} (h : PTime e b) : PQuery e fun a => (Pure.pure (b a) : QueryAlg (X a) (Y a) (β a)) :=
  ret h

@[ptime] theorem andThen {A : ∀ a, QueryAlg (X a) (Y a) (γ a)} {k : ∀ a, γ a → QueryAlg (X a) (Y a) (β a)} (hA : PQuery e A)
    (hk : PQuery (ext e γ) fun p => k p.1 p.2) : PQuery e fun a => A a >>= k a := hA.bind hk

@[ptime] theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hA : PQuery e A) (hB : PQuery e B) :
    PQuery e fun a => if c a then A a else B a :=
  (PTime.ite hc.weaken hA hB).congr fun _ => apply_ite _ _ _ _

theorem optionCases {f : ∀ a, Option (γ a) → QueryAlg (X a) (Y a) (β a)} {o : ∀ a, Option (γ a)} (ho : PTime e o)
    (hn : PQuery e fun a => f a none) (hs : PQuery (ext e γ) fun p => f p.1 (some p.2)) : PQuery e fun a => f a (o a) :=
  PTime.optionCases (f := fun (p : Σ a, List (X a × Y a)) o => replay p.2 (f p.1 o)) ho.weaken hn
    (swap (k := fun a c => f a (some c)) hs)

theorem sumCases {f : ∀ a, γ a ⊕ ι a → QueryAlg (X a) (Y a) (β a)} {s : ∀ a, γ a ⊕ ι a} (hs : PTime e s)
    (hl : PQuery (ext e γ) fun p => f p.1 (.inl p.2)) (hr : PQuery (ext e ι) fun p => f p.1 (.inr p.2)) :
    PQuery e fun a => f a (s a) :=
  PTime.sumCases (f := fun (p : Σ a, List (X a × Y a)) s => replay p.2 (f p.1 s)) hs.weaken
    (swap (k := fun a c => f a (.inl c)) hl) (swap (k := fun a c => f a (.inr c)) hr)

@[ptime] theorem optionElim {o : ∀ a, Option (γ a)} {k : ∀ a, γ a → QueryAlg (X a) (Y a) (β a)} (ho : PTime e o)
    (hA : PQuery e A) (hk : PQuery (ext e γ) fun p => k p.1 p.2) : PQuery e fun a => (o a).elim (A a) (k a) :=
  optionCases (f := fun a o => o.elim (A a) (k a)) ho hA hk

@[ptime] theorem sumElim {s : ∀ a, γ a ⊕ ι a} {k : ∀ a, γ a → QueryAlg (X a) (Y a) (β a)}
    {l : ∀ a, ι a → QueryAlg (X a) (Y a) (β a)} (hs : PTime e s) (hk : PQuery (ext e γ) fun p => k p.1 p.2)
    (hl : PQuery (ext e ι) fun p => l p.1 p.2) : PQuery e fun a => Sum.elim (k a) (l a) (s a) :=
  sumCases (f := fun a => Sum.elim (k a) (l a)) hs hk hl

/-- A loop takes polynomial time if its body does, and its state stays of polynomial size whatever the oracle is. -/
theorem recurrence [∀ a, Nonempty (Y a)] {A : ∀ a, ℕ → QueryAlg (X a) (Y a) (β a)}
    {body : ∀ a, ℕ → β a → QueryAlg (X a) (Y a) (β a)} {n b : α → ℕ}
    (h : ∀ a, ∀ i < n a, A a (i + 1) = (A a i).bind (body a i)) (hn : PTime e n) (start : PQuery e fun a => A a 0)
    (hbody : PQuery (ext (ext e fun _ => ℕ) fun p => β p.1) fun p => body p.1.1 p.1.2 p.2) (hX : Bounded e X)
    (hb : PBound e b) (small : ∀ a f, ∀ i ≤ n a, (enc ((A a i).run f)).size ≤ b a) : PQuery e fun a => A a (n a) := by
  obtain ⟨c, hc, short⟩ := hX
  refine PTime.recurrence_of_small (σ := fun (p : Σ a, List (X a × Y a)) i => replay p.2 (A p.1 i))
    (f := fun p i s => s.elim .inl fun s => replay p.2 (body p.1 i s)) (b := fun p => b p.1 + c p.1 + 4)
    (fun p i hi => by rw [h _ i hi, replay_bind]) hn.weaken start ?_ (((hb.add hc).add (.const 4)).pull _ ptree_ext)
    fun p i hi => ?_
  · unfold PQuery at hbody
    ptime
  · cases eq : replay p.2 (A p.1 i) with
    | inl x =>
      have := short p.1 x
      show 1 + (enc x).size + 1 ≤ _
      omega
    | inr s =>
      obtain ⟨f, rfl⟩ := exists_run_of_replay eq
      have := small p.1 f i hi
      show 3 + (enc ((A p.1 i).run f)).size + 1 ≤ _
      omega

end PQuery

end SixRounds
