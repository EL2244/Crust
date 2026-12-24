import SymmetricActions.Objects
import SymmetricActions.Outline
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.PublicKey.Transcripts
import Shared.Cryptography.Sampling

/-! # The running time of two parties

`Timed` says in the calculus of polynomial time what `RunIn` says about Turing machines, for any type of messages. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X M : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (M a)]
  {P : ∀ a, Parties (X a) (M a)}

/-- All that the parties might do next. -/
def Parties.moves {X M : Type} (P : Parties X M) (x : X) (r : Str P.coins) (t : List M) : M × M × F2 × F2 :=
  (P.sayA x r t, P.sayB x r t, P.keyA x r t, P.keyB x r t)

/-- One session: all the messages, Alice's key and Bob's key. -/
def Parties.play {X M : Type} (P : Parties X M) (x : X) : Law ((Fin P.messages → M) × F2 × F2) := (P.on x).outcome

/-- Given the code `e a`, the parties `P a` run in polynomial time. -/
structure Timed {α : Type} (e : α → Tree) {X M : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (M a)]
    (P : ∀ a, Parties (X a) (M a)) : Prop where
  coins : PTime e fun a => (P a).coins
  messages : PTime e fun a => (P a).messages
  short : Bounded e M
  moves : PTime (ext e fun a => X a × Str (P a).coins × List (M a)) fun p => (P p.1).moves p.2.1 p.2.2.1 p.2.2.2

namespace Timed
attribute [ptime] coins messages

theorem pull (h : Timed e P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Timed e' fun a => P (φ a) :=
  ⟨h.coins.pull φ hφ, h.messages.pull φ hφ, h.short.pull φ hφ,
    h.moves.pull _ (hφ.ext_map fun a => X a × Str (P a).coins × List (M a))⟩

section
variable {x : ∀ a, X a} {r : ∀ a, Str (P a).coins} {t : ∀ a, List (M a)} (h : Timed e P) (hx : PTime e x) (hr : PTime e r)
  (ht : PTime e t)
include h hx hr ht

theorem call : PTime e fun a => (P a).moves (x a) (r a) (t a) :=
  h.moves.pull (fun a => ⟨a, x a, r a, t a⟩) (hx.pair (hr.pair ht)).ptree_ext

@[ptime] theorem sayA : PTime e fun a => (P a).sayA (x a) (r a) (t a) := (h.call hx hr ht).fst
@[ptime] theorem sayB : PTime e fun a => (P a).sayB (x a) (r a) (t a) := (h.call hx hr ht).snd.fst
@[ptime] theorem keyA : PTime e fun a => (P a).keyA (x a) (r a) (t a) := (h.call hx hr ht).snd.snd.fst
@[ptime] theorem keyB : PTime e fun a => (P a).keyB (x a) (r a) (t a) := (h.call hx hr ht).snd.snd.snd

end

variable {x : ∀ a, X a} {r r' : ∀ a, Str (P a).coins}

@[ptime] theorem history {i : α → ℕ} (h : Timed e P) (hx : PTime e x) (hr : PTime e r) (hr' : PTime e r') (hi : PTime e i) :
    PTime e fun a => ((P a).on (x a)).history (r a) (r' a) (i a) :=
  let ⟨_, hb, le⟩ := h.short.list hi.pbound
  .recurrence_of_small (σ := fun a => ((P a).on (x a)).history (r a) (r' a))
    (f := fun a _ t => t ++ [if t.length % 2 = 0 then (P a).sayA (x a) (r a) t else (P a).sayB (x a) (r' a) t])
    (fun _ _ _ => rfl) hi .nil (by ptime) hb fun a j hj => le a ⟨_, (Protocol.history_length ..).trans_le hj⟩

/-- A whole session can be played out in polynomial time. -/
@[ptime] theorem play (h : Timed e P) (hx : PTime e x) : PSample e fun a => (P a).play (x a) := by
  have coins := PSample.unif (.cube h.coins)
  refine coins.bind ((coins.pull _ ptree_ext).map ?_)
  unfold Protocol.view Protocol.transcript Protocol.next
  dsimp only
  ptime

theorem runIn {X : ℕ → Type} [∀ n, Coded (X n)] {d m : ℕ → ℕ} {P : ∀ n, Parties (X n) (Str (m n))} (h : Timed (clock d) P)
    (hd : PTime enc d) (hm : PTime (clock d) m) : Parties.RunIn (fun n => n ^ d n) P := by
  have moves : PTime (ext (clock d) fun n => X n × Str (P n).coins × List (Str (m n))) fun p =>
      (List.ofFn ((P p.1).sayA p.2.1 p.2.2.1 p.2.2.2), List.ofFn ((P p.1).sayB p.2.1 p.2.2.1 p.2.2.2),
        ((P p.1).moves p.2.1 p.2.2.1 p.2.2.2).2.2) :=
    .pair (.ofFn hm.weaken h.moves.fst.unlam) (.pair (.ofFn hm.weaken h.moves.snd.fst.unlam) h.moves.snd.snd)
  exact ⟨(polyTimeIn_pow_iff .self hd).2 (h.coins.pair (h.messages.pair hm)),
    (polyTimeIn_pow_iff PTime.self.sigmaFst (hd.pull Sigma.fst PTree.self.fst)).2
      (moves.pull id ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))⟩

end Timed

theorem Action.IsEfficient.pbound_length {A : Action} {n : α → ℕ} (hA : A.IsEfficient) (hn : PTime e n) :
    PBound e fun a => A.length (n a) :=
  hA.short.elim fun c le => ((hn.pbound.pow c).add (.const c)).of_le fun _ => le _

theorem Action.IsEfficient.bounded {A : Action} {n : α → ℕ} (hA : A.IsEfficient) (hn : PTime e n) :
    Bounded e fun a => A.Object (n a) :=
  let ⟨_, hb, le⟩ := (PSpace.cube (PTime.self (α := ℕ))).bounded
  ⟨_, hb.pull_of_size (fun a => A.length (n a)) (hA.pbound_length hn).size_enc_nat, fun _ x => le _ x.1⟩

/-- Black-box parties are efficient when the action is. -/
theorem BlackBoxParties.RunIn.timed {A : Action} {d : ℕ → ℕ} {P : ∀ n, BlackBoxParties n} (h : RunIn (fun n => n ^ d n) P)
    (hA : A.IsEfficient) : Timed (clock d) fun n => (P n).acting (A.Object n) := by
  have hn : PTime (clock d) fun n => n := PTree.self.fst
  have hT : PTime (clock d) fun n => n ^ d n := PTree.self.snd
  have format := h.format.ptime hn hT.pbound
  have objects : PTime (clock d) fun n => (P n).objects := format.snd.snd.snd
  refine ⟨format.fst, format.snd.fst,
    (PSpace.cube format.snd.snd.fst).bounded.prod (.pi (.fin objects) (hA.bounded hn.weaken)), ?_⟩
  classical
  have moves {α : Type} {e : α → Tree} {n : α → ℕ} {x : ∀ a, A.Object (n a)} {r : ∀ a, Str (P (n a)).coins}
      {t : ∀ a, List (Str (P (n a)).bits × (Fin (P (n a)).objects → A.Object (n a)))} (base : PTree e fun a => clock d (n a))
      (hx : PTime e x) (hr : PTime e r) (ht : PTime e t) : PTime e fun a => ((P (n a)).acting _).moves (x a) (r a) (t a) := by
    have hn := hn.pull n base
    have objects := objects.pull n base
    have call {answers : α → List Bool} (ha : PTime e answers) := h.moves.ptime (e := e)
      (x := fun a => ⟨n a, r a, (t a).map fun m => m.1, answers a⟩) (by ptime) (hT.pull n base).pbound
    have following (make : ∀ a, Recipe (n a) (P (n a)).objects → A.Object (n a))
        (hmake : PTime (ext e fun a => Recipe (n a) (P (n a)).objects) fun p => make p.1 p.2) : PTime e fun a =>
          let bits := (t a).map Prod.fst
          let answers := ((P (n a)).ask (r a) bits).map fun recipe => decide (make a recipe = x a)
          let say := ((P (n a)).say (r a) bits answers).map id (make a ∘ ·)
          (say, say, (P (n a)).keyA (r a) bits answers, (P (n a)).keyB (r a) bits answers) := by
      have next := (call ((call .nil).fst.map (f := fun a recipe => decide (make a recipe = x a)) (.decide (.eq hmake hx.weaken)))).snd
      have all {recipes : ∀ a, Fin (P (n a)).objects → Recipe (n a) (P (n a)).objects} (h : PTime e recipes) :
          PTime e fun a i => make a (recipes a i) :=
        .lam (.fin objects) (hmake.pull (fun p : Σ a, Fin (P (n a)).objects => ⟨p.1, recipes p.1 p.2⟩) (ptree_ext.node h.unlam))
      have say := next.fst.fst.pair (all next.fst.snd)
      exact say.pair (say.pair next.snd)
    dsimp only [Parties.moves, acting] at following ⊢
    refine following _ (hA.ptime_smul hn.weaken (by ptime) ?_)
    refine PTime.congr (f := fun p : Σ a, Recipe (n a) (P (n a)).objects =>
      p.2.2.elim (x p.1) fun i => (t p.1).getLast?.elim (x p.1) fun latest => latest.2 i) (by ptime) fun p => ?_
    cases p.2.2 <;> cases (t p.1).getLast? <;> rfl
  exact moves ptree_ext PTime.var.fst PTime.var.snd.fst PTime.var.snd.snd

end SymmetricActions
