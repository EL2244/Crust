import SymmetricActions.Protocol.FirstGadget
import SymmetricActions.Protocol.Amplify
import SymmetricActions.Protocol.Conversation

/-! # The protocol (Constructions 13.1 and 15.1)

The parties have a list of programs, and make `N + 1` runs of each in parallel. Unlike the paper, they also run the programs whose
conclusions are true, and then ignore them. So the cards that they send do not depend on which programs are active. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity
set_option synthInstance.maxSize 2000

variable {n m : ℕ} {I J X Y : Type} [MulAction (Perm (Fin n)) X] [MulAction (Perm (Fin n)) Y]
  [Fintype I] [DecidableEq I] [Coded I]

theorem Gadget.relay_mapCards (G : Gadget n I) {φ : X → Y} (smul : ∀ (g : Perm (Fin n)) x, φ (g • x) = g • φ x) (x : X)
    (deck : Deck n I X) (β : RequestCoins n I) : G.relay (φ x) (mapCards φ deck) β = mapCards φ (G.relay x deck β) := by
  funext k
  simp only [relay, lay, mapCards]
  cases ((G.wire k.1.1.1).slot k.1.2.1 k.2).1 <;> simp [shuffle_def, Line.refresh, face, mapCards, smul]

namespace Program
variable (P : Program n I m) (x : X) (st : Strategy m)

/-- Bob's request in gadget `i`, after Alice's latest reply. -/
def ask (β : Fin (m + 1) → RequestCoins n I) (i : Fin (m + 1)) (reply : Pairs n I X) : Pairs n I X :=
  st.elim ((P.gadget i).request x (upTo m i) (β i)) fun s =>
    if s.2.1 = 0 then (P.gadget i).request x (if i = s.1.succ then s.2.2 else upTo s.1 i) (β i)
    else if i = s.1.succ then (P.gadget i).relay x ((P.gadget s.1.castSucc).hold (β s.1.castSucc) reply) (β i)
    else (P.gadget i).request x (upTo s.1 i) (β i)

theorem ask_mapCards {φ : X → Y} (smul : ∀ (g : Perm (Fin n)) x, φ (g • x) = g • φ x) (β i) (reply : Pairs n I X) :
    P.ask (φ x) st β i (mapCards φ reply) = mapCards φ (P.ask x st β i reply) := by
  cases st <;> simp only [ask, Option.elim, apply_ite (mapCards φ), Gadget.request, ← Gadget.relay_mapCards _ smul] <;> rfl

theorem ask_run (a : F2) (ω : GadgetCoins n I m) (i : Fin (m + 1)) {reply : Pairs n I X}
    (h : ∀ j : Fin m, i = j.succ → reply = (P.run x a st ω j.castSucc).2) :
    P.ask x st (fun i => (ω i).1) i reply = (P.run x a st ω i).1 := by
  rcases st with _ | ⟨j, relays, u⟩
  · rfl
  by_cases dealt : relays = 0
  · simp [ask, run, dealt, Program.dealt, Function.update_apply]
  by_cases here : i = j.succ
  · simp [h j here, ask, run, dealt, here, relayed, held, Fin.castSucc_lt_succ.ne, Program.dealt, upTo]
  · simp [ask, run, dealt, here, relayed, Program.dealt]

theorem reply_run (a : F2) (ω : GadgetCoins n I m) (i : Fin (m + 1)) :
    (P.gadget i).reply a (P.run x a st ω i).1 (ω i).2 = (P.run x a st ω i).2 := by
  rcases st with _ | ⟨j, relays, u⟩
  · rfl
  by_cases dealt : relays = 0
  · simp [run, dealt, Program.dealt]
  by_cases here : i = j.succ <;> simp [run, dealt, here, relayed, Program.dealt]

end Program

/-- For each run, Alice's secret and her coins for the gadgets. -/
abbrev AliceCoins (n : ℕ) (I : Type) (m : ℕ) (T : Type) : Type := T → F2 × (Fin (m + 1) → ReplyCoins n I)

/-- For each run, Bob's strategy and his coins for the gadgets. -/
abbrev BobCoins (n : ℕ) (I : Type) (m : ℕ) (T : Type) : Type := T → Strategy m × (Fin (m + 1) → RequestCoins n I)

/-- The same coins, sorted by runs. -/
def byRuns {T : Type} : AliceCoins n I m T × (J → F2) × BobCoins n I m T ≃ (J → F2) × (T → RunCoins n I m) where
  toFun p := (p.2.1, fun t => ((p.1 t).1, (p.2.2 t).1, fun i => ((p.2.2 t).2 i, (p.1 t).2 i)))
  invFun p := (fun t => ((p.2 t).1, fun i => ((p.2 t).2.2 i).2), p.1, fun t => ((p.2 t).2.1, fun i => ((p.2 t).2.2 i).1))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J] (P : J → Program n I m) (N : ℕ)

/-- **The parties.** Besides his coins for the runs, Bob draws a key for each program. -/
def parties : CardParties n m (AliceCoins n I m (J × Fin (N + 1))) ((J → F2) × BobCoins n I m (J × Fin (N + 1)))
    ((J × Fin (N + 1)) × Commitment n I × F2) (J × Fin (N + 1)) where
  claim t := (P t.1).conclusion
  request x b i cards o := (P o.1.1).ask x (b.2 o.1).1 (b.2 o.1).2 i (fun k => cards (o.1, k)) o.2
  reply a i cards o := ((P o.1.1).gadget i).reply (a o.1).1 (fun k => cards (o.1, k)) ((a o.1).2 i) o.2
  look b cards t := ((P t.1).gadget (Fin.last m)).hold ((b.2 t).2 (Fin.last m)) (fun k => cards (t, k)) ((P t.1).result, 0)
  announce b truth seen t := if truth t then 0 else b.1 t.1 + guess (b.2 t).1 (if seen t then 0 else 1)
  keyA a truth bits := sumOfKeys (fun j => !truth (j, 0)) fun j => majority fun i => bits (j, i) + (a (j, i)).1
  keyB b truth := sumOfKeys (fun j => !truth (j, 0)) b.1

theorem natural_parties : (parties P N).Natural := fun _ _ _ _ φ smul cards =>
  ⟨fun x _ i => funext fun o => congrFun ((P o.1.1).ask_mapCards x _ smul _ i fun k => cards (o.1, k)) o.2,
    fun _ _ => funext fun _ => Prod.ext (smul ..).symm rfl, fun _ => rfl⟩

open Classical in
/-- A program is active if its conclusion is false. -/
def active (x : X) (j : J) : Bool := !decide ((P j).conclusion.TrueIn (MulAction.stabilizer (Perm (Fin n)) x))

omit [Fintype I] [DecidableEq I] [Coded I] [Fintype J] in
theorem active_iff (x : X) (j : J) : active P x j ↔ ¬(P j).conclusion.TrueIn (MulAction.stabilizer (Perm (Fin n)) x) := by
  simp [active]

/-- The transcript of a run of the program `j`. -/
def runOf (x : X) (j : J) (o : RunCoins n I m) : Transcript n I m X := (P j).run x o.1 o.2.1 o.2.2

/-- Bob's guess in a run of an active program. -/
def guessOf (o : RunCoins n I m) : F2 := guess o.2.1 o.1

variable [DecidableEq J] [Coded J] {N}

/-- All the messages of a session. -/
abbrev View (n : ℕ) (I : Type) (m : ℕ) (T X : Type) [Fintype I] [Coded I] [Fintype T] [Coded T] : Type :=
  Fin (2 * m + 4) → Written n (T × Commitment n I × F2) T X

/-- The messages, given the transcript and Bob's last bit for every run. -/
def publish (x : X) (w : J × Fin (N + 1) → Transcript n I m X × F2) : View n I m (J × Fin (N + 1)) X := fun turn =>
  write (script x (fun i => (fun o => ((w o.1).1 i).1 o.2, fun o => ((w o.1).1 i).2 o.2))
    (fun t => if active P x t.1 then (w t).2 else 0) turn.1)

/-- The programs can be run and read. -/
structure Runnable (d : ℕ) : Prop where
  pos : 0 < n
  valid : ∀ j, (P j).Valid
  few : ∀ j, (freePoints (P j).conclusion).card ≤ d

/-- The keys of the programs, and the coins of all the runs. -/
abbrev SessionCoins (n : ℕ) (I : Type) (m : ℕ) (J : Type) (N : ℕ) : Type := (J → F2) × (J × Fin (N + 1) → RunCoins n I m)

/-- What Eve sees. -/
def viewOf (x : X) (p : SessionCoins n I m J N) : View n I m (J × Fin (N + 1)) X :=
  publish P x (session (runOf P x) guessOf ∅ p.1 p.2)

/-- Alice adds her secrets to Bob's bits, and takes the majority for each active program. -/
def aliceKey (x : X) (p : SessionCoins n I m J N) : F2 :=
  sumOfKeys (active P x) fun j => majority fun i => p.1 j + guessOf (p.2 (j, i)) + (p.2 (j, i)).1

/-- Bob adds up the keys of the active programs. -/
def bobKey (x : X) (p : SessionCoins n I m J N) : F2 := sumOfKeys (active P x) p.1

variable {P} {d r : ℕ} (runnable : Runnable P d)
  (draw : Cryptography.Str r → AliceCoins n I m (J × Fin (N + 1)) × (J → F2) × BobCoins n I m (J × Fin (N + 1)))

/-- The coins of a session, when each party gets its own from fair coins. -/
def drawn : Law (SessionCoins n I m J N) := ((law draw).prod (law draw)).map fun p => byRuns (p.1.1, p.2.2)

include runnable

/-- **A session, in closed form.** -/
theorem Runnable.outcome (x : X) (a b : Cryptography.Str r) :
    let protocol := (((parties P N).blackBox d draw).acting X).on x
    let p := byRuns ((draw a).1, (draw b).2)
    protocol.view a b = viewOf P x p ∧ protocol.keyA a (protocol.transcript a b) = aliceKey P x p ∧
      protocol.keyB b (protocol.transcript a b) = bobKey P x p := by
  intro protocol p
  let keys := p.1
  let ω := p.2
  let exchanges (i : Fin (m + 1)) := (fun o : (J × Fin (N + 1)) × _ => (runOf P x o.1.1 (ω o.1) i).1 o.2,
    fun o : (J × Fin (N + 1)) × _ => (runOf P x o.1.1 (ω o.1) i).2 o.2)
  have plays : (parties P N).Plays x (draw a).1 (draw b).2 exchanges :=
    ⟨fun i cards eq => funext fun o => congrFun ((P o.1.1).ask_run x _ (ω o.1).1 (ω o.1).2.2 i
        (reply := fun k => cards (o.1, k)) fun j here => by rw [eq j here]; rfl) o.2,
      fun i => funext fun o => congrFun ((P o.1.1).reply_run x _ (ω o.1).1 (ω o.1).2.2 i) o.2⟩
  have bits : (parties P N).announced x (draw b).2 exchanges =
      fun t => if active P x t.1 then keys t.1 + guessOf (ω t) else 0 := funext fun t => by
    have truth : (parties P N).truth x t = !active P x t.1 := (Bool.not_not _).symm
    change (if (parties P N).truth x t then 0 else keys t.1 + guess (ω t).2.1
      (if (parties P N).shows x (draw b).2 (exchanges (Fin.last m)).2 true t then 0 else 1)) = _
    rw [truth]
    cases isActive : active P x t.1
    · rfl
    refine congrArg (keys t.1 + ·) (?_ : guess (ω t).2.1 _ = guess (ω t).2.1 _)
    cases st : (ω t).2.1 with
    | some _ => rfl
    | none =>
      have last : (fun k => (exchanges (Fin.last m)).2 (t, k)) = ((P t.1).dealt x (ω t).1 (fun _ => 1) (ω t).2.2 (Fin.last m)).2 := by
        change ((P t.1).run x (ω t).1 (ω t).2.1 (ω t).2.2 (Fin.last m)).2 = _
        rw [st, Program.run, Option.elim_none, show upTo (m := m) m = fun _ => 1 from funext fun i => ite_eq_left i.is_le]
      have look : (parties P N).look (draw b).2 (exchanges (Fin.last m)).2 t =
          (P t.1).held x (ω t).1 (Fin.last m) (ω t).2.2 ((P t.1).result, 0) :=
        congrArg (((P t.1).gadget (Fin.last m)).hold ((ω t).2.2 (Fin.last m)).1 · ((P t.1).result, 0)) last
      have seen : (parties P N).shows x (draw b).2 (exchanges (Fin.last m)).2 true t ↔ (ω t).1 = 0 := by
        rw [← (runnable.valid t.1).alike_result_iff x _ ((active_iff P x _).1 isActive) (ω t).2.2, ← look]
        exact @decide_eq_true_iff _ (Classical.propDecidable _)
      exact (if_congr seen rfl rfl).trans ((by decide : ∀ a : F2, (if a = 0 then 0 else 1) = a) _)
  obtain ⟨view, keyA, keyB⟩ := (natural_parties P N).outcome runnable.pos (fun t => runnable.few t.1) draw x a b plays
  have same : (fun turn : Fin (2 * m + 4) => write (script x exchanges ((parties P N).announced x (draw b).2 exchanges) turn.1)) =
      viewOf P x p := by
    simp [bits, viewOf, publish, session, exchanges, funext_iff, keys, ω]
  replace keyA := keyA.trans (congrArg _ bits)
  refine ⟨view.trans same, keyA.trans (Finset.sum_congr rfl fun j _ => ?_), keyB⟩
  change (if active P x j then _ else _) = _
  by_cases h : active P x j <;> simp only [h, ite_true] <;> rfl

theorem Runnable.error_eq (x : X) :
    ((((parties P N).blackBox d draw).acting X).on x).error = (drawn draw).pr fun p => aliceKey P x p ≠ bobKey P x p :=
  Law.ex_congr _ fun a => Law.pr_congr _ fun b =>
    (congrArg₂ Ne (runnable.outcome draw x a b).2.1 (runnable.outcome draw x a b).2.2).to_iff

theorem Runnable.advantage_eq (x : X) (eve : X × View n I m (J × Fin (N + 1)) X → Law F2) :
    (((parties P N).blackBox d draw).acting X).advantage x eve =
      ((drawn draw).ex fun p => (eve (x, viewOf P x p)).mass (bobKey P x p)) - 1 / 2 :=
  congrArg (· - 1 / 2) <| Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
    congrArg₂ (fun v k => (eve (x, v)).mass k) (runnable.outcome draw x a b).1 (runnable.outcome draw x a b).2.2

end SymmetricActions.Cards
