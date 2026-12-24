import SymmetricActions.Protocol.CardParties
import Shared.Cryptography.PublicKey.Transcripts

/-! # The black-box parties have the intended conversation -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity Cryptography

variable {n m d r : ℕ} {ΩA ΩB O T X : Type} [MulAction (Perm (Fin n)) X]
  [Fintype O] [DecidableEq O] [Coded O] [Fintype T] [DecidableEq T] [Coded T]

/-- The object for which a formal one stands after the messages `t`. -/
def make {B : Type} {k : ℕ} (x : X) (t : List (B × (Fin k → X))) (y : Formal n k) : X :=
  y.recipe.1 • y.recipe.2.elim x fun i => t.getLast?.elim x (·.2 i)

theorem make_smul {B : Type} {k : ℕ} (x : X) (t : List (B × (Fin k → X))) (g : Perm (Fin n)) (y : Formal n k) :
    make x t (g • y) = g • make x t y := mul_smul ..

theorem make_given {B : Type} {k : ℕ} (x : X) (t : List (B × (Fin k → X))) : make (n := n) x t (.given none) = x := one_smul ..

open Classical in
/-- The answers to the comparisons that a party asks for. -/
def answers (P : BlackBoxParties n) (x : X) (ρ : Str P.coins) (t : List (Str P.bits × (Fin P.objects → X))) : List Bool :=
  (P.ask ρ (t.map Prod.fst)).map fun recipe => make x t ⟨recipe⟩ = x

theorem acting_eq (P : BlackBoxParties n) (x : X) (ρ : Str P.coins) (t : List (Str P.bits × (Fin P.objects → X))) :
    (P.acting X).sayA x ρ t = (P.say ρ (t.map Prod.fst) (answers P x ρ t)).map id (fun f i => make x t ⟨f i⟩) ∧
      (P.acting X).keyA x ρ t = P.keyA ρ (t.map Prod.fst) (answers P x ρ t) ∧
      (P.acting X).keyB x ρ t = P.keyB ρ (t.map Prod.fst) (answers P x ρ t) := by
  classical
  suffices key : ∀ object : Recipe n P.objects → X, object = (make x t ⟨·⟩) →
      let answers' := (P.ask ρ (t.map Prod.fst)).map fun recipe => decide (object recipe = x)
      (P.say ρ (t.map Prod.fst) answers').map id (object ∘ ·) =
          (P.say ρ (t.map Prod.fst) (answers P x ρ t)).map id (fun f i => make x t ⟨f i⟩) ∧
        P.keyA ρ (t.map Prod.fst) answers' = P.keyA ρ (t.map Prod.fst) (answers P x ρ t) ∧
        P.keyB ρ (t.map Prod.fst) answers' = P.keyB ρ (t.map Prod.fst) (answers P x ρ t) by
    refine key _ (funext fun ⟨g, source⟩ => ?_)
    unfold make
    dsimp only
    cases source <;> cases t.getLast? <;> rfl
  rintro _ rfl
  exact ⟨rfl, rfl, rfl⟩

/-- The latest message. -/
def received (x : X) (t : List (Written n O T X)) : Message n O T X := read (t.getLast?.getD (fun _ => 0, fun _ => x))

theorem received_eq (x : X) (t : List (Written n O T X)) :
    received x t = (mapCards (make x t) (latest (t.map Prod.fst)).1, (latest (t.map Prod.fst)).2) := by
  cases h : t.getLast? <;> refine Prod.ext (funext fun o => ?_) ?_ <;>
    simp [received, latest, read, mapCards, make, unpack, Formal.given, h]

namespace CardParties
variable (C : CardParties n m ΩA ΩB O T)

open Classical in
/-- Whether each card that the parties read shows side 0. -/
def shows (x : X) (b : ΩB) (cards : O → Card n X) (own : Bool) (τ : T) : Bool :=
  Alike (C.question x b cards (own, τ)) (face x (C.claim τ) 0)

open Classical in
/-- Whether each claim is true. -/
def truth (x : X) (τ : T) : Bool := (C.claim τ).TrueIn (MulAction.stabilizer (Perm (Fin n)) x)

/-- With the coins `a` and `b`, each of these requests and replies answers the one before. -/
structure Plays (x : X) (a : ΩA) (b : ΩB) (exchanges : Fin (m + 1) → (O → Card n X) × (O → Card n X)) : Prop where
  request : ∀ i cards, (∀ j : Fin m, i = j.succ → cards = (exchanges j.castSucc).2) → C.request x b i cards = (exchanges i).1
  reply : ∀ i, C.reply a i (exchanges i).1 = (exchanges i).2

/-- Bob's last bits. -/
def announced (x : X) (b : ΩB) (exchanges : Fin (m + 1) → (O → Card n X) × (O → Card n X)) : T → F2 :=
  C.announce b (C.truth x) (C.shows x b (exchanges (Fin.last m)).2 true)

variable {C} (natural : C.Natural) (pos : 0 < n) (few : ∀ τ, (freePoints (C.claim τ)).card ≤ d) (draw : Str r → ΩA × ΩB) (x : X)

/-- Parties who make the intended moves follow the script. -/
theorem Plays.next_eq {A B : Type} {P : Protocol A B (Written n O T X) F2} {a : A} {b : B} {coinsA coinsB : ΩA × ΩB} {exchanges}
    (plays : C.Plays x coinsA.1 coinsB.2 exchanges)
    (moves : ∀ t, let coins := if t.length % 2 = 0 then coinsA else coinsB
      P.next a b t = write (C.move x coins (received x t).1
        (fun own => if own then C.shows x coins.2 (received x t).1 true else C.truth x) t.length)) :
    ∀ i < 2 * m + 4, P.next a b (P.history a b i) = write (script x exchanges (C.announced x coinsB.2 exchanges) i) := by
  intro i lt
  induction i with
  | zero => exact (moves _).trans (by simp [move, script])
  | succ i ih =>
    have last : received x (P.history a b (i + 1)) = script x exchanges (C.announced x coinsB.2 exchanges) i := by
      simp [received, Protocol.history, ih (by omega)]
    refine (moves _).trans (congrArg write ?_)
    rw [last, P.history_length, move]
    obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
    · rw [ite_eq_right (by omega)]
      obtain inside | rfl : k < m + 1 ∨ k = m + 1 := by omega
      · rw [script_request x _ _ ⟨k, inside⟩, script_request x _ _ ⟨k, inside⟩]
        refine Prod.ext (plays.request _ _ fun j eq => ?_) rfl
        obtain rfl : k = j + 1 := congrArg Fin.val eq
        exact congrArg Prod.fst (script_reply x _ _ j.castSucc)
      · rw [show 2 * (m + 1) + 1 = 2 * m + 3 from rfl, script_last, script_last,
          show script x exchanges _ (2 * (m + 1)) = _ from script_reply x _ _ (Fin.last m)]
        rfl
    · have inside : k < m + 1 := by omega
      rw [script_reply x _ _ ⟨k, inside⟩, script_reply x _ _ ⟨k, inside⟩, script_request x _ _ ⟨k, inside⟩, ite_eq_left (by omega)]
      exact Prod.ext (plays.reply _) rfl

include natural pos few

/-- The comparisons tell the parties what the cards show. -/
theorem Natural.verdict_eq (ρ : Str r) (t : List (Written n O T X)) :
    C.verdict d (draw ρ).2 (t.map Prod.fst) (answers (C.blackBox d draw) x ρ t) =
      fun own => if own then C.shows x (draw ρ).2 (received x t).1 true else C.truth x := by
  obtain ⟨-, -, look⟩ := natural _ _ (make x t) (make_smul x t) (latest (t.map Prod.fst)).1
  have table : (fun k : Fin _ => (answers (C.blackBox d draw) x ρ t).getD k.1 false) = pack fun k : (Bool × T) × (Fin d → Fin n) =>
      @decide _ (Classical.propDecidable (make x t (C.attempt (draw ρ).2 (t.map Prod.fst) k).1 = x)) :=
    funext fun k => by simp [answers, pack, List.getElem?_eq_getElem k.2]
  have each (own τ) : C.verdict d (draw ρ).2 (t.map Prod.fst) (answers (C.blackBox d draw) x ρ t) own τ =
      C.shows x (draw ρ).2 (received x t).1 own τ := by
    refine decide_eq_decide.2 (.trans (exists_congr fun images => ?_) (alike_face_zero_iff pos (few τ) ..).symm)
    rw [table, unpack_pack, received_eq]
    refine (and_congr (@decide_eq_true_iff _ (Classical.propDecidable _)) .rfl).trans ?_
    cases own <;> simp [attempt, question, look, unshuffle, shuffle_def, face, make_smul, make_given, mapCards]
  funext own τ
  rw [each]
  cases own
  exacts [decide_eq_decide.2 (alike_face_iff x _), rfl]

/-- Following the recipes is the same as moving on the real cards. -/
theorem Natural.say_eq (ρ : Str r) (t : List (Written n O T X)) :
    ((C.blackBox d draw).acting X).sayA x ρ t = write (C.move x (draw ρ) (received x t).1
      (fun own => if own then C.shows x (draw ρ).2 (received x t).1 true else C.truth x) t.length) := by
  obtain ⟨request, reply, -⟩ := natural _ _ (make x t) (make_smul x t) (latest (t.map Prod.fst)).1
  replace request := request (.given none)
  rw [make_given] at request
  have map (msg : Message n O T (Formal n _)) : (write (mapCards Formal.recipe msg.1, msg.2)).map id (fun f i => make x t ⟨f i⟩) =
      write (mapCards (make x t) msg.1, msg.2) := by
    simp only [write, mapCards, Prod.map, id]
    rfl
  refine (acting_eq (C.blackBox d draw) x ρ t).1.trans ?_
  dsimp only
  rw [natural.verdict_eq pos few, map, List.length_map]
  refine congrArg write ?_
  simp only [move, script, received_eq, request, reply]
  split
  · split <;> rfl
  · exact Prod.ext (funext fun _ => Prod.ext (make_given x t) rfl) rfl

/-- **The messages and keys of the black-box parties.** -/
theorem Natural.outcome (a b : Str r) {exchanges} (plays : C.Plays x (draw a).1 (draw b).2 exchanges) :
    let P := ((C.blackBox d draw).acting X).on x
    let bits := C.announced x (draw b).2 exchanges
    (P.view a b = fun i => write (script x exchanges bits i.1)) ∧
      P.keyA a (P.transcript a b) = C.keyA (draw a).1 (C.truth x) bits ∧
      P.keyB b (P.transcript a b) = C.keyB (draw b).2 (C.truth x) := by
  intro P bits
  have next := plays.next_eq (P := P) (a := a) (b := b) x fun t => by
    unfold Protocol.next
    split_ifs
    exacts [natural.say_eq pos few draw x a t, natural.say_eq pos few draw x b t]
  have truth (ρ t) := congrFun (natural.verdict_eq pos few draw x ρ t) false
  have last (t) : (received x (t ++ [write (script x exchanges bits (2 * m + 3))])).2 = bits := by simp [received, script_last]
  refine ⟨funext fun i => next i i.2,
    (acting_eq (C.blackBox d draw) x a (P.transcript a b)).2.1.trans (congrArg₂ (C.keyA _) (truth a _) ?_),
    (acting_eq (C.blackBox d draw) x b (P.transcript a b)).2.2.trans (congrArg (C.keyB _) (truth b _))⟩
  refine (congrArg Prod.snd (received_eq (O := O) (T := T) x (P.transcript a b))).symm.trans ?_
  exact (congrArg (fun w => (received x (P.history a b (2 * m + 3) ++ [w])).2) (next (2 * m + 3) (by omega))).trans (last _)

end CardParties
end SymmetricActions.Cards
