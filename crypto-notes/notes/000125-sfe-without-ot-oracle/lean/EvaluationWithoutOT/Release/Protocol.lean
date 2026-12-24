import EvaluationWithoutOT.Release.Exchange
import EvaluationWithoutOT.Attacks.Executions
import EvaluationWithoutOT.Sessions.Hiding

/-!
# The protocol (Protocol 7.2)

Each party takes a secret key from its tape. Alice sends her public key, and then the parties take turns sending their
masked inputs and their tags, starting with Bob. At the end both call `eval`. Every message has the same form: the
sender's public key, followed by one entry of the word.
-/

noncomputable section
namespace EvaluationWithoutOT.Release
open Cryptography (QueryAlg)
variable {Z : Type} (E : Release Z) (κ : ℕ)

/-- The number of bits in a public key. -/
def width : ℕ := (E.B * E.n + 1) * 4 + (κ + 4)

def message (pk entry : ℕ) : BitString := writeNumber (E.width κ) pk ++ writeNumber E.B entry

/-- The word in the messages. The first message has no entry. -/
def heard (l : List BitString) : Word := l.tail.map fun m => readNumber E.B (m.drop (E.width κ))

def numberIn {Ans : Type} : Answer Ans → ℕ
  | .number v => v
  | _ => 0

def replyIn : Answer (Reply Z) → Reply Z
  | .reply (some a) => a
  | _ => .refused

/-- The party `p` computes its public key, and makes the request `r` to the session of the two keys. -/
def call (p : Party) (v : View) (r : Request) : QueryAlg (Query Request) (Answer (Reply Z)) (ℕ × Reply Z) :=
  let sk := readNumber (E.B * E.n) v.tape
  .ask (.gen ⟨κ, p, sk⟩) fun pk =>
    .ask (.ask ⟨κ, fun j => if j = p then numberIn pk else readNumber (E.width κ) (v.messages.getD j.toNat [])⟩
      (fun j => if j = p then some sk else none) r) fun a => .ret (numberIn pk, replyIn a)

def entry (input : ℕ) (w : Word) : Reply Z → ℕ
  | .number v => E.send input w v
  | _ => 0

def outputOf (value : Z → ℕ) : Reply Z → ℕ
  | .verdict _ _ (some z) => value z
  | _ => 0

/-- `input` gives a party's row or column in the oracle's table, and `value` gives the output that belongs to a tile. -/
def protocol (input : Party → BitString → ℕ) (value : Z → ℕ) : QueryProtocol (Query Request) (Answer (Reply Z)) ℕ where
  rounds := 2 * E.n + 3
  length := E.width κ + E.B + E.B * E.n
  say p v := (E.call κ p v (.tag (E.heard κ v.messages))).map fun a =>
    E.message κ a.1 (E.entry (input p v.input) (E.heard κ v.messages) a.2)
  output p v := (E.call κ p v (.eval (E.heard κ v.messages))).map fun a => outputOf value a.2

/-! ## An honest execution -/

/-- The messages that carry the word `w`. -/
def talk (pk : Role → ℕ) (w : Word) : List BitString :=
  E.message κ (pk alice) 0 :: w.mapIdx fun i m => E.message κ (pk (turn i)) m

/-- The next entry in the session `s`. After a collision of public keys there is no session. -/
def nextEntry (inp : Role → ℕ) (s : Option (Word → ℕ)) (w : Word) : ℕ :=
  s.elim 0 fun x => E.send (inp (turn w.length)) w (x w)

theorem nextEntry_lt (inp : Role → ℕ) : ∀ (s : Option (Word → ℕ)) (w : Word), E.nextEntry inp s w < 2 ^ E.B
  | none, _ => Nat.two_pow_pos _
  | some _, _ => E.send_lt ..

theorem publicKeys_le : E.service.publicKeys κ ≤ 2 ^ E.width κ := by
  rw [width, pow_add 2 _ (κ + 4), pow_mul 2 _ 4]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_lt_pow_succ Nat.one_lt_two) 4)

theorem heard_talk (pk : Role → ℕ) {w : Word} (small : ∀ m ∈ w, m < 2 ^ E.B) : E.heard κ (E.talk κ pk w) = w :=
  List.ext_getElem (by simp [heard, talk]) fun i _ hi => by
    simp [heard, talk, message, List.drop_left' (length_writeNumber ..),
      readNumber_writeNumber (small _ (List.getElem_mem hi))]

variable {E κ} {S : ℕ → Service Word Request (Reply Z)} {O : Tables Word}

/-- The oracle offers this service at `κ`, and the keys on the two tapes have the public keys `pk`. -/
structure Keyed (E : Release Z) (κ : ℕ) (S : ℕ → Service Word Request (Reply Z)) (O : Tables Word)
    (tape : Party → BitString) (pk : Role → ℕ) : Prop where
  offers : S κ = E.service
  gen : ∀ j, O (.gen ⟨κ, j, readNumber (E.B * E.n) (tape j)⟩) = pk j
  short : ∀ j, pk j < E.service.publicKeys κ

variable {tape : Party → BitString} {pk : Role → ℕ}

theorem Keyed.run_call (h : E.Keyed κ S O tape pk) (p : Party) (x : BitString) {w : Word}
    (known : w = [] → p = bob) (r : Request) :
    (E.call κ p ⟨x, tape p, E.talk κ pk w⟩ r).run (oracle S O) =
      (pk p, (sessionOf S O ⟨κ, pk⟩).elim .refused (E.serve {p} r)) := by
  have read (j : Role) (m : ℕ) : readNumber (E.width κ) (E.message κ (pk j) m) = pk j :=
    readNumber_writeNumber_append ((h.short j).trans_le (E.publicKeys_le κ)) _
  have header : (fun j => if j = p then pk p else readNumber (E.width κ) ((E.talk κ pk w).getD j.toNat [])) = pk := by
    funext j
    cases j <;> cases p <;> cases w <;> simp [talk, read, turn] at known ⊢
  simp only [call, QueryAlg.run_ask, QueryAlg.run_ret, oracle, numberIn, h.gen, header, sessionOf]
  cases found : resolve S O ⟨κ, pk⟩ with
  | none => rfl
  | some sk =>
    obtain rfl := (theOnly_eq_some.1 found).2 (fun j => readNumber (E.B * E.n) (tape j)) fun j =>
      ⟨(readNumber_lt ..).trans_eq (congrArg Service.keys h.offers).symm, h.gen j⟩
    simp only [Option.map_some, replyIn, Option.elim, h.offers]
    refine congrArg (fun J => (pk p, E.serve J r _)) (Set.ext fun j => ?_)
    by_cases e : j = p <;> simp [e]

/-- The messages of an honest execution carry the honest exchange. -/
theorem Keyed.transcript (h : E.Keyed κ S O tape pk) (input : Party → BitString → ℕ) (value : Z → ℕ)
    (x : Party → BitString) :
    let P := (E.protocol κ input value).run (oracle S O)
    P.transcript (P.honest alice (x alice) (tape alice)) (P.honest bob (x bob) (tape bob)) =
      E.talk κ pk (grow (E.nextEntry (fun j => input j (x j)) (sessionOf S O ⟨κ, pk⟩)) (2 * E.n + 2)) := by
  intro P
  let r : Secret × Secret := ((x alice, tape alice), (x bob, tape bob))
  have view (p : Party) (k : ℕ) : P.view r p k = ⟨x p, tape p, P.history r k⟩ := by cases p <;> rfl
  have next (p : Party) (v : View) : P.next p v =
      E.message κ ((E.call κ p v (.tag (E.heard κ v.messages))).run (oracle S O)).1
        (E.entry (input p v.input) (E.heard κ v.messages)
          ((E.call κ p v (.tag (E.heard κ v.messages))).run (oracle S O)).2) :=
    (congrArg (List.take P.length) (QueryAlg.run_map ..)).trans (List.take_of_length_le
      (show _ ≤ E.width κ + E.B + E.B * E.n by simp [message]))
  rw [P.transcript_eq_history r le_rfl (fun i _ => by cases speaker i <;> rfl) (by simp)]
  suffices ∀ k ≤ 2 * E.n + 2, P.history r (k + 1) =
      E.talk κ pk (grow (E.nextEntry (fun j => input j (x j)) (sessionOf S O ⟨κ, pk⟩)) k) from this _ le_rfl
  intro k hk
  induction k with
  | zero =>
    -- It is not yet Alice's turn, so her first request is refused.
    rw [P.history_succ, view, next]
    simp only [call, QueryAlg.run_ask, QueryAlg.run_ret, oracle, numberIn, h.gen]
    generalize resolve S O _ = found
    cases found <;> simp [Protocol.history, talk, grow, speaker, replyIn, entry, heard, h.offers, service, serve, turn]
  | succ k ih =>
    have who : speaker (k + 1) = turn k := by simp only [speaker, turn, decide_eq_decide]; omega
    rw [P.history_succ, view, next, ih (by omega), who]
    dsimp only
    rw [E.heard_talk κ pk (grow_lt (E.nextEntry_lt _ _) k), h.run_call _ _ fun e => by
      obtain rfl : k = 0 := by simpa using congrArg List.length e
      rfl]
    cases sessionOf S O ⟨κ, pk⟩ with
    | none => simp [talk, grow, entry, nextEntry]
    | some s => simp [talk, grow, entry, nextEntry, serve, show k < 2 * E.n + 2 from hk]

end EvaluationWithoutOT.Release
