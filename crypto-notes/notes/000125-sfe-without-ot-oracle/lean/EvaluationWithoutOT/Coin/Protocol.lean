import EvaluationWithoutOT.Dealer.Knowledge
import EvaluationWithoutOT.Sessions.Privacy

/-!
# The coin toss (Protocol 8.1)

Each party draws a secret key. Alice sends her public key and a uniform *mask*. Then Bob and Alice take turns in sending
the next tag of their session. At the end, or when the other has quit, each outputs the mask plus its backup bit of the
last phase that it has entered with a valid word. If there is no such phase, it tosses a coin of its own.

For simplicity every message has room for a mask, a public key and a tag. The party `p` has the role `!p`.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Classical Dealer

/-! ## Entering the phases -/

/-- The least `v < n` for which `E v` fails, or `n` if there is none. -/
def firstFailure (n : ℕ) (E : ℕ → Prop) : ℕ := Nat.find (⟨n, .inl le_rfl⟩ : ∃ v, n ≤ v ∨ ¬E v)

theorem lt_firstFailure {n v : ℕ} {E : ℕ → Prop} : v < firstFailure n E ↔ v < n ∧ ∀ w ≤ v, E w := by
  simp only [firstFailure, Nat.lt_find_iff, not_or, not_le, not_not]
  exact ⟨fun h => ⟨(h v le_rfl).1, fun w hw => (h w hw).2⟩, fun h w hw => ⟨by omega, h.2 w hw⟩⟩

theorem firstFailure_congr {n : ℕ} {E F : ℕ → Prop} (h : ∀ v < n, E v ↔ F v) : firstFailure n E = firstFailure n F :=
  eq_of_forall_lt_iff fun v => by
    simp only [lt_firstFailure]
    exact and_congr_right fun _ => forall₂_congr fun w _ => h w (by omega)

/-- The number of the tag with which the role `j` enters the phase `v`. -/
def entry (d : Dealer) (j : Role) (v : ℕ) : ℕ :=
  if turn (v * (d.levels + 4) - 1) = j then v * (d.levels + 4) - 1 else v * (d.levels + 4) - 1 + 1

theorem turn_entry (d : Dealer) (j : Role) (v : ℕ) : turn (entry d j v) = j := by
  unfold entry
  split_ifs with h
  exacts [h, (turn_eq_or j _).resolve_left h]

theorem le_entry (d : Dealer) (j : Role) (v : ℕ) : v * (d.levels + 4) ≤ entry d j v + 1 := by
  unfold entry
  split_ifs <;> omega

theorem entry_le (d : Dealer) (j : Role) (v : ℕ) : entry d j v ≤ max (v * (d.levels + 4)) 1 := by
  unfold entry
  split_ifs <;> omega

theorem entry_lt {d : Dealer} {j : Role} {v : ℕ} (le : v ≤ d.W) : entry d j v < d.length :=
  Nat.lt_succ_of_le ((entry_le d j v).trans (max_le (Nat.mul_le_mul_right _ le) (Nat.mul_pos d.W_pos (by omega))))

/-! ## Messages, with numbers of `n` bits -/

section
variable (n : ℕ) (t : List BitString)

def message (mask : Bool) (pk tag : ℕ) : BitString := mask :: (writeNumber n pk ++ writeNumber n tag)

/-- The mask that counts is the one in the first message. -/
def maskIn : Bool := (t[0]?.getD []).headD false

/-- The public key of the role `j`, from its first message. -/
def keyIn (j : Role) : ℕ := readNumber n (t[if j then 0 else 1]?.getD []).tail

/-- The tags sent so far. The first message has none. -/
def wordIn : Word := (t.drop 1).map fun m => readNumber n (m.drop (n + 1))

end

/-! ## The parties -/

/-- What a party can do with its secret key. -/
structure Holder where
  pk : ℕ
  /-- Present a word to its session with a given public key of the other role. -/
  present : ℕ → Word → Option Reply

variable (d : Dealer) (κ : ℕ) (j : Role)

/-- The pair that has `own` in the role `j`. -/
def pairFor (own other : ℕ) (i : Role) : ℕ := if i = j then own else other

def asNumber : Answer (Option Reply) → ℕ
  | .number v => v
  | _ => 0

def asReply : Answer (Option Reply) → Option Reply
  | .reply r => r.join
  | _ => none

/-- The honest parties use only the lowest level. -/
def holder (o : Query Request → Answer (Option Reply)) (sk : ℕ) : Holder where
  pk := asNumber (o (.gen ⟨κ, j, sk⟩))
  present other w := asReply <|
    o (.ask ⟨κ, pairFor j (asNumber (o (.gen ⟨κ, j, sk⟩))) other⟩ (fun i => if i = j then some sk else none) ⟨0, w⟩)

/-- The number of bits in a secret key. -/
def keyBits : ℕ := Nat.log 2 d.keys

/-- Public keys and tags fit into this many bits. -/
def width : ℕ := (keyBits d + 1) * 4 + (κ + 4)

/-- A party's next message. It gets its tag by presenting the word so far. -/
def speak (h : Holder) (mask : Bool) (t : List BitString) : BitString :=
  message (width d κ) mask h.pk <|
    if t = [] then 0 else (h.present (keyIn (width d κ) t !j) (wordIn (width d κ) t)).elim 0 (·.tags.getLastD 0)

/-- The party's backup bit of the phase `v`, if it has entered that phase with a valid word. -/
def backupIn (h : Holder) (t : List BitString) (v : ℕ) : Option Bool :=
  if entry d j v < t.length then
    (h.present (keyIn (width d κ) t !j) ((wordIn (width d κ) t).take (entry d j v))).bind (·.own j v)
  else none

/-- The last of the bits `b 0, …, b W` before one is missing. -/
def lastBit (b : ℕ → Option Bool) : Option Bool :=
  match firstFailure (d.W + 1) (b · ≠ none) with
  | 0 => none
  | v + 1 => b v

/-- The mask plus the party's last backup bit, if it has one. -/
def result (h : Holder) (t : List BitString) : Option Bool := (lastBit d (backupIn d κ j h t)).map (xor (maskIn t))

/-! A tape holds the secret key, the mask and the party's own coin. -/

def keyOn (tape : BitString) : ℕ := readNumber (keyBits d) tape

def maskOn (tape : BitString) : Bool := (tape.drop (keyBits d)).headD false

def coinOn (tape : BitString) : Bool := (tape.drop (keyBits d)).tail.headD false

/-- **Protocol 8.1,** with the oracle `o`. -/
def protocol (o : Query Request → Answer (Option Reply)) : Protocol Bool where
  rounds := d.length + 1
  length := 2 * width d κ + 1
  say p v := speak d κ (!p) (holder κ (!p) o (keyOn d v.tape)) (maskOn d v.tape) v.messages
  output p v := (result d κ (!p) (holder κ (!p) o (keyOn d v.tape)) v.messages).getD (coinOn d v.tape)

/-! ## What the oracle gives an honest party -/

/-- An honest party needs only its public key and the sessions. -/
def holderIn (x : Surroundings Addr) : Holder :=
  ⟨x.pk, fun other w => (x.session ⟨κ, pairFor j x.pk other⟩).bind (d.serve {j} ⟨0, w⟩)⟩

variable {d κ j}

theorem length_say (o : Query Request → Answer (Option Reply)) (p : Party) (v : View) :
    ((protocol d κ o).say p v).length = 2 * width d κ + 1 := by
  simp [protocol, speak, message, Nat.two_mul]

/-- A random tape gives a uniform key and two uniform bits. -/
theorem ex_tape (power : d.keys = 2 ^ keyBits d) (φ : ℕ → Bool → Bool → ℝ) :
    ((randomString (2 * width d κ + 1)).ex fun r => φ (keyOn d r) (maskOn d r) (coinOn d r)) =
      (uniformBelow d.keys).ex fun a => (unif Bool).ex fun mask => (unif Bool).ex (φ a mask) := by
  unfold keyOn maskOn coinOn
  rw [show 2 * width d κ + 1 = 2 * width d κ - keyBits d - 1 + 1 + 1 + keyBits d by unfold width; omega, power,
    ex_readNumber_drop _ _ fun a r => φ a (r.headD false) (r.tail.headD false)]
  simp [ex_randomString_succ]

theorem holder_oracle {Δ : ℕ → Dealer} (O : Tables Addr) {a : ℕ} (valid : a < (Δ κ).keys) :
    holder κ j (oracle (services Δ) O) a = holderIn (Δ κ) κ j (surroundings (services Δ) O ⟨κ, j, a⟩) := by
  simp only [holder, holderIn, surroundings, oracle, asNumber, asReply, sessionOf, Holder.mk.injEq, true_and]
  funext other w
  cases found : resolve (services Δ) O ⟨κ, pairFor j (O (.gen ⟨κ, j, a⟩)) other⟩ with
  | none => rfl
  | some sk =>
    have own : sk j = a := eq_of_resolve found ⟨valid, (ite_eq_left rfl).symm⟩
    refine congrArg ((Δ κ).serve · ⟨0, w⟩ (session O κ sk)) (Set.ext fun i => ?_)
    by_cases e : i = j <;> simp [e, own]

/-- A party gets its backup bit of a phase exactly if all the tags before it enters that phase are right. -/
theorem backupIn_eq {h : Holder} {t : List BitString} {x : Session} {v : ℕ} (le : v ≤ d.W)
    (session : ∀ w, h.present (keyIn (width d κ) t !j) w = d.serve {j} ⟨0, w⟩ x) :
    backupIn d κ j h t v = if entry d j v < t.length ∧ (wordIn (width d κ) t).take (entry d j v) = tags x (entry d j v)
      then some (backup x j v) else none := by
  by_cases sent : entry d j v < t.length
  swap
  · simp [backupIn, sent]
  have lt := entry_lt (j := j) le
  have length : ((wordIn (width d κ) t).take (entry d j v)).length = entry d j v := by
    simp only [wordIn, List.length_take, List.length_map, List.length_drop]; omega
  have reach : entry d j v + 1 ≤ d.reach {j} (entry d j v) := by
    rw [Dealer.reach, ite_eq_right (by simp [turn_entry])]
    split_ifs <;> omega
  have phase : v ≤ d.phase (d.reach {j} (entry d j v)) :=
    (Nat.le_div_iff_mul_le (by omega)).2 ((le_entry d j v).trans reach)
  simp only [backupIn, sent, ite_true, true_and, session, serve, Valid, length, lt.le]
  split_ifs <;> simp [reply, phase]

theorem lastBit_eq {b : ℕ → Option Bool} {E : ℕ → Prop} [DecidablePred E] {z : ℕ → Bool}
    (h : ∀ v ≤ d.W, b v = if E v then some (z v) else none) :
    lastBit d b = if firstFailure (d.W + 1) E = 0 then none else some (z (firstFailure (d.W + 1) E - 1)) := by
  rw [lastBit, firstFailure_congr (F := E) fun v lt => by simp [h v (by omega)]]
  cases e : firstFailure (d.W + 1) E with
  | zero => rfl
  | succ v =>
    obtain ⟨lt, all⟩ := lt_firstFailure.1 (show v < firstFailure (d.W + 1) E by omega)
    simp [h v (by omega), all v le_rfl]

theorem lastBit_congr {b b' : ℕ → Option Bool} (h : ∀ v ≤ d.W, b v = b' v) : lastBit d b = lastBit d b' := by
  have form (v) : b' v = if (b' v).isSome then some ((b' v).getD false) else none := by cases b' v <;> rfl
  exact (lastBit_eq fun v le => (h v le).trans (form v)).trans (lastBit_eq fun v _ => form v).symm

/-! ## The parties make few queries -/

variable (κ) in
/-- The queries of the honest parties. -/
def honestQueries : Set (Query Request) := {q | q.κ = κ ∧ ∀ H shown r, q = .ask H shown r → r.level = 0}

theorem queryable_pk (sk : ℕ) : Queryable (honestQueries κ) 1 fun o => (holder κ j o sk).pk :=
  (Queryable.query (ok := honestQueries κ) (q := .gen ⟨κ, j, sk⟩) ⟨rfl, nofun⟩).map asNumber

theorem queryable_present (sk other : ℕ) (w : Word) :
    Queryable (honestQueries κ) 2 fun o => (holder κ j o sk).present other w :=
  (queryable_pk (j := j) sk).bind fun pk =>
    (Queryable.query (ok := honestQueries κ)
      (q := .ask ⟨κ, pairFor j pk other⟩ (fun i => if i = j then some sk else none) ⟨0, w⟩)
      ⟨rfl, by rintro _ _ _ ⟨⟩; rfl⟩).map asReply

theorem queryable_say (p : Party) (v : View) : Queryable (honestQueries κ) 3 fun o => (protocol d κ o).say p v :=
  ((queryable_pk (j := !p) (keyOn d v.tape)).pair (queryable_present (j := !p) (keyOn d v.tape)
    (keyIn (width d κ) v.messages !(!p)) (wordIn (width d κ) v.messages))).of_determined fun o o' e => by
      simp only [protocol, speak, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem queryable_output (p : Party) (v : View) :
    Queryable (honestQueries κ) ((d.W + 1) * 2) fun o => (protocol d κ o).output p v := by
  have phases := Queryable.list (List.range (d.W + 1)) fun u _ => queryable_present (κ := κ) (j := !p) (keyOn d v.tape)
    (keyIn (width d κ) v.messages !(!p)) ((wordIn (width d κ) v.messages).take (entry d (!p) u))
  refine (phases.of_determined fun o o' e => ?_).of_le (by simp)
  simp only [protocol, result]
  rw [lastBit_congr fun u le => ?_]
  simp only [backupIn, List.map_inj_left.1 e u (List.mem_range.2 (Nat.lt_succ_of_le le))]

end EvaluationWithoutOT.Coin
