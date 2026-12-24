import AnyHardCode.Protocol.Attempts
import AnyHardCode.Protocol.Conversation
import AnyHardCode.Protocol.Staircase

/-! # The protocol: many attempts in parallel

The parties make `K` independent attempts, each on its own copies of the staircase.

1. Alice writes her secrets at the *tops*.
2. In each round Bob sends his *requests* and Alice her *replies*.
3. Bob reads what he holds at the bottom, and sends his *announcements*.
4. Alice sends her *decisions* on which attempts to keep.
5. Bob sends his key, *encrypted* with his bit from each of these. Alice decrypts and takes the majority. -/

noncomputable section
namespace AnyHardCode.Run
open Complexity

variable {m K : ℕ} {D M Q R ι A B : Type} [Finite ι] (S : Staircase m D M Q R) (T : Attempt m ι A B)

/-- Alice sends three kinds of messages. The entry `(k, i)` of a table belongs to copy `i` in attempt `k`. -/
abbrev FromAlice (m K : ℕ) (ι D R : Type) : Type := (Fin K × ι → D) ⊕ (Fin m × (Fin K × ι → R)) ⊕ (Fin K → Bool)

@[match_pattern] abbrev FromAlice.tops (d : Fin K × ι → D) : FromAlice m K ι D R := .inl d
@[match_pattern] abbrev FromAlice.replies (j : Fin m) (y : Fin K × ι → R) : FromAlice m K ι D R := .inr (.inl (j, y))
@[match_pattern] abbrev FromAlice.decisions (kept : Fin K → Bool) : FromAlice m K ι D R := .inr (.inr kept)

/-- So does Bob. -/
abbrev FromBob (m K : ℕ) (ι Q : Type) : Type := (Fin m × (Fin K × ι → Q)) ⊕ (Fin K → ι → F2) ⊕ (Fin K → Option F2)

@[match_pattern] abbrev FromBob.requests (j : Fin m) (q : Fin K × ι → Q) : FromBob m K ι Q := .inl (j, q)
@[match_pattern] abbrev FromBob.announcements (c : Fin K → ι → F2) : FromBob m K ι Q := .inr (.inl c)
@[match_pattern] abbrev FromBob.encrypted (c : Fin K → Option F2) : FromBob m K ι Q := .inr (.inr c)

/-- One independent draw for each attempt and each of its copies. -/
abbrev inEach {X : Type} (μ : Fin K → ι → Law X) : Law (Fin K × ι → X) := Law.pi fun s => μ s.1 s.2

/-- Alice answers requests with replies and announcements with her decisions. Otherwise she writes the tops. -/
def alice (plans : Fin K → A) : FromBob m K ι Q → Law (FromAlice m K ι D R)
  | .requests j q => (inEach fun k i => S.reply (T.secret (plans k) (j + 1) i) (q (k, i))).map (.replies j)
  | .announcements c => .pure (.decisions fun k => T.keeps (plans k) (c k))
  | .encrypted _ => (inEach fun k i => S.top (T.secret (plans k) 0 i)).map .tops

/-- What Bob remembers. -/
structure Memory (K : ℕ) (ι B M : Type) : Type where
  key : F2
  plans : Fin K → B
  /-- The memos of his last requests. -/
  memos : Fin K × ι → Option M := fun _ => none
  /-- What he has read at the bottom. -/
  read : Fin K → ι → F2 := fun _ _ => 0

/-- The request for a move in round `j`, with its memo. A relay leaves none. -/
def request (j : ℕ) (held : ι → D) : Move ι → Law (Option M × Q)
  | .ask u => (S.ask j u).map fun (memo, q) => (some memo, q)
  | .relay u i => (S.relay u (held i)).map fun q => (none, q)

/-- What Bob holds after a reply. Without a memo he makes something up, which he will not use. -/
def receive (memo : Option M) (y : R) : Law D := memo.elim (S.top 0) fun memo => S.read memo y

/-- Bob's turn when he holds line `j`. -/
def speak (key : F2) (plans : Fin K → B) (j : ℕ) (held : Fin K × ι → D) : Law (Memory K ι B M × FromBob m K ι Q) :=
  if above : j < m then
    (inEach fun k i => request S j (held.curry k) (T.move (plans k) j i)).map fun r =>
      ({ key, plans, memos s := (r s).1 }, .requests ⟨j, above⟩ fun s => (r s).2)
  else
    let read k i := (T.move (plans k) m i).kind fun i => S.bottom (held (k, i))
    .pure ({ key, plans, read }, .announcements fun k => T.announce (read k))

/-- Bob answers the tops and the replies with his next moves, and Alice's decisions with the encrypted key. -/
def bob (memory : Memory K ι B M) : FromAlice m K ι D R → Law (Memory K ι B M × FromBob m K ι Q)
  | .tops held => speak S T memory.key memory.plans 0 held
  | .replies j y => (Law.pi fun s => receive S (memory.memos s) (y s)).bind (speak S T memory.key memory.plans (j + 1))
  | .decisions kept =>
    .pure (memory, .encrypted fun k => if kept k then some (memory.key + T.bitB (memory.plans k) (memory.read k)) else none)

variable (K) in
/-- The whole protocol. -/
def conversation : Conversation (Fin K → A) (Memory K ι B M) (FromAlice m K ι D R) (FromBob m K ι Q) where
  rounds := m + 2
  secretA := T.planA.iid (Fin K)
  secretB := (unif F2).bind fun key => (T.planB.iid (Fin K)).map fun plans => { key, plans }
  hello := .encrypted fun _ => none
  alice := alice S T
  bob := bob S T
  keyA plans
    | .encrypted c => T.decrypt plans c
    | .requests .. | .announcements _ => 0
  keyB memory := memory.key

end AnyHardCode.Run
