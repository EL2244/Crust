import SemiHonest.Vote.Scrambler
import Shared.Cryptography.Ideal.Basic

/-!
# The protocol for the vote

This is the protocol of Theorem 7.1(i). Alice scrambles the key and splits the result in two. One half allows Bob to check
whether he has the right key, and the hash of the other half encrypts the document. Bob decrypts it if he can and announces his
vote. In reply, Alice announces the outcome.

Unless a wrong key passes the check, an execution follows a `script` in which Bob's message is the true vote.
-/

noncomputable section
namespace SemiHonest.Vote
open Classical Cryptography

abbrev Hash (κ : ℕ) := Word κ → Document κ

variable {κ : ℕ} {α : Type}

/-- The ballot names the key `z`. -/
def Names (y : Ballot κ) (z : Key κ) : Prop := ∃ i, y = .inr (z, i)

namespace Scrambler
variable (S : Scrambler κ)

/-- The multiplier, the half that checks the key, and the padded document. -/
abbrev Ciphertext := S.Seed × Word κ × Document κ

/-- A message is a ciphertext, a vote or an outcome. -/
abbrev Message := S.Ciphertext ⊕ Bool ⊕ Outcome κ

def encrypt (m : Document κ) (z : Key κ) (r : S.Seed) : QueryAlg (Word κ) (Document κ) S.Ciphertext :=
  .ask (S.split r z).2 fun pad => .ret (r, (S.split r z).1, fun i => m i ^^ pad i)

/-- Bob's vote on the ciphertext `c`. -/
def reply (c : S.Ciphertext) : Ballot κ → QueryAlg (Word κ) (Document κ) Bool
  | .inl v => .ret v
  | .inr (z, i) => if (S.split c.1 z).1 = c.2.1 then .ask (S.split c.1 z).2 fun pad => .ret (c.2.2 i ^^ pad i) else .ret false

/-- Both parties output the last message. -/
def announced : List S.Message → Outcome κ
  | [_, _, .inr (.inr o)] => o
  | _ => none

/-- Alice's tape holds a key, which she uses if her input has none, and a multiplier. -/
@[reducible] def alice : Party (Word κ) (Document κ) S.Message (Proposal κ) (Outcome κ) where
  Tape := Key κ × S.Seed
  tape := (unif _).prod (unif _)
  say x r
    | [] => (S.encrypt x.1 (x.2.getD r.1) r.2).map .inl
    | [_, .inr (.inl v)] => .ret (.inr (.inr (outcome x (x.2.getD r.1) v)))
    | _ => .ret (.inr (.inr none))
  output _ _ t := .ret (S.announced t)

@[reducible] def bob : Party (Word κ) (Document κ) S.Message (Ballot κ) (Outcome κ) where
  Tape := Unit
  tape := .pure ()
  say y _
    | [.inl c] => (S.reply c y).map fun v => .inr (.inl v)
    | _ => .ret (.inr (.inl false))
  output _ _ t := .ret (S.announced t)

@[reducible] def protocol : Protocol (Proposal κ) (Ballot κ) (Outcome κ) (Outcome κ) where
  Point := Word κ
  width := 4 * κ
  Message := S.Message
  messages := 3
  messages_pos := by decide
  alice := S.alice
  bob := S.bob

theorem card_message_le (large : 3 ≤ κ) : Nat.card S.Message ≤ 2 ^ (8 * κ) := by
  have := Fintype.ofFinite S.Seed
  have seed : Fintype.card S.Seed ≤ 2 ^ (2 * κ) := by simpa using S.card_seed
  have eighth (a : ℕ) (h : a + 3 ≤ 8 * κ) : 2 ^ a * 8 ≤ 2 ^ (8 * κ) :=
    (pow_add 2 a 3).ge.trans (Nat.pow_le_pow_right (by decide) h)
  have ciphertexts := Nat.mul_le_mul_right (2 ^ κ * 2 ^ (4 * κ)) seed
  have total : Nat.card S.Message = Fintype.card S.Seed * (2 ^ κ * 2 ^ (4 * κ)) + (2 + (2 * (2 ^ (4 * κ) * 2 ^ (2 * κ)) + 1)) := by
    simp
  simp only [← pow_add] at ciphertexts total
  have := eighth (2 * κ + (κ + 4 * κ)) (by omega)
  have := eighth (4 * κ + 2 * κ) (by omega)
  have := eighth 0 (by omega)
  omega

/-- Each party asks at most one query, even if repeated queries are counted. -/
theorem asks_once (H : Hash κ) {t : List S.Message} (length : t.length = 3) :
    (∀ x r, (S.alice.asked 0 x r t H).length ≤ 1) ∧ ∀ y s, (S.bob.asked 1 y s t H).length ≤ 1 := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 length
  refine ⟨fun x r => ?_, fun y s => ?_⟩
  · rcases b with _ | _ | _ <;> simp [Party.asked, List.range_succ, encrypt]
  · rcases a with c | _
    · rcases y with v | ⟨z, i⟩
      · simp [Party.asked, List.range_succ, reply]
      · by_cases h : (S.split c.1 z).1 = c.2.1 <;> simp [Party.asked, List.range_succ, reply, h]
    · simp [Party.asked, List.range_succ]

theorem one_query : S.protocol.QueriesAtMost 1 := fun H _ length =>
  have distinct (l : List (Word κ)) : Nat.card {z // z ∈ l} ≤ l.length :=
    (Nat.subtype_card _ fun _ => List.mem_toFinset).trans_le l.toFinset_card_le
  (S.asks_once H length).imp (fun h x r => (distinct _).trans (h x r)) fun h y s => (distinct _).trans (h y s)

/-! ## The execution that is meant to happen -/

/-- Draw the oracle, a key and a multiplier. -/
def experiment (f : Hash κ → Key κ → S.Seed → α) : Law α :=
  (unif _).bind fun H => (unif _).bind fun z => (unif _).map (f H z)

def messages (c : S.Ciphertext) (v : Bool) (o : Outcome κ) : List S.Message := [.inl c, .inr (.inl v), .inr (.inr o)]

/-- Alice's view, if her tape is `(z, r)` and the vote is `v`. -/
def viewA (x : Proposal κ) (v : Bool) (H : Hash κ) (z : Key κ) (r : S.Seed) : S.alice.View :=
  let E := S.encrypt x.1 (x.2.getD z) r
  ⟨x, (z, r), S.messages (E.run H) v (outcome x (x.2.getD z) v), E.trace H⟩

/-- Bob's view, if the document is `m`, the vote `v`, the outcome `o` and the key `z`. He queries the oracle only if he has the
key. -/
def viewB (y : Ballot κ) (m : Document κ) (v : Bool) (o : Outcome κ) (H : Hash κ) (z : Key κ) (r : S.Seed) : S.bob.View :=
  ⟨y, (), S.messages ((S.encrypt m z r).run H) v o, if Names y z then (S.encrypt m z r).trace H else []⟩

def script (x : Proposal κ) (y : Ballot κ) (H : Hash κ) (z : Key κ) (r : S.Seed) : S.protocol.Execution :=
  let key := x.2.getD z
  let v := tally x.1 key y
  let o := outcome x key v
  ⟨H, S.messages ((S.encrypt x.1 key r).run H) v o, S.viewA x v H z r, S.viewB y x.1 v o H key r, o, o⟩

/-- Bob names a wrong key, and it passes the check. -/
def Fooled (y : Ballot κ) (z : Key κ) (r : S.Seed) : Prop := ∃ z', z' ≠ z ∧ Names y z' ∧ (S.split r z').1 = (S.split r z).1

theorem pr_fooled_le (y : Ballot κ) (z : Key κ) : (unif S.Seed).pr (S.Fooled y z) ≤ 1 / 2 ^ κ := by
  by_cases h : ∃ z', z' ≠ z ∧ Names y z'
  · obtain ⟨z', ne, i, rfl⟩ := h
    exact (Law.pr_mono _ fun r ⟨_, _, ⟨_, e⟩, same⟩ => by cases e; exact same).trans (S.collision z z' ne)
  · rw [Law.pr_eq_zero _ fun r ⟨z', ne, names, _⟩ => h ⟨z', ne, names⟩]
    positivity

theorem reply_encrypt (m : Document κ) {y : Ballot κ} {z : Key κ} {r : S.Seed} (H : Hash κ) (h : ¬S.Fooled y z r) :
    (S.reply ((S.encrypt m z r).run H) y).run H = tally m z y ∧
      (S.reply ((S.encrypt m z r).run H) y).trace H = if Names y z then (S.encrypt m z r).trace H else [] := by
  rcases y with v | ⟨z', i⟩
  · simp [reply, tally, Names]
  by_cases right : z' = z
  · simp [reply, tally, Names, encrypt, right]
  · have : (S.split r z').1 ≠ (S.split r z).1 := fun same => h ⟨z', right, ⟨i, rfl⟩, same⟩
    simp [reply, tally, Names, encrypt, right, this]

theorem close_script (x : Proposal κ) (y : Ballot κ) :
    Close (1 / 2 ^ κ) (S.protocol.execute x y) (S.experiment (S.script x y)) := by
  refine Close.bind (unif (Hash κ)) fun H => Close.bind (unif (Key κ)) (f := fun z => (unif S.Seed).map fun r =>
    let t := S.protocol.history H x (z, r) y () 3
    (⟨H, t, S.alice.view 0 x (z, r) t H, S.bob.view 1 y () t H, S.announced t, S.announced t⟩ : S.protocol.Execution)) fun z => ?_
  refine (close_map_map _ _ _).mono ((Law.pr_mono _ fun r => not_imp_comm.1 fun h => ?_).trans (S.pr_fooled_le y (x.2.getD z)))
  obtain ⟨run, trace⟩ := S.reply_encrypt x.1 H h
  simp only [script, viewB, ← trace]
  simp [Protocol.history, viewA, messages, announced, Party.view, Party.asked, List.range_succ, run, QueryAlg.trace]

end Scrambler
end SemiHonest.Vote
