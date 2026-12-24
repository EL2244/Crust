import OTCombiners.Attack.Cells
/-!
# The announcements, and how a party answers its own queries (Section 6.2)

This file turns a protocol with the oracle `Msg`, `Out`, `H` into a `Conversation` about cells and words. In the paper
the preimage rule and the output rule are applied to one word at a time. Here they are applied to all public words after
every step, and a cell that is announced stays in the announcement instead of being added to the public items.
-/
noncomputable section
namespace OTCombiners
open Cryptography

variable {ι K α : Type} {len : ι → ℕ} {s : Shape}

/-- Items with their values. -/
abbrev Entries (len : ι → ℕ) (K : Type) := Memory (Item len K) Bitstring

/-- The list shows that the cell `(τ, x)` produces the word `(τ, y)`. -/
def Shows (l : Entries len K) (i : ι) (τ : Option (Word (len i))) (x : Input (len i)) (y : Word (len i)) : Prop :=
  (Item.cell i τ x, List.ofFn y) ∈ l

/-! ## Announcements -/

@[ext] structure Announcement (len : ι → ℕ) where
  /-- `preimage i τ x y`: the word `(τ, y)` has the preimage `x`. -/
  preimage : ∀ i, Option (Word (len i)) → Input (len i) → Word (len i) → Prop
  /-- `output i x y b`: the reply `y` to the request with the preimage `x` has the output `b`. -/
  output : ∀ i, Input (len i) → Word (len i) → Bool → Prop

section
variable (owner : ι → Party) (P : Entries len K) (memory : Party → Entries len K)

/-- **The preimage rule.** The party that does not own a candidate opens each public word of it that it has produced. -/
def Opened (i : ι) (τ : Option (Word (len i))) (x : Input (len i)) (y : Word (len i)) : Prop :=
  Shows P i τ x y ∨ .word i τ y ∈ items P ∧ Shows (memory (owner i).other) i τ x y

/-- **The output rule.** For a public reply to an opened request, the owner says the chosen bit and nothing else. -/
def announce : Announcement len where
  preimage := Opened owner P memory
  output i x y b := ∃ u w, Opened owner P memory i none x u ∧ .word i (some u) y ∈ items P ∧
    (Opened owner P memory i (some u) w y ∨ Shows (memory (owner i)) i (some u) w y) ∧ select x w = b

end

/-- Each part of an announcement comes from one party, given the parts before it. -/
theorem announce_rectangle (owner : ι → Party) (P : Entries len K) (memory : Party → Party → Entries len K)
    (a : Announcement len) (h : ∀ p, announce owner P (memory p) = a) : announce owner P (fun p => memory p p) = a := by
  have opened (p i) : Opened owner P (fun p => memory p p) i = Opened owner P (memory p) i :=
    congrArg (·.preimage i) ((h (owner i).other).trans (h p).symm)
  refine Announcement.ext (funext fun i => ?_) (funext fun i => ?_) <;> rw [← h (owner i)]
  · exact opened _ i
  · simp only [announce, opened (owner i)]

/-! ## Moves -/

/-- Read a cell, and touch the word that it produces. -/
def read (i : ι) (τ : Option (Word (len i))) (x : Input (len i)) : QueryAlg (Item len K) Bitstring Bitstring :=
  .ask (.cell i τ x) fun y => .ask (.word i τ (fit y)) fun _ => .ret y

/-- A party answers one of its own queries, from the announcement `a` and the entries `own` that it has read. For `Out`
it uses a preimage of the reply that it knows, or the announced output. -/
def ownAnswer (a : Announcement len) (own : Entries len K) :
    (Σ i, Query (len i)) ⊕ K → QueryAlg (Item len K) Bitstring Bitstring
  | .inl ⟨i, .msg none x⟩ => read i none x
  | .inl ⟨i, .msg (some u) w⟩ => .ask (.word i none u) fun _ => read i (some u) w
  | .inl ⟨i, .out x y⟩ => (read i none x).bind fun u => .ask (.word i (some (fit u)) y) fun _ => .ret <| theBit fun b =>
      (∃ w, (Shows own i (some (fit u)) w y ∨ a.preimage i (some (fit u)) w y) ∧ select x w = b) ∨ a.output i x y b
  | .inl ⟨_, .inv ..⟩ => .ret []
  | .inr v => .ask (.hash v) .ret

/-- A party runs its program and answers all the queries in this way. -/
def simulate (a : Announcement len) :
    QueryAlg ((Σ i, Query (len i)) ⊕ K) Bitstring α → Entries len K → QueryAlg (Item len K) Bitstring α
  | .ret r, _ => .ret r
  | .ask q k, own => (ownAnswer a own q).withTrace.bind fun r => simulate a (k r.1) (own ++ r.2)

theorem atMost_simulate {A : QueryAlg ((Σ i, Query (len i)) ⊕ K) Bitstring α} {t : ℕ} (h : A.AtMost t)
    (a : Announcement len) (own : Entries len K) : (simulate a A own).AtMost (3 * t) := by
  induction A generalizing t own with
  | ret r => exact QueryAlg.atMost_ret r
  | ask q k ih =>
    obtain _ | t := t
    · exact h.elim
    have three : (ownAnswer a own q).AtMost 3 := by rcases q with ⟨i, ⟨_ | u, x⟩ | _ | _⟩ | v <;> simp [ownAnswer, read]
    exact (three.withTrace.bind fun r => ih r.1 (h _) _).mono (by omega)

/-- Whoever has produced a reply has touched both the reply and its request. -/
def TouchesReplies (l : Entries len K) : Prop :=
  ∀ i u w y, Shows l i (some u) w y → .word i none u ∈ items l ∧ .word i (some u) y ∈ items l

theorem touchesReplies_nil : TouchesReplies ([] : Entries len K) := by simp [TouchesReplies, Shows]

theorem TouchesReplies.append {l l' : Entries len K} (h : TouchesReplies l) (h' : TouchesReplies l') :
    TouchesReplies (l ++ l') := by
  intro i u w y mem
  rw [items_append]
  exact (List.mem_append.1 mem).elim (fun mem => (h i u w y mem).imp .inl .inl)
    fun mem => (h' i u w y mem).imp .inr .inr

theorem touchesReplies_simulate (a : Announcement len) (A : QueryAlg ((Σ i, Query (len i)) ⊕ K) Bitstring α)
    (own : Entries len K) (ω : Item len K → Bitstring) : TouchesReplies ((simulate a A own).trace ω) := by
  induction A generalizing own with
  | ret r => exact touchesReplies_nil
  | ask q k ih =>
    rw [simulate, QueryAlg.trace_bind]
    refine .append (fun i u w y mem => ?_) (ih _ _)
    rw [QueryAlg.trace, QueryAlg.asked_withTrace] at mem ⊢
    obtain ⟨asked, value⟩ := QueryAlg.mem_trace.1 mem
    obtain rfl : q = .inl ⟨i, .msg (some u) w⟩ := by
      rcases q with ⟨i', ⟨_ | u', x⟩ | _ | _⟩ | v <;> simp [ownAnswer, read] at asked <;>
        obtain ⟨rfl, τ, x⟩ := asked <;> cases τ <;> cases x <;> rfl
    simp [ownAnswer, read, show ω (.cell i (some u) w) = List.ofFn y from value, -List.ofFn_succ]

/-! ## The augmented execution -/

/-- A protocol with few queries, at one security parameter, and a division of the candidates between the parties. -/
structure Setup (len : ι → ℕ) (K : Type) (s : Shape) where
  owner : ι → Party
  protocol : World len × (K → Bool) → OT s
  κ : ℕ
  t : ℕ
  pos : 0 < t
  few : FewQueries protocol κ t

namespace Setup
variable (S : Setup len K s)

theorem exists_program (v : View) : ∃ A : QueryAlg ((Σ i, Query (len i)) ⊕ K) Bitstring Bitstring, A.AtMost S.t ∧
    (s.Allows S.κ v → ∀ w, A.run (withHash (fun _ => False) w) =
      if v.messages.length < s.messages S.κ then List.ofFn ((S.protocol w).next v) else [(S.protocol w).output v]) := by
  by_cases allowed : s.Allows S.κ v
  · simp only [allowed, true_imp_iff]
    split_ifs
    exacts [(S.few.next v allowed).map List.ofFn, (S.few.output v allowed).map ([·])]
  · exact ⟨.ret [], QueryAlg.atMost_ret _, (absurd · allowed)⟩

/-- The program with which a party computes its next message, or after the last message its output. -/
def program (v : View) : QueryAlg ((Σ i, Query (len i)) ⊕ K) Bitstring Bitstring := (S.exists_program v).choose

theorem atMost_program (v : View) : (S.program v).AtMost S.t := (S.exists_program v).choose_spec.1

theorem run_program {v : View} (h : s.Allows S.κ v) (w : World len × (K → Bool)) :
    (S.program v).run (withHash (fun _ => False) w) =
      if v.messages.length < s.messages S.κ then List.ofFn ((S.protocol w).next v) else [(S.protocol w).output v] :=
  (S.exists_program v).choose_spec.2 h w

variable [Finite ι] [Finite K]

/-- The augmented execution of the protocol. -/
def conversation : Conversation (Item len K) Bitstring Bitstring (Announcement len)
    ((Bool → Bool) × Tape (s.tape S.κ)) (Bool × Tape (s.tape S.κ)) where
  secretA := unif _
  secretB := unif _
  values := law idealValues
  rounds := s.messages S.κ
  moveA a σ := simulate σ.announced (S.program ⟨S.κ, [a.1 false, a.1 true], List.ofFn a.2, σ.messages⟩)
  moveB b σ := simulate σ.announced (S.program ⟨S.κ, [b.1], List.ofFn b.2, σ.messages⟩)
  announce := announce S.owner
  t := 3 * S.t

theorem move_eq (e : Inputs (s.tape S.κ)) (p : Party)
    (σ : History (Item len K) Bitstring Bitstring (Announcement len)) :
    S.conversation.move e p σ = simulate σ.announced (S.program (e.view S.κ p σ.messages)) := by
  cases p <;> rfl

theorem admissible : S.conversation.Admissible where
  pos := Nat.mul_pos (by omega) S.pos
  independent := independent_idealValues
  rounds := S.few.messages.trans (Nat.le_mul_of_pos_left _ (by omega))
  touches e p σ own := S.move_eq e p σ ▸ atMost_simulate (S.atMost_program _) _ own
  rectangle := announce_rectangle S.owner

theorem touchesReplies_state (i : ℕ) (r) (p : Party) : TouchesReplies ((S.conversation.state i r).memory p) := by
  induction i with
  | zero => exact touchesReplies_nil
  | succ i ih =>
    rw [Conversation.state_succ]
    cases S.conversation.step i r with
    | move =>
      simp only [Conversation.advance, Conversation.afterMove, Conversation.nextMove, move_eq]
      split_ifs
      exacts [ih.append (touchesReplies_simulate _ _ _ _), ih]
    | _ => exact ih

end Setup
end OTCombiners
