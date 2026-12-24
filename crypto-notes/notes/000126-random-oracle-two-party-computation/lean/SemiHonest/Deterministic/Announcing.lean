import SemiHonest.Deterministic.Learner.Independence
import SemiHonest.Deterministic.Tests

/-!
# A protocol as a conversation

This file puts a protocol into the symmetric form that the learner works on, and says what correctness and privacy mean there.
After the protocol's own messages comes one more, in which the next speaker announces its output. (The paper appends the output
to the last message instead.)
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Cryptography

section Party
variable {Z V M X O W : Type} [Nonempty M] (p : Party Z V M X O) (turn R : ℕ) (tag : O → W) (x : X) (r : p.Tape)

/-- Follow the protocol for `R` messages, and then announce the output. -/
def announce (h : List (M × Option W)) : QueryAlg Z V (M × Option W) :=
  if h.length % 2 = turn ∧ h.length < R then (p.say x r (h.map Prod.fst)).map (·, none)
  else if h.length = R then (p.output x r (h.map Prod.fst)).map fun o => (Classical.arbitrary M, some (tag o))
  else .ret (Classical.arbitrary M, none)

/-- Cut or extend a list of messages to the length `R`. -/
abbrev resize (t : List M) : List M := t.takeD R (Classical.arbitrary M)

theorem take_resize : ∀ {n R : ℕ} {t : List M}, n ≤ R → n ≤ t.length → (resize R t).take n = t.take n
  | 0, _, _, _, _ => rfl
  | _ + 1, _ + 1, m :: _, le, le' => congrArg (m :: ·) (take_resize (Nat.le_of_succ_le_succ le) (Nat.le_of_succ_le_succ le'))

theorem asked_announce {h : List (M × Option W)} {n : ℕ} (le : n ≤ h.length) {H : Z → V} {z : Z}
    (hz : z ∈ (announce p turn R tag x r (h.take n)).asked H) : z ∈ p.asked turn x r (resize R (h.map Prod.fst)) H := by
  have take (le' : n ≤ R) : (resize R (h.map Prod.fst)).take n = (h.take n).map Prod.fst := by
    rw [take_resize le' (by simpa), List.map_take]
  simp only [announce, List.length_take, Nat.min_eq_left le] at hz
  simp only [Party.asked, List.mem_append, List.mem_flatMap, List.mem_range]
  split_ifs at hz with speaks last
  · exact .inl ⟨n, by simpa using speaks.2, by rw [ite_eq_left speaks.1, take speaks.2.le]; simpa using hz⟩
  · rw [← take last.le, List.take_of_length_le (by simp [last])] at hz
    exact .inr (by simpa using hz)
  · simp at hz

end Party

variable {X Y OA OB : Type} (P : Protocol X Y OA OB)

/-- Alice's input and tape, or Bob's. -/
abbrev Secret := (X × P.alice.Tape) ⊕ (Y × P.bob.Tape)

/-- A message of the protocol, or the announcement of an output. -/
abbrev Utterance := P.Message × Option (OA ⊕ OB)

/-- The secret of the party `i`, when it takes its input from the cell `e`. -/
def secret : Bool → X × Y → Law (Secret P)
  | false, e => P.alice.tape.map fun r => .inl (e.1, r)
  | true, e => P.bob.tape.map fun s => .inr (e.2, s)

theorem SameInput.secret_eq {i : Bool} {e e' : X × Y} (same : SameInput i e e') : secret P i e = secret P i e' := by
  cases i <;> simp_all [secret, SameInput]

/-- What the party `i` should output in the cell `e`. -/
def value (fA : X → Y → OA) (fB : X → Y → OB) : Bool → X × Y → OA ⊕ OB
  | false, e => .inl (fA e.1 e.2)
  | true, e => .inr (fB e.1 e.2)

theorem nonempty_message [Nonempty X] : Nonempty P.Message :=
  P.alice.tape.nonempty.map fun r => (P.alice.say (Classical.arbitrary X) r []).run fun _ _ => false

variable [Nonempty P.Message]

def announcing : Conversation P.Point (Word P.width) (Secret P) (Utterance P) where
  next
  | .inl a => announce P.alice 0 P.messages .inl a.1 a.2
  | .inr b => announce P.bob 1 P.messages .inr b.1 b.2

/-- The last message, when the outputs are `o`. -/
def announcement (o : OA × OB) : Utterance P :=
  (Classical.arbitrary _, some (if P.messages % 2 = 0 then .inl o.1 else .inr o.2))

/-- A party computes its output, without announcing it. -/
def output (h : List (Utterance P)) : Secret P → QueryAlg P.Point (Word P.width) (OA ⊕ OB)
  | .inl a => (P.alice.output a.1 a.2 (resize P.messages (h.map Prod.fst))).map .inl
  | .inr b => (P.bob.output b.1 b.2 (resize P.messages (h.map Prod.fst))).map .inr

theorem few_announcing {k : ℕ} (few : P.QueriesAtMost k) :
    (announcing P).QueriesAtMost k ∧ ∀ h a H, #((output P h a).asked H).toFinset ≤ k := by
  have card {D : Finset P.Point} {l : List P.Point} (le : Nat.card {z // z ∈ l} ≤ k) (sub : ∀ z ∈ D, z ∈ l) : #D ≤ k :=
    (Nat.card_eq_finsetCard D).ge.trans ((Nat.card_mono l.finite_toSet (s := (D : Set P.Point)) sub).trans le)
  have few (h : List (Utterance P)) (H) := few H (resize P.messages (h.map Prod.fst)) (List.takeD_length ..)
  constructor
  · rintro i (a | b) h H
    · refine card ((few h H).1 a.1 a.2) fun z hz => ?_
      obtain ⟨n, lt, -, hz⟩ := (Conversation.mem_queries ..).1 hz
      exact asked_announce _ _ _ _ _ _ lt.le hz
    · refine card ((few h H).2 b.1 b.2) fun z hz => ?_
      obtain ⟨n, lt, -, hz⟩ := (Conversation.mem_queries ..).1 hz
      exact asked_announce _ _ _ _ _ _ lt.le hz
  · rintro h (a | b) H
    · exact card ((few h H).1 a.1 a.2) fun z hz => List.mem_append_right _ (by simpa [output] using hz)
    · exact card ((few h H).2 b.1 b.2) fun z hz => List.mem_append_right _ (by simpa [output] using hz)

theorem length_history (H x r y s) (n : ℕ) : (P.history H x r y s n).length = n := by
  induction n <;> simp [Protocol.history, *]

theorem history_announcing (H x r y s) {n : ℕ} (le : n ≤ P.messages) :
    (announcing P).history false (.inl (x, r)) (.inr (y, s)) H n = (P.history H x r y s n).map (·, none) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Conversation.history, ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;>
      simp [Protocol.history, speaker, announcing, announce, length_history, e, show n < P.messages from le, Function.comp_def]

theorem history_announcing_succ (H x r y s) :
    (announcing P).history false (.inl (x, r)) (.inr (y, s)) H (P.messages + 1) =
      let t := P.history H x r y s P.messages
      t.map (·, none) ++ [announcement P ((P.alice.output x r t).run H, (P.bob.output y s t).run H)] := by
  rw [Conversation.history, history_announcing P _ _ _ _ _ le_rfl]
  rcases Nat.mod_two_eq_zero_or_one P.messages with e | e <;>
    simp [speaker, announcing, announce, announcement, length_history, e, Function.comp_def]

variable [Fintype P.Point]

/-- The first `t` messages on the inputs in the cell `e`, from the point of view of the party `i`. -/
abbrev playOn (i : Bool) (e : X × Y) (t : ℕ) := play (announcing P) i (secret P i e) (secret P (!i) e) t

/-- The secret of the party `i`, which is part of its view. -/
def secretIn (w : P.Execution) : Bool → Secret P
  | false => .inl (w.viewA.input, w.viewA.tape)
  | true => .inr (w.viewB.input, w.viewB.tape)

/-- The conversation is an execution of the protocol, followed by the announcement. -/
theorem ex_playOn (i : Bool) (e : X × Y) (D : Secret P → List (Utterance P) → P.Oracle → ℝ) :
    ((playOn P i e P.messages).ex fun w => D w.own w.messages w.oracle) =
      ((P.execute e.1 e.2).ex fun w => D (secretIn P w i) (w.transcript.map (·, none)) w.oracle) ∧
    ((playOn P i e (P.messages + 1)).ex fun w => D w.own w.messages w.oracle) =
      (P.execute e.1 e.2).ex fun w => D (secretIn P w i) (w.transcript.map (·, none) ++ [announcement P w.outputs]) w.oracle := by
  have alice (t φ) : (playOn P false e t).ex φ = (unif P.Oracle).ex fun H => P.alice.tape.ex fun r => P.bob.tape.ex fun s =>
      φ ⟨.inl (e.1, r), .inr (e.2, s), (announcing P).history false (.inl (e.1, r)) (.inr (e.2, s)) H t, H⟩ := by
    simp only [playOn, play, secret, Bool.not_false, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm (unif P.Oracle)]
    exact Law.ex_congr _ fun r => Law.ex_comm _ _ _
  have bob (t φ) : (playOn P true e t).ex φ = (playOn P false e t).ex fun w => φ ⟨w.other, w.own, w.messages, w.oracle⟩ :=
    ex_play_swap _ false _ _ t φ
  cases i <;> simp only [bob, alice, history_announcing_succ, history_announcing P _ _ _ _ _ le_rfl] <;> exact ⟨rfl, rfl⟩

variable {P} {dom : Set (X × Y)} {fA : X → Y → OA} {fB : X → Y → OB} {T : ℕ} {ε : ℝ} {i : Bool} {e e' : X × Y}
  {D : Secret P → List (Utterance P) → P.Oracle → ℝ}

/-- Correctness, for the party `i`. -/
theorem pr_output_ne_le (correct : P.Correct dom fA fB ε) (i : Bool) (he : e ∈ dom) :
    ((playOn P i e P.messages).pr fun w => (output P w.messages w.own).run w.oracle ≠ value fA fB i e) ≤ ε := by
  rw [Law.pr_eq, (ex_playOn P i e fun a h H => if (output P h a).run H ≠ value fA fB i e then 1 else 0).1, ← Law.pr_eq]
  refine le_trans (Law.pr_mono_support _ fun w hw => ?_) (correct e.1 e.2 he)
  simp only [Protocol.execute, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, mem_singleton] at hw
  obtain ⟨H, -, r, -, s, -, rfl⟩ := hw
  have same : resize P.messages (P.history H e.1 r e.2 s P.messages) = P.history H e.1 r e.2 s P.messages := by
    simp [List.takeD_eq_take, length_history]
  cases i <;> simp +contextual [secretIn, output, value, Party.view, Function.comp_def, same]

/-- Privacy, against the party `i`. -/
theorem private_playOn (privacy : P.Private dom fA fB T ε) (he : e ∈ dom) (he' : e' ∈ dom) (input : SameInput i e e')
    (same : value fA fB i e = value fA fB i e') (cheap : ∀ a h, CheapTest T (D a h)) :
    |((playOn P i e P.messages).ex fun w => D w.own w.messages w.oracle) -
      (playOn P i e' P.messages).ex fun w => D w.own w.messages w.oracle| ≤ ε := by
  rw [(ex_playOn P i e D).1, (ex_playOn P i e' D).1]
  obtain ⟨x, y⟩ := e
  obtain ⟨x', y'⟩ := e'
  cases i
  · obtain rfl : x = x' := input
    exact (privacy.1 x y y' he he' (Sum.inl.inj same)).test
      fun v => cheap (.inl (v.input, v.tape)) (v.transcript.map (·, none))
  · obtain rfl : y = y' := input
    exact (privacy.2 x x' y he he' (Sum.inr.inj same)).test
      fun v => cheap (.inr (v.input, v.tape)) (v.transcript.map (·, none))

/-- When the output is common, announcing it tells the other party almost nothing. -/
theorem private_announcing {O : Type} {P : Protocol X Y O O} [Nonempty P.Message] [Fintype P.Point] {f : X → Y → O}
    (correct : P.Correct dom f f ε) (privacy : P.Private dom f f T ε) (adjacent : Adjacent dom f i e e')
    {D : Secret P → List (Utterance P) → P.Oracle → ℝ} (cheap : ∀ a h, CheapTest T (D a h)) :
    |((playOn P i e (P.messages + 1)).ex fun w => D w.own w.messages w.oracle) -
      (playOn P i e' (P.messages + 1)).ex fun w => D w.own w.messages w.oracle| ≤ 3 * ε := by
  have known {e} (he : e ∈ dom) : |((playOn P i e (P.messages + 1)).ex fun w => D w.own w.messages w.oracle) -
      (playOn P i e P.messages).ex fun w => D w.own (w.messages ++ [announcement P (f e.1 e.2, f e.1 e.2)]) w.oracle| ≤ ε := by
    rw [(ex_playOn P i e D).2, (ex_playOn P i e fun a h => D a (h ++ [announcement P (f e.1 e.2, f e.1 e.2)])).1]
    refine (Law.abs_ex_sub_le _ fun w => ?_).trans ((Law.pr_eq _ _).ge.trans (correct e.1 e.2 he))
    split_ifs with wrong
    · exact abs_sub_le_of_nonneg_of_le ((cheap _ _).nonneg _) ((cheap _ _).le_one _) ((cheap _ _).nonneg _) ((cheap _ _).le_one _)
    · simp [not_not.1 wrong]
  have before := private_playOn privacy adjacent.left adjacent.right adjacent.input
    (by cases i <;> simp [value, adjacent.value]) fun a h => cheap a (h ++ [announcement P (f e.1 e.2, f e.1 e.2)])
  have left := known adjacent.left
  have right := known adjacent.right
  rw [← adjacent.value] at right
  rw [abs_le] at before left right ⊢
  constructor <;> linarith

end SemiHonest.Deterministic
