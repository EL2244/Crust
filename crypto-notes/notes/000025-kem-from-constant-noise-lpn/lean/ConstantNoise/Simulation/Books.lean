import ConstantNoise.Simulation.Chains
import ConstantNoise.Simulation.Messages
import ConstantNoise.Simulation.Traces

/-!
# The simulation with a fixed oracle

If the whole oracle `H` is drawn in advance, the books are a function of the attacker's queries. This file shows what
they then contain.
-/

noncomputable section
namespace ConstantNoise
open Classical
variable (H : Hash) (matrixOf : Str 256 → KeyMatrix)

/-- The books after a query for the chain input `x`. -/
def Books.step (b : Books) (x : ChainInput) : Books :=
  if b.IsNext x then
    let b := b.advance x.chain (H.get (.chain x))
    if b.Evaluated x.1 then b.store matrixOf x.1 (randomness H (b.slow x.1).1 (b.slow x.1).2.2.1) else b
  else b

/-- The books after a history of queries. -/
def booksAfter : List Query → Books
  | [] => .empty
  | q :: earlier => q.chainInput.elim (booksAfter earlier) ((booksAfter earlier).step H matrixOf)

/-- The answers of the simulation. It uses no secret key. -/
def simulatedAnswer {U c : ℕ} (setup : Setup U c) (earlier : List Query) : Query → Tape
  | .hash f x j => f.block (H f x) (j - 1)
  | .decaps ν ct => if h : ν < U then flagged ((booksAfter H setup.matrixOf earlier).lookup (setup.hash ⟨ν, h⟩) ct) else 0
  | .challenge ν t => if h : ν < U ∧ t < c then flagged (setup.challenge (⟨ν, h.1⟩, ⟨t, h.2⟩)) else 0

/-- The query `q` is the one for step `j` of the chain. -/
def IsStep (ch : Chain) (j : ℕ) (q : Query) : Prop := q.chainInput = some (H.stepInput ch j)

/-- The attacker has asked for step `j` of the chain. -/
def Asked (ch : Chain) (j : ℕ) (history : List Query) : Prop := ∃ q ∈ history, IsStep H ch j q

/-- **An early query**: the attacker asks for a step of a chain without having received the link that enters it. -/
def Early (history : List Query) : Prop :=
  ∃ ch j, j + 1 < chainLength ch.2 ∧ Before (IsStep H ch j) (fun _ => IsStep H ch (j + 1)) history

variable {H} in
theorem Asked.later {ch : Chain} {j : ℕ} {earlier history : List Query} (h : Asked H ch j earlier)
    (suffix : earlier <:+ history) : Asked H ch j history := h.imp fun _ => And.imp_left (suffix.subset ·)

variable {H} in
/-- If a step has just been asked for the first time, then the latest query is the one for it. -/
theorem Asked.latest {ch : Chain} {j : ℕ} {earlier : List Query} {q : Query} (h : Asked H ch j (q :: earlier))
    (new : ¬ Asked H ch j earlier) : IsStep H ch j q := by
  obtain ⟨p, mem, step⟩ := h
  rwa [← (List.mem_cons.1 mem).resolve_right fun mem => new ⟨p, mem, step⟩]

variable {H} in
theorem Early.later {earlier history : List Query} (h : Early H earlier) (suffix : earlier <:+ history) : Early H history :=
  let ⟨ch, j, lt, early⟩ := h
  ⟨ch, j, lt, Happens.later early suffix⟩

/-! ## Two invariants of the books -/

namespace Books

/-- The counters follow the attacker along the true chains. -/
structure Follows (b : Books) (history : List Query) : Prop where
  count_le : ∀ ch, b.count ch ≤ chainLength ch.2
  last_eq : ∀ ch, b.last ch = chainBlock H ch.1 ch.2 (b.count ch)
  asked : ∀ ch, ∀ j < b.count ch, Asked H ch j history
  tally : ∃ done : Finset Chain, (∀ ch, ch ∈ done ↔ b.Complete ch) ∧
    ∀ salt, b.tally salt = (done.filter fun ch => (messageParts ch.1).2.1 = salt).card % 2 ^ 128

/-- Under (h, salt, τ) lies the encryption of an evaluated input with these strings, if there is one. -/
def Stores (b : Books) : Prop :=
  ∀ h salt τ,
    (b.2.2 (h, salt, τ) = none ∧ ∀ m, b.Evaluated (messageInput h salt m) → ConstantNoise.tag H (messageInput h salt m) ≠ τ) ∨
    ∃ m, b.Evaluated (messageInput h salt m) ∧ ConstantNoise.tag H (messageInput h salt m) = τ ∧
      b.2.2 (h, salt, τ) = encryptWith H (matrixOf h) h salt m

variable {H matrixOf} {b : Books} {ch : Chain} {x : ChainInput} {q : Query} {history : List Query}

theorem count_empty (ch : Chain) : empty.count ch = 0 := by simp [count, empty, num]

theorem not_complete_empty (ch : Chain) : ¬ empty.Complete ch := by
  have := le_chainLength ch.2
  rw [Complete, count_empty]; omega

theorem count_advance (lt : b.count ch < chainLength ch.2) (block : Str 1088) (ch' : Chain) :
    (b.advance ch block).count ch' = if ch' = ch then b.count ch + 1 else b.count ch' := by
  have := chainLength_le ch.2
  have small : num (b.1 ch).1 + 1 < 2 ^ 32 := by rw [count] at lt; omega
  split_ifs with e
  · simp only [e, count, advance, Function.update_self, Complexity.num_bin small]
  · simp only [count, advance, Function.update_of_ne e]

theorem stored_advance (block : Str 1088) : (b.advance ch block).2.2 = b.2.2 := by
  obtain ⟨progress, tally, e⟩ : ∃ progress tally, b.advance ch block = (progress, tally, b.2.2) := ⟨_, _, rfl⟩
  rw [e]

/-- Storing a ciphertext changes only the third table. -/
theorem store_eq (b : Books) (matrixOf : Str 256 → KeyMatrix) (ξ ρ) : ∃ table, b.store matrixOf ξ ρ = (b.1, b.2.1, table) :=
  ⟨_, rfl⟩

theorem count_store (b : Books) (ξ ρ) (ch : Chain) : (b.store matrixOf ξ ρ).count ch = b.count ch := by
  obtain ⟨table, e⟩ := b.store_eq matrixOf ξ ρ
  rw [e, count, count]

theorem Follows.store (h : b.Follows H history) (ξ ρ) : (b.store matrixOf ξ ρ).Follows H history := by
  obtain ⟨table, e⟩ := b.store_eq matrixOf ξ ρ
  rw [e]
  exact ⟨h.count_le, h.last_eq, h.asked, h.tally⟩

theorem last_advance (block : Str 1088) (ch' : Chain) :
    (b.advance ch block).last ch' = if ch' = ch then block else b.last ch' := by
  simp only [last, advance, Function.update_apply, apply_ite Prod.snd]

theorem complete_advance (lt : b.count ch < chainLength ch.2) (block : Str 1088) (ch' : Chain) :
    (b.advance ch block).Complete ch' ↔ (ch' = ch ∧ b.count ch + 1 = chainLength ch.2) ∨ b.Complete ch' := by
  rw [Complete, count_advance lt, Complete]
  by_cases e : ch' = ch <;> simp [e, lt.ne]

theorem count_step (ch : Chain) :
    (b.step H matrixOf x).count ch = if b.IsNext x ∧ ch = x.chain then b.count ch + 1 else b.count ch := by
  by_cases next : b.IsNext x
  · have advanced : (b.step H matrixOf x).count ch = (b.advance x.chain (H.get (.chain x))).count ch := by
      simp only [step, ite_eq_left next]
      split_ifs <;> simp only [count_store]
    rw [advanced, count_advance next.1]
    by_cases e : ch = x.chain <;> simp only [e, next, and_true, and_false, ite_true, ite_false]
  · simp only [step, next, false_and, ite_false]

theorem Follows.cons (h : b.Follows H history) (q : Query) : b.Follows H (q :: history) :=
  ⟨h.count_le, h.last_eq, fun ch j lt => (h.asked ch j lt).later (List.suffix_cons _ _), h.tally⟩

theorem Follows.advance (h : b.Follows H history) (next : b.IsNext x) (form : q.chainInput = some x) :
    (b.advance x.chain (H.get (.chain x))).Follows H (q :: history) := by
  have input : x = H.stepInput x.chain (b.count x.chain) := by rw [Hash.stepInput, ← h.last_eq]; exact next.2
  refine ⟨fun ch => ?_, fun ch => ?_, fun ch j lt => ?_, ?_⟩
  · rw [count_advance next.1]
    split_ifs with e
    · rw [e]; exact next.1
    · exact h.count_le ch
  · rw [last_advance, count_advance next.1]
    split_ifs with e
    · rw [e, chainBlock_succ, ← input]
    · exact h.last_eq ch
  · by_cases old : j < b.count ch
    · exact (h.cons q).asked ch j old
    rw [count_advance next.1] at lt
    split_ifs at lt with e
    · subst e
      exact ⟨q, List.mem_cons_self, by rw [IsStep, show j = b.count x.chain by omega, ← input, form]⟩
    · exact absurd lt old
  · obtain ⟨done, mem, tally⟩ := h.tally
    simp only [complete_advance next.1, ← mem]
    by_cases ends : b.count x.chain + 1 = chainLength x.chain.2
    · have new : x.chain ∉ done := fun h => next.1.ne ((mem _).1 h)
      refine ⟨insert x.chain done, fun ch => by rw [Finset.mem_insert, and_iff_left ends], fun salt => ?_⟩
      rw [Books.tally, Books.advance, ite_eq_left ends, Finset.filter_insert]
      dsimp only
      split_ifs with e
      · rw [e, Function.update_self, Complexity.num_bin_eq_mod, tally,
          Finset.card_insert_of_notMem fun h => new (Finset.mem_filter.1 h).1, Nat.mod_add_mod]
      · rw [Function.update_of_ne (Ne.symm e)]; exact tally salt
    · refine ⟨done, fun ch => by simp only [ends, and_false, false_or], fun salt => ?_⟩
      rw [Books.tally, Books.advance, ite_eq_right ends]; exact tally salt

/-- The books hold the true values of Tag and Slow for an evaluated input. -/
theorem Follows.evaluated (h : b.Follows H history) {ξ : Str 704} (done : b.Evaluated ξ) :
    b.tag ξ = ConstantNoise.tag H ξ ∧ b.slow ξ = slowParts H ξ := by
  have ends (i) : b.last (ξ, i) = chainEnd H ξ i := by rw [h.last_eq, done i, chainEnd]
  simp only [tag, slow, ends, ConstantNoise.tag, slowParts, ConstantNoise.slow, and_self]

theorem Stores.step (stores : b.Stores H matrixOf) (follows : b.Follows H history) (form : q.chainInput = some x) :
    (b.step H matrixOf x).Stores H matrixOf := by
  by_cases next : b.IsNext x
  swap
  · rwa [Books.step, ite_eq_right next]
  replace follows := follows.advance next form
  have complete := complete_advance next.1 (H.get (.chain x))
  have table := stored_advance (b := b) (ch := x.chain) (H.get (.chain x))
  simp only [Books.step, ite_eq_left next]
  generalize b.advance x.chain (H.get (.chain x)) = b' at follows complete table
  -- The only input that can become evaluated is that of the query.
  have stays (ξ) (done : b.Evaluated ξ) : b'.Evaluated ξ := fun i => (complete _).2 (.inr (done i))
  have old (ξ) (ne : ξ ≠ x.1) (done : b'.Evaluated ξ) : b.Evaluated ξ := fun i =>
    ((complete _).1 (done i)).resolve_left fun e => ne (congrArg Prod.fst e.1)
  have same (ρ ξ) : (if b'.Evaluated x.1 then b'.store matrixOf x.1 ρ else b').Evaluated ξ ↔ b'.Evaluated ξ := by
    split_ifs <;> simp only [Evaluated, Complete, count_store]
  intro h salt τ
  simp only [same]
  by_cases new : ∃ m, x.1 = messageInput h salt m ∧ b'.Evaluated x.1 ∧ ConstantNoise.tag H x.1 = τ
  · -- This entry of the table is written now.
    obtain ⟨m, e, done, tag⟩ := new
    rw [e] at done tag ⊢
    refine .inr ⟨m, done, tag, ?_⟩
    simp only [ite_eq_left done, Books.store, messageParts_messageInput, ite_true, follows.evaluated done, tag, Function.update_self,
      encryptWith]
  · -- Any other entry is as before, and so are the evaluated inputs that belong to it.
    have kept (ρ) : (if b'.Evaluated x.1 then b'.store matrixOf x.1 ρ else b').2.2 (h, salt, τ) = b.2.2 (h, salt, τ) := by
      rw [← table]
      split_ifs with done
      · simp only [Books.store]
        split_ifs with valid
        · refine Function.update_of_ne (fun e => ?_) _ _
          simp only [Prod.mk.injEq] at e
          exact new ⟨(messageParts x.1).2.2, by rw [e.1, e.2.1]; exact valid, done,
            by rw [e.2.2, (follows.evaluated done).1]⟩
        · rfl
      · rfl
    rw [kept]
    refine (stores h salt τ).imp (And.imp_right fun none m done tag => ?_) (Exists.imp fun m => And.imp_left (stays _))
    exact none m (old _ (fun e => new ⟨m, e.symm, e ▸ done, e ▸ tag⟩) done) tag

end Books

theorem booksAfter_follows (history : List Query) : (booksAfter H matrixOf history).Follows H history := by
  induction history with
  | nil =>
    refine ⟨fun ch => (Books.count_empty ch).trans_le (Nat.zero_le _), fun ch => by rw [booksAfter, Books.count_empty]; rfl,
      fun ch j lt => ?_, ∅, fun ch => ?_, fun salt => ?_⟩
    · rw [booksAfter, Books.count_empty] at lt; omega
    · exact iff_of_false (Finset.notMem_empty _) (Books.not_complete_empty ch)
    · simp [booksAfter, Books.tally, Books.empty, num]
  | cons q earlier ih =>
    rw [booksAfter]
    cases form : q.chainInput with
    | none => exact ih.cons q
    | some x =>
      simp only [Option.elim_some, Books.step]
      split_ifs with next
      · exact (ih.advance next form).store _ _
      · exact ih.advance next form
      · exact ih.cons q

theorem booksAfter_stores (history : List Query) : (booksAfter H matrixOf history).Stores H matrixOf := by
  induction history with
  | nil => exact fun h salt τ => .inl ⟨rfl, fun m done => absurd (done 0) (Books.not_complete_empty _)⟩
  | cons q earlier ih =>
    rw [booksAfter]
    cases form : q.chainInput with
    | none => exact ih
    | some x => exact ih.step (booksAfter_follows H matrixOf earlier) form

/-! ## What the attacker has seen -/

variable {H}

/-- Unless a query is early, the counters miss nothing. -/
theorem lt_count_of_asked {history : List Query} (orderly : ¬ Early H history) {ch : Chain} {j : ℕ}
    (lt : j < chainLength ch.2) (asked : Asked H ch j history) : j < (booksAfter H matrixOf history).count ch := by
  induction history generalizing j with
  | nil => obtain ⟨_, mem, -⟩ := asked; cases mem
  | cons q earlier ih =>
    replace ih {j} := @ih (fun early => orderly (early.later (List.suffix_cons _ _))) j
    by_cases old : j < (booksAfter H matrixOf earlier).count ch
    · rw [booksAfter]
      cases q.chainInput with
      | none => exact old
      | some x => rw [Option.elim_some, Books.count_step]; split_ifs <;> omega
    have step : IsStep H ch j q := asked.latest fun asked => old (ih lt asked)
    have count : (booksAfter H matrixOf earlier).count ch = j := by
      cases j with
      | zero => omega
      | succ j =>
        have := ih (j := j) (by omega) (not_not.1 fun no => orderly ⟨ch, j, lt, Happens.now ⟨no, step⟩⟩)
        omega
    have chain : (H.stepInput ch j).chain = ch := Chain.chain_input lt _
    have next : (booksAfter H matrixOf earlier).IsNext (H.stepInput ch j) := by
      rw [Books.IsNext, chain, (booksAfter_follows H matrixOf earlier).last_eq, count]
      exact ⟨lt, rfl⟩
    rw [booksAfter, show q.chainInput = _ from step, Option.elim_some, Books.count_step, ite_eq_left ⟨next, chain.symm⟩]
    omega

/-- So the attacker sees the end of a chain only by completing the chain. -/
theorem complete_of_asked {history : List Query} (orderly : ¬ Early H history) {ξ : Str 704} {i : Fin 9}
    (asked : Asked H (ξ, i) (lastStep i) history) : (booksAfter H matrixOf history).Complete (ξ, i) :=
  le_antisymm ((booksAfter_follows H matrixOf history).count_le _)
    ((lastStep_succ i).ge.trans (lt_count_of_asked matrixOf orderly (lastStep_lt i) asked))

variable {matrixOf} in
theorem asked_of_complete {history : List Query} {ch : Chain} (done : (booksAfter H matrixOf history).Complete ch) {j : ℕ}
    (lt : j < chainLength ch.2) : Asked H ch j history :=
  (booksAfter_follows H matrixOf history).asked ch j (lt.trans_eq (Eq.symm done))

/-- A block that the attacker has not asked for has no influence on the answers. -/
theorem simulatedAnswer_withBlock {U c : ℕ} (setup : Setup U c) {ch : Chain} {j : ℕ} (v : Str 1088) (earlier : List Query)
    (q : Query) (fresh : ¬ Asked H ch j (q :: earlier)) :
    simulatedAnswer (H.withBlock ch j v) setup earlier q = simulatedAnswer H setup earlier q := by
  have differs := withBlock_differs H v ch j
  have books (history) (fresh : ¬ Asked H ch j history) :
      booksAfter (H.withBlock ch j v) setup.matrixOf history = booksAfter H setup.matrixOf history := by
    induction history with
    | nil => rfl
    | cons q earlier ih =>
      rw [booksAfter, booksAfter, ih fun asked => fresh (asked.later (List.suffix_cons _ _))]
      cases form : q.chainInput with
      | none => simp only [Option.elim_none]
      | some x =>
        have other := differs.output (u := .chain x) fun e =>
          fresh ⟨q, List.mem_cons_self, form.trans (congrArg some (Use.chain.inj e))⟩
        have random (r₀ rnd) := differs.randomness (r₀ := r₀) (rnd := rnd) fun u used e => by rwa [e] at used
        simp only [Option.elim_some, Books.step, Hash.get, other, random]
  cases q with
  | hash f x i =>
    exact differs.block (fun u e _ _ => ⟨_, e⟩) fun y form e =>
      fresh ⟨_, List.mem_cons_self, form.trans (congrArg some (Use.chain.inj e))⟩
  | decaps ν ct => simp only [simulatedAnswer, books earlier fun asked => fresh (asked.later (List.suffix_cons _ _))]
  | challenge ν t => simp only [simulatedAnswer]

end ConstantNoise
