import Shared.Cryptography.Ideal.Basic
import MerkleOptimal.Views.Executions

/-!
# Cutting phases into steps

A protocol runs in *phases*. In each, one party runs a query algorithm and then perhaps sends a message. We give every
phase `Q_A + Q_B + 1` steps, so that its length tells Eve nothing. The party asks one new query in each step until it
has finished, and its message goes out in the last step. All other steps carry the empty message `none`.
-/

noncomputable section
namespace MerkleOptimal
open Finset Cryptography

variable {Q E C M K α : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]

/-! ## Running an algorithm on the entries that a party has -/

namespace Oracle
variable (O : Oracle Q E)

/-- Answer queries from the entries `F`, and arbitrarily where they give no answer. -/
def lookup (F : Finset E) : Q → E :=
  have := O.law.nonempty
  (Classical.epsilon fun h : Table O.answers => F ⊆ h.entries).entry

/-- The first query of an algorithm that the entries `F` do not answer. -/
def nextQuery (F : Finset E) (A : QueryAlg Q E α) : Option Q := (A.asked (O.lookup F)).find? (· ∉ O.answered F)

variable {O} {F : Finset E} {h : Table O.answers}

theorem lookup_eq (sub : F ⊆ h.entries) {q : Q} (known : h.entry q ∈ F) : O.lookup F q = h.entry q :=
  (Table.mem_answers_iff _ (Classical.epsilon_spec (p := fun h : Table O.answers => F ⊆ h.entries) ⟨h, sub⟩ known)).1
    (h.mem_answers q)

theorem nextQuery_eq (sub : F ⊆ h.entries) (A : QueryAlg Q E α) :
    O.nextQuery F A = (A.asked h.entry).find? (h.entry · ∉ F) := by
  simp only [nextQuery, O.mem_answered_iff sub]
  induction A with
  | ret a => rfl
  | ask q k ih =>
    by_cases known : h.entry q ∈ F
    · simpa [known, lookup_eq sub known] using ih (h.entry q)
    · simp [known]

end Oracle

/-! ## The protocol in steps -/

/-- A step is the last of its phase, or is followed by another in the same phase. -/
theorem succ_div_mod (n t : ℕ) : t % (n + 1) = n ∧ (t + 1) / (n + 1) = t / (n + 1) + 1 ∧ (t + 1) % (n + 1) = 0 ∨
    t % (n + 1) ≠ n ∧ (t + 1) / (n + 1) = t / (n + 1) ∧ (t + 1) % (n + 1) = t % (n + 1) + 1 := by
  have split := Nat.mod_add_div t (n + 1)
  have lt := Nat.mod_lt t n.add_one_pos
  simp only [Nat.div_mod_unique n.add_one_pos, Nat.mul_add_one]
  omega

/-- Alice has the even phases, and Bob the odd ones. -/
def speaker (p : ℕ) : Party := if p % 2 = 0 then .alice else .bob

/-- A protocol in phases. -/
structure Phased (O : Oracle Q E) (C M K : Type) [Fintype C] where
  coins : Party → Law C
  budget : Party → ℕ
  budget_pos : ∀ i, 0 < budget i
  phases : ℕ
  /-- The algorithm of each phase, given the speaker's coins and the messages so far. -/
  task : ℕ → C → List M → QueryAlg Q E (Option M)
  /-- The algorithm for a party's secret. -/
  output : Party → C → List M → QueryAlg Q E K

namespace Phased
variable {O : Oracle Q E} (P : Phased O C M K)

/-- The steps of a phase are numbered `0, …, P.last`. -/
def last : ℕ := P.budget .alice + P.budget .bob

/-- The phase to which a step belongs. -/
abbrev phase (t : ℕ) : ℕ := t / (P.last + 1)

/-- The speaker's query in phase `p`. It is stopped when it reaches its bound. -/
def ask (p : ℕ) (messages : List M) (v : View C E) : Option Q :=
  if #v.entries < P.budget (speaker p) then O.nextQuery v.entries (P.task p v.coins messages) else none

/-- The same protocol, one query at a time. -/
def stepwise : Stepwise O C (Option M) K where
  coins := P.coins
  budget := P.budget
  budget_pos := P.budget_pos
  T := (P.last + 1) * P.phases
  active t := speaker (P.phase t)
  ask m := P.ask (P.phase m.length) m.reduceOption
  ask_new m v q asked := by
    obtain ⟨below, next⟩ := Option.ite_none_right_eq_some.1 asked
    exact ⟨by simpa using List.find?_some next, below⟩
  say m v :=
    if m.length % (P.last + 1) = P.last then (P.task (P.phase m.length) v.coins m.reduceOption).run (O.lookup v.entries)
    else none
  secret i m v := (P.output i v.coins m.reduceOption).run (O.lookup v.entries)

/-- The messages of the first `t` steps, as Eve computes them from the transcript. -/
def pad (transcript : List M) : ℕ → List (Option M)
  | 0 => []
  | t + 1 => pad transcript t ++ [if t % (P.last + 1) = P.last then transcript[P.phase t]? else none]

theorem reduceOption_pad (transcript : List M) (t : ℕ) :
    (P.pad transcript t).reduceOption = transcript.take (P.phase t) := by
  induction t with
  | zero => simp [pad, phase]
  | succ t ih =>
    rw [pad, List.reduceOption_append, ih, phase, phase]
    obtain ⟨final, next, -⟩ | ⟨inner, same, -⟩ := succ_div_mod P.last t
    · rw [ite_eq_left final, next, List.take_add_one]
      cases transcript[t / (P.last + 1)]? <;> rfl
    · simp [inner, same]

/-! ## The steps follow the phases -/

variable {P} (e : P.stepwise.Execution) (transcript : List M) (asked : Party → Finset Q)

/-- The algorithm of phase `p`, for the coins of `e` and this transcript. -/
abbrev taskIn (p : ℕ) : QueryAlg Q E (Option M) := P.task p (e.coins (speaker p)) (transcript.take p)

/-- On the coins and the table of `e`, the phases produce this transcript, and the queries of each party lie in a set
`asked i` that is within its budget. -/
structure Runs : Prop where
  sends : ∀ p, (taskIn e transcript p).run e.table.entry = transcript[p]?
  asks : ∀ p, ∀ q ∈ (taskIn e transcript p).asked e.table.entry, q ∈ asked (speaker p)
  few : ∀ i, #(asked i) ≤ P.budget i

/-- At time `t`, the speaker of phase `p` has all the answers that it needs. -/
def Done (p t : ℕ) : Prop := ∀ q ∈ (taskIn e transcript p).asked e.table.entry, e.table.entry q ∈ e.knows (speaker p) t

/-- Up to time `t` the steps have followed the phases, and the speaker has asked in every step of its phase, unless it
is done. -/
structure Follows (t : ℕ) : Prop where
  messages : e.messages t = P.pad transcript t
  knows : ∀ i, e.knows i t ⊆ (asked i).image e.table.entry
  busy : Done e transcript (P.phase t) t ∨ t % (P.last + 1) ≤ #(e.knows (speaker (P.phase t)) t)

namespace Runs
variable {e transcript asked} (runs : Runs e transcript asked) {p t : ℕ}
include runs

/-- The speaker is done, or it is below its bound and asks the next query of its algorithm. -/
theorem step (follows : Follows e transcript asked t) (now : P.phase t = p) :
    Done e transcript p t ∧ e.asks (speaker p) t = ∅ ∨
      #(e.knows (speaker p) t) < P.budget (speaker p) ∧ ∃ q ∈ asked (speaker p), e.asks (speaker p) t = {q} := by
  have asks : e.asks (speaker p) t =
      (P.ask (P.phase (e.messages t).length) (e.messages t).reduceOption (e.view (speaker p) t)).toFinset :=
    ite_eq_left (by rw [e.length_messages, ← now]; rfl)
  rw [e.length_messages, now, follows.messages, reduceOption_pad, now] at asks
  rw [asks, ask, Oracle.nextQuery_eq (e.knows_subset _ t)]
  split_ifs with below
  · cases next : ((taskIn e transcript p).asked e.table.entry).find? (e.table.entry · ∉ e.knows (speaker p) t) with
    | none => exact .inl ⟨by simpa [Done] using next, rfl⟩
    | some q => exact .inr ⟨below, q, runs.asks p q (List.mem_of_find?_eq_some next), rfl⟩
  · -- A party that has reached its bound knows all that it will ever ask.
    have all := eq_of_subset_of_card_le (follows.knows _) (card_image_le.trans ((runs.few _).trans (not_lt.1 below)))
    exact .inl ⟨fun q hq => all ▸ mem_image_of_mem _ (runs.asks p q hq), rfl⟩

/-- By the last step of its phase, the speaker is done. -/
theorem done_of_last (follows : Follows e transcript asked t) (final : t % (P.last + 1) = P.last) :
    Done e transcript (P.phase t) t := by
  have : P.budget (speaker (P.phase t)) ≤ P.last := by cases speaker (P.phase t) <;> simp [last]
  obtain ⟨done, -⟩ | ⟨below, -⟩ := runs.step follows rfl
  exacts [done, follows.busy.resolve_right (by omega)]

theorem follows (t : ℕ) : Follows e transcript asked t := by
  induction t with
  | zero => exact ⟨rfl, fun _ => empty_subset _, .inr (by simp)⟩
  | succ t ih =>
    refine ⟨?_, fun i => union_subset (ih.knows i) (image_subset_image (show e.asks i t ⊆ _ from ?_)), ?_⟩
    · rw [e.messages_succ, pad]
      refine congrArg₂ (· ++ [·]) ih.messages (if_ctx_congr (by rw [e.length_messages]) (fun final => ?_) fun _ => rfl)
      rw [e.length_messages, ih.messages, reduceOption_pad, ← runs.sends]
      exact QueryAlg.run_congr fun q hq => O.lookup_eq (e.knows_subset _ _) (runs.done_of_last ih final q hq)
    · by_cases active : speaker (P.phase t) = i
      · obtain ⟨-, nothing⟩ | ⟨-, q, hq, one⟩ := runs.step ih rfl <;> simp_all
      · exact (e.asks_of_not_active active).le.trans (empty_subset _)
    · obtain ⟨-, -, first⟩ | ⟨-, same, next⟩ := succ_div_mod P.last t
      · exact .inr (first.trans_le (Nat.zero_le _))
      rw [show P.phase (t + 1) = P.phase t from same, next, e.card_knows_succ]
      by_cases done : Done e transcript (P.phase t) t
      · exact .inl fun q hq => e.knows_mono _ t.le_succ (done q hq)
      · obtain ⟨-, q, -, one⟩ := (runs.step ih rfl).resolve_left fun h => done h.1
        exact .inr (by simpa [one] using ih.busy.resolve_left done)

/-- At the end, every phase is done. -/
theorem done (lt : p < P.phases) : Done e transcript p P.stepwise.T := by
  obtain ⟨phase, final⟩ :=
    (Nat.div_mod_unique (a := P.last + (P.last + 1) * p) P.last.add_one_pos).2 ⟨rfl, P.last.lt_add_one⟩
  have done := runs.done_of_last (runs.follows _) final
  rw [show P.phase _ = p from phase] at done
  refine fun q hq => e.knows_mono _ ?_ (done q hq)
  exact (Nat.mul_le_mul_left (P.last + 1) lt).trans' (by rw [Nat.mul_succ]; omega)

end Runs
end Phased
end MerkleOptimal
