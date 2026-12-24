import MerkleOptimal.Definitions
import MerkleOptimal.Views.Entries

/-!
# Executions, one query at a time

The attacks follow a protocol in steps. In each step one party is *active*: it may ask one new query, and it sends a
message, which may be empty. `Views.OneQueryAtATime` brings every protocol into this form. This file also proves Lemma
8.1.
-/

noncomputable section
namespace MerkleOptimal
open Finset

/-- The parties. Every lemma is about a party `i` and the other one, so nothing is proved twice. -/
inductive Party
  | alice
  | bob
  deriving DecidableEq

namespace Party

/-- The other party. -/
def other : Party → Party
  | alice => bob
  | bob => alice

instance : Fintype Party := ⟨{alice, bob}, fun i => by cases i <;> simp⟩

@[simp] theorem other_other (i : Party) : i.other.other = i := by cases i <;> rfl
@[simp] theorem other_ne (i : Party) : i.other ≠ i := by cases i <;> nofun
theorem eq_other_of_ne {i j : Party} (ne : j ≠ i) : j = i.other := by cases i <;> cases j <;> trivial

theorem forall_iff (i : Party) {p : Party → Prop} : (∀ j, p j) ↔ p i ∧ p i.other :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨_, _⟩ j => by cases i <;> cases j <;> assumption⟩

theorem univ_eq (i : Party) : (univ : Finset Party) = {i, i.other} := by cases i <;> decide

theorem sum_eq (i : Party) (f : Party → ℝ) : ∑ j, f j = f i + f i.other := by
  rw [univ_eq i, sum_pair i.other_ne.symm]

theorem sum_both (f : Party → ℝ) : ∑ i, f i = f alice + f bob := sum_eq alice f

theorem prod_eq (i : Party) (f : Party → ℝ) : ∏ j, f j = f i * f i.other := by
  rw [univ_eq i, prod_pair i.other_ne.symm]

end Party

/-- A party's view: its coins, and the entries that it has received. -/
@[ext] structure View (C E : Type) where
  coins : C
  entries : Finset E
  deriving Fintype

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]

/-- A protocol in steps, relative to the oracle `O`, with coins in `C`, messages in `M` and secrets in `K`. -/
structure Stepwise (O : Oracle Q E) (C M K : Type) [Fintype C] where
  /-- The law of each party's coins. -/
  coins : Party → Law C
  /-- The bounds `Q_A` and `Q_B` on the parties' queries. -/
  budget : Party → ℕ
  budget_pos : ∀ i, 0 < budget i
  /-- The number of steps. -/
  T : ℕ
  /-- The party that is active in each step. -/
  active : ℕ → Party
  /-- The query of the active party, if any, given the messages of the earlier steps. -/
  ask : List M → View C E → Option Q
  /-- A party never asks what it knows, and is stopped when it reaches its bound. -/
  ask_new : ∀ m v q, ask m v = some q → q ∉ O.answered v.entries ∧ #v.entries < budget (active m.length)
  /-- The message of the active party. It is chosen before the answer of this step arrives. -/
  say : List M → View C E → M
  /-- The secret that a party outputs after the last step. -/
  secret : Party → List M → View C E → K

namespace Stepwise
variable {O : Oracle Q E} (S : Stepwise O C M K)

positivity_lemma budget_pos

/-- `m = Q_A Q_B`, the number of pairs of queries. -/
def pairs : ℝ := ∏ i, (S.budget i : ℝ)

theorem pairs_eq (i : Party) : S.pairs = S.budget i * S.budget i.other := i.prod_eq _

theorem budget_le_pairs (i : Party) : S.budget i ≤ S.pairs :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 (S.budget_pos _))).trans (S.pairs_eq i).ge

theorem one_le_pairs : 1 ≤ S.pairs := (Nat.one_le_cast.2 (S.budget_pos .alice)).trans (S.budget_le_pairs _)

theorem one_le_β_mul_pairs : 1 ≤ O.β * S.pairs :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 O.β_pos) S.one_le_pairs

/-- What party `i` asks after the messages `m`: one query or none. -/
def asks (i : Party) (m : List M) (v : View C E) : Finset Q :=
  if S.active m.length = i then (S.ask m v).toFinset else ∅

/-- An execution is given by the coins of the parties and an oracle table. -/
structure Execution (S : Stepwise O C M K) where
  coins : Party → C
  table : Table O.answers

instance : Fintype S.Execution := derive_fintype% _

/-- The law of a real execution. -/
def law : Law S.Execution := ((Law.pi S.coins).prod O.law).map fun p => ⟨p.1, p.2⟩

/-- The coins and the table are independent. -/
theorem pr_coins_entries (r : Party → C) (F : Finset E) :
    (S.law.pr fun e => e.coins = r ∧ F ⊆ e.table.entries) = (∏ i, (S.coins i).mass (r i)) * O.pr F :=
  ((Law.pi S.coins).pr_prod_and O.law (· = r) fun h => F ⊆ h.entries).trans
    (congrArg (· * O.pr F) (Law.mass_pi S.coins r))

namespace Execution
variable {S} (e : S.Execution) {s t : ℕ}

/-- The messages sent before step `t`, and the entries that each party has received. -/
def state : ℕ → List M × (Party → Finset E)
  | 0 => ([], fun _ => ∅)
  | t + 1 =>
    let (m, F) := state t
    let view i : View C E := ⟨e.coins i, F i⟩
    (m ++ [S.say m (view (S.active t))], fun i => F i ∪ (S.asks i m (view i)).image e.table.entry)

/-- `M_t`, the messages sent before step `t`. -/
def messages (t : ℕ) : List M := (e.state t).1

/-- The entries that party `i` knows at time `t`. -/
def knows (i : Party) (t : ℕ) : Finset E := (e.state t).2 i

/-- The view of party `i` at time `t`. -/
abbrev view (i : Party) (t : ℕ) : View C E := ⟨e.coins i, e.knows i t⟩

/-- What party `i` asks in step `t`. -/
def asks (i : Party) (t : ℕ) : Finset Q := S.asks i (e.messages t) (e.view i t)

/-- The secret of party `i`. -/
def secret (i : Party) : K := S.secret i (e.messages S.T) (e.view i S.T)

/-! ## Messages -/

@[simp] theorem messages_zero : e.messages 0 = [] := rfl

theorem messages_succ (t : ℕ) :
    e.messages (t + 1) = e.messages t ++ [S.say (e.messages t) (e.view (S.active t) t)] := rfl

@[simp] theorem length_messages (t : ℕ) : (e.messages t).length = t := by
  induction t <;> simp [messages_succ, *]

theorem take_messages (le : s ≤ t) : (e.messages t).take s = e.messages s := by
  induction le with
  | refl => exact List.take_of_length_le (e.length_messages s).le
  | step le ih => rw [messages_succ, List.take_append_of_le_length (by simpa using le), ih]

theorem messages_eq_of_le {e d : S.Execution} (same : e.messages t = d.messages t) (le : s ≤ t) :
    e.messages s = d.messages s := by rw [← e.take_messages le, same, d.take_messages le]

/-! ## Queries and entries -/

@[simp] theorem knows_zero (i : Party) : e.knows i 0 = ∅ := rfl

theorem knows_succ (i : Party) (t : ℕ) : e.knows i (t + 1) = e.knows i t ∪ (e.asks i t).image e.table.entry := rfl

theorem knows_mono (i : Party) : Monotone (e.knows i) := monotone_nat_of_le_succ fun _ => subset_union_left

theorem knows_subset (i : Party) (t : ℕ) : e.knows i t ⊆ e.table.entries := by
  induction t with
  | zero => exact empty_subset _
  | succ t ih => exact union_subset ih (e.table.image_subset _)

theorem asks_of_not_active {i : Party} (idle : S.active t ≠ i) : e.asks i t = ∅ := by simp [asks, Stepwise.asks, idle]

/-- In a step, a party asks nothing, or it is below its bound and receives one new entry. -/
theorem asks_cases (i : Party) (t : ℕ) :
    e.asks i t = ∅ ∨ ∃ q, e.asks i t = {q} ∧ e.table.entry q ∉ e.knows i t ∧ #(e.knows i t) < S.budget i := by
  by_cases active : S.active t = i
  · rw [asks, Stepwise.asks, length_messages, ite_eq_left active]
    cases asked : S.ask (e.messages t) (e.view i t) with
    | none => exact .inl rfl
    | some q =>
      have new := S.ask_new _ _ q asked
      rw [length_messages, active, O.mem_answered_iff (e.knows_subset i t)] at new
      exact .inr ⟨q, rfl, new⟩
  · exact .inl (e.asks_of_not_active active)

theorem mem_knows_succ {i : Party} {f : E} (known : f ∈ e.knows i (t + 1)) :
    f ∈ e.knows i t ∨ S.active t = i ∧ ∃ q, e.asks i t = {q} ∧ e.table.entry q = f := by
  refine (mem_union.1 (e.knows_succ i t ▸ known)).imp_right fun new => ?_
  obtain ⟨q, asked, rfl⟩ := mem_image.1 new
  refine ⟨by_contra fun idle => by simp [e.asks_of_not_active idle] at asked, q, ?_, rfl⟩
  obtain nothing | ⟨q', one, -⟩ := e.asks_cases i t <;> simp_all

theorem card_knows_succ (i : Party) (t : ℕ) : #(e.knows i (t + 1)) = #(e.knows i t) + #(e.asks i t) := by
  obtain nothing | ⟨q, one, new, -⟩ := e.asks_cases i t
  · simp [knows_succ, nothing]
  · rw [knows_succ, one, image_singleton, card_union_of_disjoint (disjoint_singleton_right.2 new)]
    rfl

theorem card_knows_le (i : Party) (t : ℕ) : #(e.knows i t) ≤ S.budget i := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain nothing | ⟨q, one, -, below⟩ := e.asks_cases i t
    · rwa [card_knows_succ, nothing]
    · rwa [card_knows_succ, one]

theorem sum_card_asks_le (i : Party) (t : ℕ) : ∑ s ∈ range t, #(e.asks i s) ≤ S.budget i := by
  refine le_of_eq_of_le ?_ (e.card_knows_le i t)
  induction t <;> simp [sum_range_succ, card_knows_succ, *]

theorem card_answered_le (i : Party) (t : ℕ) : #(O.answered (e.knows i t)) ≤ O.J * S.budget i :=
  (O.card_answered_le _).trans (Nat.mul_le_mul_left _ (e.card_knows_le i t))

/-! ## Cut and paste -/

/-- **Lemma 8.1 (cut and paste).** Take each party's view from an execution `d i` of its own, with the same messages. An
execution with the coins of both views, whose table contains their entries, has those messages and those views. -/
theorem cut_and_paste (d : Party → S.Execution) {m : List M} (same : ∀ i, (d i).messages t = m)
    (coins : ∀ i, e.coins i = (d i).coins i) (entries : ∀ i, (d i).knows i t ⊆ e.table.entries) :
    e.messages t = m ∧ ∀ i, e.view i t = (d i).view i t := by
  induction t generalizing m with
  | zero => exact ⟨same .alice, fun i => View.ext (coins i) rfl⟩
  | succ t ih =>
    have earlier i : (d i).messages t = m.take t := by rw [← same i, take_messages _ t.le_succ]
    obtain ⟨messages, views⟩ := ih earlier fun i => subset_union_left.trans (entries i)
    -- The active party sends the same message, asks the same query and receives the same entry.
    refine ⟨by rw [← same (S.active t), messages_succ, messages_succ, messages, views, earlier], fun i => ?_⟩
    have asks : e.asks i t = (d i).asks i t := by rw [Execution.asks, Execution.asks, messages, views, earlier]
    have knows : e.knows i t = (d i).knows i t := congrArg View.entries (views i)
    have answer : ((d i).asks i t).image (d i).table.entry ⊆ e.table.entries := subset_union_right.trans (entries i)
    refine View.ext (coins i) (show e.knows i (t + 1) = (d i).knows i (t + 1) from ?_)
    rw [knows_succ, knows_succ, knows, asks, Table.image_eq_of_subset answer]

/-- In particular, the past depends only on the coins and on the entries that the parties have received. -/
theorem same_past (d : S.Execution) (coins : e.coins = d.coins) (entries : ∀ i, d.knows i t ⊆ e.table.entries)
    (i : Party) : e.knows i t = d.knows i t ∧ e.asks i t = d.asks i t := by
  obtain ⟨messages, views⟩ := e.cut_and_paste (fun _ => d) (fun _ => rfl) (congrFun coins) entries
  exact ⟨congrArg View.entries (views i), by rw [asks, asks, messages, views]⟩

end Execution

/-! ## Breaking a protocol in steps -/

/-- The loss of an eavesdropper whose output is `eve m h` on the messages `m` and the table `h`. -/
def loss (eve : List M → (Q → E) → K) : ℝ :=
  (S.law.pr fun e => e.secret .alice = e.secret .bob) -
    S.law.pr fun e => eve (e.messages S.T) e.table.entry = e.secret .bob

/-- Some eavesdropper has loss at most `γ`, and asks at most `queries` queries on every table. -/
def Broken (γ queries : ℝ) : Prop :=
  ∃ eve : List M → Cryptography.QueryAlg Q E K,
    (∀ m (h : Table O.answers), ((eve m).asked h.entry).length ≤ queries) ∧ S.loss (fun m h => (eve m).run h) ≤ γ

/-- The same for an eavesdropper who works in batches. -/
def BrokenInBatches (γ batches queries : ℝ) : Prop :=
  ∃ eve : List M → BatchAlg Q E K, (∀ m, (eve m).AtMost ⌊batches⌋₊ ⌊queries⌋₊) ∧ S.loss (fun m h => (eve m).run h) ≤ γ

end Stepwise
end MerkleOptimal
