import Garbling.Common.Conversation

/-!
# Parties who answer their own evaluations

In the imagined conversation there is no `Eval`. A party looks an evaluation up if it has been published, runs the
circuit if it is public or the party's own, and otherwise assumes that the garbled input is invalid. So no query is
hidden.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

/-- The published queries with their answers. -/
def Pub : Type := Query → Option Answer

/-- A party's list of the queries that it has made, with their table entries. -/
abbrev Known : Type := List (Query × Answer)

namespace Pub
variable (pub : Pub) (K : Known)

/-- `e` matches the public circuit `z`. -/
def Public (e : GarbledPair) (z : LabeledCircuit) : Prop := ∃ r, pub (.garble z) = some r ∧ e.Matches z r

/-- `e` matches the private circuit `z` of the list `K`. -/
def Private (e : GarbledPair) (z : LabeledCircuit) : Prop :=
  pub (.garble z) = none ∧ ∃ r, (.garble z, r) ∈ K ∧ e.Matches z r

/-- A party holds the unpublished hashes and garblings that it has asked. -/
def HoldsPlain (q : Query) : Prop := q.IsPlain ∧ pub q = none ∧ ∃ r, (q, r) ∈ K

/-- It also holds every valid evaluation of its private circuits, whether or not anybody has asked it. -/
def HoldsEval (e : GarbledPair) : Prop := pub (.eval e) = none ∧ (∀ z, ¬pub.Public e z) ∧ ∃ z, pub.Private K e z

/-- The queries that a party with the list `K` holds (Section 3.1). -/
def Holds (q : Query) : Prop := pub.HoldsPlain K q ∨ ∃ e, q = .eval e ∧ pub.HoldsEval K e

/-- The published hashes and garblings are those of the table. -/
def TrueOf (H : Table) : Prop := ∀ q r, q.IsPlain → pub q = some r → H q = r

/-- What a party does to answer the query `q`, whose table entry is `r`. -/
def expand (F : Format) (r : Answer) : Query → QueryAlg Query Answer Answer
  | .eval e =>
    match pub (.eval e), first fun z => pub.Public e z ∨ pub.Private K e z with
    | some r, _ => .ret r
    | none, some z => (F.start z e).map .word
    | none, none => .ret .error
  | _ => .ret r

end Pub

variable {pub : Pub} {F : Format} {α β : Type} {K : Known} {b : ℕ}

/-- A run costs at most a quarter of the evaluation that it answers, and the other queries need no run. -/
theorem expand_cost (pub : Pub) (K : Known) (F : Format) (r : Answer) (q : Query) :
    ∃ c, (pub.expand K F r q).CostsAtMost Query.length c ∧ 4 * c ≤ q.length ∧ (q.IsPlain → c = 0) := by
  cases q with
  | eval e =>
    simp only [Pub.expand]
    split
    · exact ⟨0, trivial, Nat.zero_le _, fun _ => rfl⟩
    · next z _ hz =>
      have shape : e.shape = z.shape := by
        rcases of_first_eq_some hz with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h.shape_eq
      exact ⟨_, (F.start_cost z e).map _, by rw [Query.length, shape], by simp⟩
    · exact ⟨0, trivial, Nat.zero_le _, fun _ => rfl⟩
  | _ => exact ⟨0, trivial, Nat.zero_le _, fun _ => rfl⟩

/-- The first algorithm is the second, with its first query replaced by a run that costs less. -/
inductive Unfolds : QueryAlg Query Answer α → QueryAlg Query Answer α → Prop
  | intro {q : Query} {k : Answer → QueryAlg Query Answer α} {run : QueryAlg Query Answer Answer} {c : ℕ}
    (cost : run.CostsAtMost Query.length c) (less : c < q.length) : Unfolds (run.bind k) (.ask q k)

/-- Circuits cannot be nested for ever. -/
theorem unfolds_wellFounded : WellFounded (Unfolds (α := α)) := by
  have within (c : ℕ) : ∀ (run : QueryAlg Query Answer Answer) (k : Answer → QueryAlg Query Answer α),
      run.CostsAtMost Query.length c → (∀ r, Acc Unfolds (k r)) → Acc Unfolds (run.bind k) := by
    induction c using Nat.strong_induction_on with | _ c ih => ?_
    rintro (r | ⟨q, next⟩) k cost ends
    · exact ends r
    rw [QueryAlg.ask_bind]
    refine ⟨_, ?_⟩
    rintro _ ⟨inner, less⟩
    rw [← QueryAlg.bind_assoc]
    exact ih _ (by have := cost.1; omega) _ k (inner.bind cost.2) ends
  refine ⟨fun A => ?_⟩
  induction A with
  | ret a => exact ⟨_, nofun⟩
  | ask q k ih => exact ⟨_, by rintro _ ⟨cost, -⟩; exact within _ _ k cost ih⟩

/-- A party with the list `K` carries out an algorithm, running the circuits itself. It looks up every query in the
table, where the entry of an evaluation is always the error symbol. -/
def Pub.carryOut (pub : Pub) (F : Format) : QueryAlg Query Answer α → Known → QueryAlg Query Answer α
  | .ret a, _ => .ret a
  | .ask q k, K => .ask q fun r => pub.carryOut F ((pub.expand K F r q).bind k) ((q, r) :: K)
termination_by A => unfolds_wellFounded.wrap A
decreasing_by
  obtain ⟨c, cost, quarter, -⟩ := expand_cost pub K F r q
  exact Unfolds.intro cost (by have := q.four_le_length; omega)

@[simp] theorem carryOut_ret (a : α) : pub.carryOut F (.ret a) K = .ret a := by rw [Pub.carryOut]

@[simp] theorem carryOut_ask (q : Query) (k : Answer → QueryAlg Query Answer α) :
    pub.carryOut F (.ask q k) K = .ask q fun r => pub.carryOut F ((pub.expand K F r q).bind k) ((q, r) :: K) := by
  rw [Pub.carryOut]

/-- With the runs included, an algorithm of cost `b` still makes at most `b` queries. -/
theorem atMost_carryOut {A : QueryAlg Query Answer α} (h : A.CostsAtMost Query.length b) :
    (pub.carryOut F A K).AtMost b := by
  fun_induction Pub.carryOut pub F A K generalizing b with
  | case1 a K => simp
  | case2 q k K ih =>
    have := q.four_le_length
    have := h.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < b by omega)
    refine QueryAlg.atMost_ask_succ.2 fun r => ?_
    obtain ⟨c, cost, quarter, -⟩ := expand_cost pub K F r q
    exact ih r ((cost.bind h.2).mono (by omega))

/-! ## The runs of circuits add little to the cost -/

/-- What we charge for a query. A garbling pays in advance for the one turn that it may give its garbler. -/
def price : Query → ℕ
  | .garble z => 2 * (Query.garble z).length
  | q => q.length

theorem length_le_price (q : Query) : q.length ≤ price q := by cases q <;> simp only [price] <;> omega

variable {left : α → ℕ} {A : QueryAlg Query Answer α}

theorem spends_mono {b b' : ℕ} (h : Spends left A b) (le : b ≤ b') : Spends left A b' := by
  induction A generalizing b b' with
  | ret a => exact le_trans h le
  | ask q k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩

theorem spends_bind {B : QueryAlg Query Answer β} {f : β → QueryAlg Query Answer α} {c : ℕ}
    (h : B.CostsAtMost Query.length c) (hf : ∀ y, Spends left (f y) b) : Spends left (B.bind f) (c + b) := by
  induction B generalizing c with
  | ret y => exact spends_mono (hf y) (by omega)
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun r => spends_mono (ih r (h.2 r)) (by omega)⟩

/-- However deeply the circuits are nested, the total price is at most twice what the algorithm spends. This is the
geometric series of Section 3.2. -/
theorem price_carryOut (h : Spends left A b) (H : Table) :
    (((pub.carryOut F A K).asked H).map price).sum + 2 * left ((pub.carryOut F A K).run H) ≤ 2 * b := by
  fun_induction Pub.carryOut pub F A K generalizing b with
  | case1 a K => have : left a ≤ b := h; simp; omega
  | case2 q k K ih =>
    obtain ⟨c, cost, quarter, plain⟩ := expand_cost pub K F (H q) q
    -- Twice the length of a query covers its own price and twice the cost of the run that answers it.
    have covers : price q + 2 * c ≤ 2 * q.length := by
      cases q with
      | garble z => rw [plain (by simp)]; exact le_rfl
      | _ => simp only [price]; omega
    have := ih (H q) (spends_bind cost h.2)
    have := h.1
    simp only [QueryAlg.asked_ask, QueryAlg.run_ask, List.map_cons, List.sum_cons]
    omega

end Garbling.Rejecting
