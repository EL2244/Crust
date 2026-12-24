import Shared.Complexity.Definitions.DecisionTree
import Shared.Cryptography.Ideal.Indifferentiability

/-!
# Query algorithms

This file tests `QueryAlg` with `run` and `asked`, the budgets `AtMost` and `CostsAtMost`, `HasQueries` and `QueryIndist`.
A query algorithm is a decision tree. Budgets hold along all answers and count repeated queries, and that excludes no behavior.
Coins can be tossed in advance. Without queries all oracles look alike, and with enough of them the best advantage is the
statistical distance.
-/

noncomputable section
namespace Cryptography.Sanity.IdealQueries
open QueryAlg

variable {Q R X α : Type} {n q : ℕ} {ε : ℝ}

/-! ## Runs -/

/-- There is an algorithm as soon as there is an output. -/
theorem nonempty_queryAlg [Nonempty α] : Nonempty (QueryAlg Q R α) := ⟨.ret (Classical.arbitrary α)⟩

/-- Every run ends. So there is no algorithm if queries have answers and there is nothing to return. -/
theorem isEmpty_queryAlg [Nonempty R] [IsEmpty α] : IsEmpty (QueryAlg Q R α) :=
  ⟨fun A => by
    induction A with
    | ret a => exact isEmptyElim a
    | ask _ _ ih => exact ih (Classical.arbitrary R)⟩

/-- Values on an example: the second query depends on the first answer, and each query is counted. -/
theorem pointer_values :
    let A : QueryAlg (Fin 3) (Fin 3) (Fin 3) := ask 0 fun r => ask r ret
    A.run ![2, 0, 1] = 1 ∧ A.asked ![2, 0, 1] = [0, 2] ∧ A.asked ![0, 1, 2] = [0, 0] ∧ A.AtMost 2 ∧ ¬A.AtMost 1 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> simp

/-- `do` notation asks the queries in the order in which they are written. -/
theorem asked_do (O : Q → Q) (x : Q) :
    (do let y ← query x; let z ← query y; return (y, z) : QueryAlg Q Q (Q × Q)).asked O = [x, O x] ∧
    (do let y ← query x; let z ← query y; return (y, z) : QueryAlg Q Q (Q × Q)).run O = (O x, O (O x)) := ⟨rfl, rfl⟩

/-- Passing every query on changes nothing. -/
theorem subst_query (A : QueryAlg Q R α) : A.subst query = A := by
  induction A with
  | ret a => rfl
  | ask x k ih => exact congrArg (QueryAlg.ask x) (funext ih)

/-! ## Counting queries -/

/-- If there are finitely many answers, then every algorithm has a bound on its queries. -/
theorem exists_atMost [Finite R] (A : QueryAlg Q R α) : ∃ n, A.AtMost n := by
  induction A with
  | ret a => exact ⟨0, atMost_ret a⟩
  | ask q k ih =>
    choose m hm using ih
    obtain ⟨b, hb⟩ := (Set.finite_range m).bddAbove
    exact ⟨b + 1, atMost_ask_succ.2 fun r => (hm r).mono (hb ⟨r, rfl⟩)⟩

/-- Ask the same query `n` times. -/
def repeatQuery (x : Q) : ℕ → QueryAlg Q R Unit
  | 0 => .ret ()
  | n + 1 => .ask x fun _ => repeatQuery x n

/-- A repeated query is counted each time. -/
theorem repeatQuery_atMost_iff [Nonempty R] (x : Q) {m : ℕ} : (repeatQuery x m : QueryAlg Q R Unit).AtMost n ↔ m ≤ n := by
  induction m generalizing n with
  | zero => simp [repeatQuery]
  | succ m ih => cases n <;> simp [repeatQuery, ih]

/-- With infinitely many answers an algorithm need not have a bound on its queries. -/
theorem exists_unbounded : ∃ A : QueryAlg Unit ℕ Unit, ∀ n, ¬A.AtMost n := by
  refine ⟨.ask () (repeatQuery ()), fun n h => ?_⟩
  cases n with
  | zero => simp at h
  | succ n => exact absurd ((repeatQuery_atMost_iff ()).1 (atMost_ask_succ.1 h (n + 1))) (by omega)

/-- `AtMost` also counts the paths on which the answers contradict each other, which no oracle reaches. -/
theorem atMost_counts_unreachable_paths :
    ∃ A : QueryAlg Unit Bool Unit, (∀ O, (A.asked O).length ≤ 2) ∧ ¬A.AtMost 2 := by
  refine ⟨.ask () fun a => .ask () fun b => if a = b then .ret () else .ask () fun _ => .ret (), fun O => by simp, fun h => ?_⟩
  simpa using atMost_ask_succ.1 (atMost_ask_succ.1 h true) false

/-- An algorithm that keeps to `n` queries on the oracles in `𝒪` has a twin that always does, and
that acts in the same way on `𝒪`. -/
theorem exists_atMost_of_promise [Nonempty α] (A : QueryAlg Q R α) {𝒪 : Set (Q → R)} (h : ∀ O ∈ 𝒪, (A.asked O).length ≤ n) :
    ∃ B : QueryAlg Q R α, B.AtMost n ∧ ∀ O ∈ 𝒪, B.run O = A.run O ∧ B.asked O = A.asked O :=
  ⟨_, A.atMost_cutOff (Classical.arbitrary α) n, fun O hO => cutOff_of_le _ (by simpa using h O hO)⟩

/-- Without a query, an algorithm learns nothing about its oracle. -/
theorem hasQueries_zero_iff {f : (Q → R) → α} : HasQueries f 0 ↔ ∃ a, ∀ O, f O = a := by
  refine ⟨?_, fun ⟨a, h⟩ => (HasQueries.const a).congr fun O => (h O).symm⟩
  rintro ⟨_ | _, h, e⟩
  exacts [⟨_, fun O => (e O).symm⟩, by simp at h]

/-- Reading the whole oracle is enough to compute anything. -/
theorem hasQueries_card [Fintype Q] (f : (Q → R) → α) : HasQueries f (Fintype.card Q) :=
  ((HasQueries.pi fun x => HasQueries.query x).map f).mono (mul_one _).le

/-- The AND of all the bits of an oracle takes as many queries as there are bits, and no fewer. -/
theorem hasQueries_and_iff [Fintype Q] : HasQueries (fun O : Q → Bool => ∀ x, O x = true) n ↔ Fintype.card Q ≤ n := by
  classical
  refine ⟨fun ⟨A, few, e⟩ => ?_, (hasQueries_card _).mono⟩
  refine le_trans (Finset.card_le_card fun x _ => ?_) (few.card_le fun _ => true)
  by_contra unseen
  have same : A.run (fun y => decide (y ≠ x)) = A.run fun _ => true :=
    run_congr fun y hy => decide_eq_true fun h => unseen (List.mem_toFinset.2 (h ▸ hy))
  rw [e, e] at same
  simpa using (same.mpr fun _ => rfl) x

/-- Queries are adaptive: two of them follow a pointer, however large the domain is. -/
theorem hasQueries_pointer (x : Q) : HasQueries (fun O : Q → Q => O (O x)) 2 :=
  (HasQueries.query x).bind (g := fun y O => O y) HasQueries.query

/-- No two points that are chosen in advance determine the end of that pointer. -/
theorem pointer_not_determined (u v : Fin 3) : ∃ O O' : Fin 3 → Fin 3, O u = O' u ∧ O v = O' v ∧ O (O 0) ≠ O' (O' 0) := by
  revert u v
  decide

/-- For an oracle of bits, the number of queries is the depth of a decision tree. -/
theorem hasQueries_iff_hasDecisionTree {f : (Q → Bool) → α} : HasQueries f n ↔ Complexity.HasDecisionTree f n := by
  constructor
  · rintro ⟨A, few, e⟩
    obtain rfl : (A.run ·) = f := funext e
    clear e
    induction A generalizing n with
    | ret a => exact ⟨.leaf a, n.zero_le, rfl⟩
    | ask x k ih =>
      cases n with
      | zero => simp at few
      | succ n =>
        choose T depth eval using fun b => ih b (atMost_ask_succ.1 few b)
        exact ⟨.query x T, Nat.succ_le_succ (max_le (depth _) (depth _)), funext fun O => congrFun (eval (O x)) O⟩
  · rintro ⟨T, depth, rfl⟩
    induction T generalizing n with
    | leaf a => exact .const a
    | query x T ih =>
      cases n with
      | zero => exact absurd depth (Nat.not_succ_le_zero _)
      | succ n =>
        have both := max_le_iff.1 (Nat.le_of_succ_le_succ depth)
        have each b : (T b).depth ≤ n := by cases b; exacts [both.1, both.2]
        exact ((HasQueries.query x).bind (g := fun b O => (T b).eval O) fun b => ih b (each b)).mono (add_comm 1 n).le

/-! ## Weighted budgets -/

/-- The queries that are asked when the answers are `r 0`, `r 1`, …, which need not come from a function. -/
def askedAlong : QueryAlg Q R α → (ℕ → R) → List Q
  | ret _, _ => []
  | ask q k, r => q :: askedAlong (k (r 0)) fun i => r (i + 1)

/-- The budget bounds the total cost along every sequence of answers. The subtraction in its definition loses nothing. -/
theorem costsAtMost_iff_forall [Nonempty R] {A : QueryAlg Q R α} {cost : Q → ℕ} :
    A.CostsAtMost cost n ↔ ∀ r, ((askedAlong A r).map cost).sum ≤ n := by
  induction A generalizing n with
  | ret a => simp [askedAlong]
  | ask q k ih =>
    simp only [costsAtMost_ask, ih, askedAlong, List.map_cons, List.sum_cons]
    refine ⟨fun h r => ?_, fun h => ⟨(Nat.le_add_right _ _).trans (h fun _ => Classical.arbitrary R), fun a r => ?_⟩⟩
    · have := h.1
      have := h.2 (r 0) fun i => r (i + 1)
      omega
    · have : cost q + ((askedAlong (k a) r).map cost).sum ≤ n := h fun i => Nat.casesOn i a r
      omega

/-- Queries of cost 0 are not limited at all. -/
theorem costsAtMost_zero (A : QueryAlg Q R α) : A.CostsAtMost (fun _ => 0) 0 := by
  induction A with
  | ret a => trivial
  | ask x k ih => exact ⟨le_rfl, ih⟩

/-- If every query costs something, then the cost bounds the number of queries. -/
theorem atMost_of_costsAtMost {A : QueryAlg Q R α} {cost : Q → ℕ} (pos : ∀ x, 1 ≤ cost x) (h : A.CostsAtMost cost n) :
    A.AtMost n := atMost_iff_costsAtMost.2 (h.of_le pos le_rfl)

/-- Budgets for two kinds of query add up to a budget for all. -/
theorem atMost_of_two_budgets {A : QueryAlg (X ⊕ Q) R α} {m : ℕ} (left : A.CostsAtMost (Sum.elim 1 0) m)
    (right : A.CostsAtMost (Sum.elim 0 1) n) : A.AtMost (m + n) :=
  atMost_of_costsAtMost (by rintro (_ | _) <;> simp) (left.add right)

/-! ## Coins -/

/-- An algorithm that tosses its coins as it goes. -/
inductive Coined (Q R α : Type) : Type 1
  | ret (a : α)
  | ask (x : Q) (k : R → Coined Q R α)
  | draw {β : Type} (μ : Law β) (k : β → Coined Q R α)

/-- The law of its output and its queries, when the oracle is `O`. -/
def Coined.run (O : Q → R) : Coined Q R α → Law (α × List Q)
  | ret a => .pure (a, [])
  | ask x k => ((k (O x)).run O).map fun p => (p.1, x :: p.2)
  | draw μ k => μ.bind fun b => (k b).run O

/-- With finitely many answers the coins can be tossed in advance: a random tree has the same outputs and queries, whatever the oracle is. -/
theorem Coined.exists_law [Finite R] (P : Coined Q R α) :
    ∃ μ : Law (QueryAlg Q R α), ∀ O, (μ.map fun A => (A.run O, A.asked O)) = P.run O := by
  induction P with
  | ret a => exact ⟨.pure (.ret a), fun _ => rfl⟩
  | ask x k ih =>
    choose ν h using ih
    exact ⟨(Law.pi ν).map (.ask x), fun O => Law.ext' fun φ =>
      (Law.ex_pi_apply ν (O x) fun A => φ (A.run O, x :: A.asked O)).trans
        (congrArg (·.ex fun p => φ (p.1, x :: p.2)) (h (O x) O))⟩
  | draw μ k ih =>
    choose ν h using ih
    exact ⟨μ.bind ν, fun O => Law.ext' fun φ => μ.ex_congr fun b => congrArg (·.ex φ) (h b O)⟩

/-! ## Indistinguishability -/

/-- Without queries, all oracles look alike. -/
theorem queryIndist_zero_iff {μ ν : Law (Q → R)} : QueryIndist 0 ε μ ν ↔ 0 ≤ ε := by
  refine ⟨QueryIndist.nonneg, fun h D hD => ?_⟩
  cases D with
  | ret b => cases b <;> simpa [QueryAlg.advantage] using h
  | ask _ _ => simp at hD

/-- With enough queries to read everything, indistinguishability is closeness in statistical distance. -/
theorem queryIndist_iff_statDist_le [Fintype Q] {μ ν : Law (Q → R)} (all : Fintype.card Q ≤ q) :
    QueryIndist q ε μ ν ↔ statDist μ ν ≤ ε :=
  Iff.trans ⟨fun h E => h.close ((hasQueries_card id).mono all) E, QueryIndist.of_close⟩ statDist_le_iff.symm

/-- It comes to the same to count queries only on the oracles that can occur. -/
theorem queryIndist_iff_support {μ ν : Law (Q → R)} :
    QueryIndist q ε μ ν ↔ ∀ D : QueryAlg Q R Bool,
      (∀ O, O ∈ μ.support ∨ O ∈ ν.support → (D.asked O).length ≤ q) → D.advantage μ ν ≤ ε := by
  refine ⟨fun h D hD => ?_, fun h D hD => h D fun O _ => hD.length_le O⟩
  have same (O) (hO : O ∈ μ.support ∨ O ∈ ν.support) : (D.cutOff (fun _ => 1) true q).run O = D.run O :=
    (cutOff_of_le _ (by simpa using hD O hO)).1
  refine le_of_eq_of_le ?_ (h _ (atMost_cutOff true D q))
  rw [advantage, advantage, μ.pr_congr_support fun O hO => by rw [← same O (.inl hO)],
    ν.pr_congr_support fun O hO => by rw [← same O (.inr hO)]]

end Cryptography.Sanity.IdealQueries
