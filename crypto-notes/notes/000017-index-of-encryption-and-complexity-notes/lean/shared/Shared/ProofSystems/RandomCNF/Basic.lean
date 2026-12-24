import Shared.ProofSystems.RandomCNF
/-!
# Calculating with random CNFs

The union bound, the independence of the clauses, and rules for properties that hold with probability `1 - o(1)`.
-/
noncomputable section
namespace ProofSystems.RandomCNF
open Finset Filter Topology
variable {n k m : ℕ}

/-! ## The outcomes -/

theorem nonempty_properClause (hk : k ≤ n) : Nonempty (ProperClause n k) :=
  ⟨fun i => (Fin.castLE hk i, true), fun _ _ h => Fin.ext (congrArg Fin.val h :)⟩

@[simp] theorem Sample.length_toCNF (ω : Sample n k m) : ω.toCNF.length = m := List.length_ofFn

theorem Sample.mem_toCNF {ω : Sample n k m} {C : Clause (Fin n)} : C ∈ ω.toCNF ↔ ∃ j, List.ofFn (ω j).1 = C :=
  List.mem_ofFn

theorem Sample.getD_toCNF (ω : Sample n k m) (j : Fin m) : ω.toCNF.getD j [] = List.ofFn (ω j).1 := by
  simp [Sample.toCNF]

/-- Every clause of a random `k`-CNF has exactly `k` literals, on distinct variables. -/
theorem Sample.proper (ω : Sample n k m) {C : Clause (Fin n)} (hC : C ∈ ω.toCNF) :
    C.length = k ∧ (C.map Prod.fst).Nodup := by
  obtain ⟨j, rfl⟩ := Sample.mem_toCNF.1 hC
  exact ⟨List.length_ofFn, by rw [List.map_ofFn]; exact List.nodup_ofFn.2 (ω j).2⟩

theorem Sample.widthAtMost (ω : Sample n k m) : ω.toCNF.WidthAtMost k := fun _ hC => (ω.proper hC).1.le

/-! ## Probabilities -/

section
open Classical
variable {P Q : CNF (Fin n) → Prop}

theorem prob_nonneg : 0 ≤ prob n k m P := by unfold prob; positivity

theorem prob_le_one : prob n k m P ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_nonneg _)

theorem prob_eq_sum (P : CNF (Fin n) → Prop) [DecidablePred P] :
    prob n k m P = (∑ ω : Sample n k m, if P ω.toCNF then 1 else 0 : ℝ) / Fintype.card (Sample n k m) := by
  rw [prob, sum_boole]; congr

theorem prob_mono (h : ∀ ω : Sample n k m, P ω.toCNF → Q ω.toCNF) : prob n k m P ≤ prob n k m Q :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω => by simpa using h ω)) (Nat.cast_nonneg _)

theorem prob_congr (h : ∀ ω : Sample n k m, P ω.toCNF ↔ Q ω.toCNF) : prob n k m P = prob n k m Q :=
  le_antisymm (prob_mono fun ω => (h ω).1) (prob_mono fun ω => (h ω).2)

theorem prob_eq_one (hk : k ≤ n) (h : ∀ ω : Sample n k m, P ω.toCNF) : prob n k m P = 1 := by
  have := nonempty_properClause hk
  rw [prob, filter_true_of_mem fun ω _ => h ω, card_univ]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem prob_eq_zero (h : ∀ ω : Sample n k m, ¬P ω.toCNF) : prob n k m P = 0 := by simp [prob, h]

theorem prob_or_add_prob_and :
    prob n k m (fun Φ => P Φ ∨ Q Φ) + prob n k m (fun Φ => P Φ ∧ Q Φ) = prob n k m P + prob n k m Q := by
  simp only [prob_eq_sum, ← add_div, ← sum_add_distrib]
  congr 2; funext ω
  by_cases p : P ω.toCNF <;> by_cases q : Q ω.toCNF <;> simp [p, q]

theorem prob_or_le : prob n k m (fun Φ => P Φ ∨ Q Φ) ≤ prob n k m P + prob n k m Q :=
  (le_add_of_nonneg_right prob_nonneg).trans prob_or_add_prob_and.le

theorem le_prob_and : prob n k m P + prob n k m Q - 1 ≤ prob n k m fun Φ => P Φ ∧ Q Φ := by
  rw [← prob_or_add_prob_and]
  linarith [@prob_le_one n k m fun Φ => P Φ ∨ Q Φ]

theorem prob_not (hk : k ≤ n) : prob n k m (fun Φ => ¬P Φ) = 1 - prob n k m P := by
  have h := @prob_or_add_prob_and n k m P fun Φ => ¬P Φ
  rw [prob_eq_one hk fun _ => Classical.em _, prob_eq_zero (P := fun Φ => P Φ ∧ ¬P Φ) fun _ h => h.2 h.1] at h
  linarith

/-- The union bound. -/
theorem prob_le_sum {ι : Type*} (I : Finset ι) (E : ι → CNF (Fin n) → Prop)
    (h : ∀ ω : Sample n k m, P ω.toCNF → ∃ i ∈ I, E i ω.toCNF) : prob n k m P ≤ ∑ i ∈ I, prob n k m (E i) := by
  simp only [prob, ← sum_div, ← Nat.cast_sum]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (le_trans (card_le_card ?_) card_biUnion_le)) (Nat.cast_nonneg _)
  exact fun ω => by simpa using h ω

/-! ## Independence -/

/-- The probability that one random clause has the property `A`. -/
def clauseProb (n k : ℕ) (A : Clause (Fin n) → Prop) : ℝ :=
  ((univ.filter fun c : ProperClause n k => A (List.ofFn c.1)).card : ℝ) / Fintype.card (ProperClause n k)

theorem clauseProb_nonneg {A : Clause (Fin n) → Prop} : 0 ≤ clauseProb n k A := by unfold clauseProb; positivity

theorem clauseProb_not (hk : k ≤ n) (A : Clause (Fin n) → Prop) :
    clauseProb n k (fun C => ¬A C) = 1 - clauseProb n k A := by
  have := nonempty_properClause hk
  rw [eq_sub_iff_add_eq', clauseProb, clauseProb, ← add_div, ← Nat.cast_add,
    div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj, ← card_univ]
  convert card_filter_add_card_filter_not (s := univ) fun c : ProperClause n k => A (List.ofFn c.1)

theorem clauseProb_true (hk : k ≤ n) : clauseProb n k (fun _ => True) = 1 := by
  have none : clauseProb n k (fun _ => False) = 0 := by simp [clauseProb]
  simpa [none] using clauseProb_not hk fun _ => False

/-- The clauses are independent. -/
theorem prob_forall (A : Fin m → Clause (Fin n) → Prop) :
    prob n k m (fun Φ => ∀ j : Fin m, A j (Φ.getD j [])) = ∏ j, clauseProb n k (A j) := by
  simp only [prob, clauseProb, prod_div_distrib, ← Nat.cast_prod]
  rw [← Fintype.card_piFinset, ← Fintype.card_pi]
  congr 3
  ext ω
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Sample.getD_toCNF]

theorem prob_forall_mem_finset (hk : k ≤ n) (J : Finset (Fin m)) (A : Clause (Fin n) → Prop) :
    prob n k m (fun Φ => ∀ j ∈ J, A (Φ.getD j [])) = clauseProb n k A ^ J.card := by
  rw [prob_forall fun j C => j ∈ J → A C, ← prod_const,
    ← prod_subset (subset_univ J) fun j _ hj => by simpa [hj] using clauseProb_true hk]
  exact prod_congr rfl fun j hj => by simp [hj]

theorem prob_forall_mem (A : Clause (Fin n) → Prop) : prob n k m (fun Φ => ∀ C ∈ Φ, A C) = clauseProb n k A ^ m := by
  refine (prob_congr fun ω => ?_).trans ((prob_forall fun _ => A).trans (by simp))
  simp only [Sample.mem_toCNF, Sample.getD_toCNF, forall_exists_index, forall_apply_eq_imp_iff]

end

/-! ## Probability `1 - o(1)`

The width `k n` and the number `m n` of clauses may depend on `n`. -/

section
variable {k m : ℕ → ℕ} {P Q : ∀ n, CNF (Fin n) → Prop}

/-- It is enough to bound the probability of failure by something that tends to 0. -/
theorem tendsto_one_of_prob_not_le {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, k n ≤ n ∧ prob n (k n) (m n) (fun Φ => ¬P n Φ) ≤ ε n) :
    Tendsto (fun n => prob n (k n) (m n) (P n)) atTop (𝓝 1) := by
  have lower : Tendsto (fun n => 1 - ε n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds (h.mono fun n hn => ?_)
    (.of_forall fun _ => prob_le_one)
  linarith [hn.2, prob_not (m := m n) (P := P n) hn.1]

theorem tendsto_one_mono (hP : Tendsto (fun n => prob n (k n) (m n) (P n)) atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, ∀ ω : Sample n (k n) (m n), P n ω.toCNF → Q n ω.toCNF) :
    Tendsto (fun n => prob n (k n) (m n) (Q n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds (h.mono fun _ => prob_mono)
    (.of_forall fun _ => prob_le_one)

theorem tendsto_one_and (hP : Tendsto (fun n => prob n (k n) (m n) (P n)) atTop (𝓝 1))
    (hQ : Tendsto (fun n => prob n (k n) (m n) (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n => prob n (k n) (m n) fun Φ => P n Φ ∧ Q n Φ) atTop (𝓝 1) := by
  have lower := (hP.add hQ).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [add_sub_cancel_right] at lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun _ => le_prob_and) fun _ => prob_le_one

end

end ProofSystems.RandomCNF
