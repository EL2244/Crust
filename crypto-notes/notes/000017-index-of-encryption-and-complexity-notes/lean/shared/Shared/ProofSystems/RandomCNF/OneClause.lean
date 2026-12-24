import Shared.ProofSystems.RandomCNF.Basic
/-!
# One random clause

A single count, of the clauses whose variables and signs are restricted, gives three facts. Each of the `2^k (n choose k)`
clauses is equally likely. An assignment falsifies a random clause with probability `2^-k`. And the clause lies within a
given set of `v` variables with probability at most `(v/n)^k`.
-/
namespace ProofSystems.RandomCNF
open Finset
variable {n k : ℕ}

/-- The number of ways to choose `k` literals on distinct variables of `T`, when `b` signs are allowed for each variable. -/
theorem card_filter_properClause (B : Fin n → Finset Bool) (b : ℕ) (T : Finset (Fin n)) (hB : ∀ v ∈ T, (B v).card = b)
    (A : ProperClause n k → Prop) [DecidablePred A] (hA : ∀ c, A c ↔ ∀ i, (c.1 i).1 ∈ T ∧ (c.1 i).2 ∈ B (c.1 i).1) :
    (univ.filter A).card = T.card.descFactorial k * b ^ k := by
  -- Choose the variables, and then their signs.
  have e : {c // A c} ≃ Σ f : Fin k ↪ T, ∀ i, B (f i) :=
    { toFun c := ⟨⟨fun i => ⟨(c.1.1 i).1, ((hA _).1 c.2 i).1⟩, fun _ _ h => c.1.2 (congrArg Subtype.val h)⟩,
        fun i => ⟨(c.1.1 i).2, ((hA _).1 c.2 i).2⟩⟩
      invFun p := ⟨⟨fun i => (p.1 i, p.2 i), fun _ _ h => p.1.injective (Subtype.ext h)⟩,
        (hA _).2 fun i => ⟨(p.1 i).2, (p.2 i).2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [hB]

theorem card_properClause : Fintype.card (ProperClause n k) = n.descFactorial k * 2 ^ k := by
  simpa using card_filter_properClause (n := n) (k := k) (fun _ => univ) 2 univ (fun _ _ => rfl) (fun _ => True)
    fun _ => by simp only [mem_univ, and_self, implies_true]

/-- The probability that all variables lie in `T` and all signs are among the `b` allowed ones. -/
theorem clauseProb_eq (B : Fin n → Finset Bool) (b : ℕ) (T : Finset (Fin n)) (hB : ∀ v ∈ T, (B v).card = b)
    {A : Clause (Fin n) → Prop}
    (hA : ∀ c : ProperClause n k, A (List.ofFn c.1) ↔ ∀ i, (c.1 i).1 ∈ T ∧ (c.1 i).2 ∈ B (c.1 i).1) :
    clauseProb n k A = (T.card.descFactorial k / n.descFactorial k : ℝ) * (b / 2) ^ k := by
  classical
  rw [clauseProb, card_filter_properClause B b T hB _ hA, card_properClause, div_pow, div_mul_div_comm]
  push_cast; rfl

/-- **Every clause on `k` distinct variables is equally likely**, if the order of its literals is ignored. -/
theorem clauseProb_toFinset_eq (C : Clause (Fin n)) (hk : C.length = k) (distinct : (C.map Prod.fst).Nodup) :
    clauseProb n k (fun D => D.toFinset = C.toFinset) = 1 / (2 ^ k * n.choose k) := by
  have vars : (C.map Prod.fst).toFinset.card = k := by rw [List.toFinset_card_of_nodup distinct, List.length_map, hk]
  rw [clauseProb_eq (fun v => univ.filter fun b => (v, b) ∈ C) 1 (C.map Prod.fst).toFinset, vars,
    Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose]
  · have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    rw [Nat.cast_mul, div_mul_cancel_left₀ this]
    simp
  · intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    refine card_eq_one.2 ⟨l.2, ext fun b => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => congrArg Prod.snd (List.inj_on_of_nodup_map distinct h hl rfl), fun h => h ▸ hl⟩
  · intro c
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun h i => ?_, fun h => eq_of_subset_of_card_le (fun l hl => ?_) ?_⟩
    · have : c.1 i ∈ C := List.mem_toFinset.1 (h ▸ List.mem_toFinset.2 (List.mem_ofFn.2 ⟨i, rfl⟩))
      exact ⟨List.mem_map_of_mem this, this⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 hl)
      exact List.mem_toFinset.2 (h i).2
    · rw [List.toFinset_card_of_nodup (List.nodup_ofFn.2 fun _ _ e => c.2 (congrArg Prod.fst e)), List.length_ofFn]
      exact hk ▸ List.toFinset_card_le C

/-- An assignment falsifies a random clause with probability `2^-k`. -/
theorem clauseProb_not_holds (hk : k ≤ n) (x : Fin n → Bool) : clauseProb n k (fun C => ¬C.Holds x) = (1 / 2) ^ k := by
  rw [clauseProb_eq (fun v => {!x v}) 1 univ (fun _ _ => card_singleton _), card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hk).ne'), one_mul, Nat.cast_one]
  intro c
  simp only [Clause.Holds, List.mem_ofFn, exists_exists_eq_and, not_exists, mem_univ, true_and, mem_singleton]
  exact forall_congr' fun i => by cases x (c.1 i).1 <;> cases (c.1 i).2 <;> simp

theorem clauseProb_holds (hk : k ≤ n) (x : Fin n → Bool) : clauseProb n k (fun C => C.Holds x) = 1 - (1 / 2) ^ k := by
  linarith [clauseProb_not hk fun C => C.Holds x, clauseProb_not_holds hk x]

/-- Drawing without replacement stays in a subset less often than drawing with replacement. -/
private theorem descFactorial_mul_pow_le {t : ℕ} (h : t ≤ n) (k : ℕ) :
    t.descFactorial k * n ^ k ≤ t ^ k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (t - k) * n ≤ t * (n - k) := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm t k]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc _ = (t - k) * n * (t.descFactorial k * n ^ k) := by ring
      _ ≤ t * (n - k) * (t ^ k * n.descFactorial k) := Nat.mul_le_mul step ih
      _ = _ := by ring

/-- A random clause lies within the set `T` of variables with probability at most `(|T|/n)^k`. -/
theorem clauseProb_within_le (hk : k ≤ n) (T : Finset (Fin n)) :
    clauseProb n k (fun C => ∀ l ∈ C, l.1 ∈ T) ≤ (T.card / n : ℝ) ^ k := by
  have pos := Nat.descFactorial_pos.2 hk
  rw [clauseProb_eq (fun _ => univ) 2 T (fun _ _ => rfl) fun c => by
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, mem_univ, and_true]]
  rw [show ((2 : ℕ) / 2 : ℝ) = 1 by norm_num, one_pow, mul_one, div_pow,
    div_le_div_iff₀ (Nat.cast_pos.2 pos) (by exact_mod_cast pos.trans_le (Nat.descFactorial_le_pow n k))]
  exact_mod_cast descFactorial_mul_pow_le (by simpa using card_le_univ T) k

end ProofSystems.RandomCNF
