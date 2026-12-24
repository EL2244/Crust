import MerklePuzzles.Cost.Numbers

/-!
# Finding the first record with a key

A record `k` precedes the record `i` exactly if, after dropping the same number of low bits from both, `k` is one less
than `i`. So a logarithmic number of tallies shows which records are the first with their key.
-/

noncomputable section
namespace MerklePuzzles
open Classical

/-- The least position with the property `p`, if there is one. -/
def first {m : ℕ} (p : Fin m → Prop) : Option (Fin m) := Fin.find? (p ·)

theorem first_eq_some {m : ℕ} {p : Fin m → Prop} {i : Fin m} : first p = some i ↔ p i ∧ ∀ k < i, ¬ p k := by
  simp only [first, Fin.find?_eq_some_iff, decide_eq_true_eq, decide_eq_false_iff_not]

theorem first_eq_none {m : ℕ} {p : Fin m → Prop} : first p = none ↔ ∀ i, ¬ p i := by
  simp only [first, Fin.find?_eq_none_iff, decide_eq_false_iff_not]

theorem lt_iff_drop_bits {L k i : ℕ} (short : i < 2 ^ L) : k < i ↔ ∃ l : Fin L, k / 2 ^ l.val + 1 = i / 2 ^ l.val := by
  refine ⟨fun lt => ?_, fun ⟨l, eq⟩ => Nat.lt_of_div_lt_div (c := 2 ^ l.val) (by omega)⟩
  induction L generalizing k i with
  | zero => omega
  | succ L ih =>
    by_cases next : k + 1 = i
    · exact ⟨0, by simpa⟩
    · obtain ⟨l, eq⟩ := ih (k := k / 2) (i := i / 2) (by omega) (by omega)
      exact ⟨l.succ, by simpa only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using eq⟩

variable [Scale] [Model] {J K X : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]
  [∀ N, Stored (K N)] [∀ N, Numbered (K N)] [Index K] {m : ℕ → ℕ} {a b c : ℝ}

/-- **Fact 8.5.** For each query, the first record that has it as its key. -/
protected theorem Fast.first [Param m] [records : Grows m b] [Count J c] {key : ∀ N, X N → Fin (m N) → K N}
    {query : ∀ N, X N → J N → K N} (hk : Fast a key) (hq : Fast a query) (le : max b c ≤ a := by exponents) :
    Fast a fun N x j => first fun i => key N x i = query N x j := by
  obtain ⟨d, short⟩ := records.poly.exists_lt_two_pow
  obtain ⟨hb, hc⟩ := max_le_iff.1 le
  have range {N : ℕ} (i : Fin (m N)) (l : ℕ) : i.val / 2 ^ l < m N := (Nat.div_le_self ..).trans_lt i.2
  have earlier := Fast.tally (a := a)
    (hk.step fun N _ key (p : Fin (m N) × Fin (d * logScale N)) =>
      (number (key p.1), p.2, (⟨p.1.val / 2 ^ p.2.val + 1, Nat.succ_lt_succ (range ..)⟩ : Fin (m N + 1))))
    (hk.step fun N _ _ (_ : Fin (m N) × Fin (d * logScale N)) => 1)
    (hk.step fun N _ key (p : Fin (m N) × Fin (d * logScale N)) =>
      (number (key p.1), p.2, (⟨p.1.val / 2 ^ p.2.val, Nat.lt_succ_of_lt (range ..)⟩ : Fin (m N + 1))))
  have marks : Fast a fun N x (i : Fin (m N)) => if ∀ k < i, key N x k ≠ key N x i then i.val + 1 else 0 :=
    (earlier.step fun N _ earlier (i : Fin (m N)) => if ∀ l, earlier (i, l) = 0 then i.val + 1 else 0).of_eq
      fun N x => funext fun i => by
        refine if_congr ?_ rfl rfl
        simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, ite_eq_right_iff, Prod.mk.injEq, Fin.mk.injEq,
          number.injective.eq_iff, one_ne_zero, imp_false, Prod.forall, true_imp_iff, Fin.lt_def,
          lt_iff_drop_bits (i.2.trans (short N))]
        exact ⟨fun h k ⟨l, eq⟩ same => h l k l ⟨same, rfl, eq⟩, fun h l k l' ⟨same, hl, eq⟩ => h k ⟨l, hl ▸ eq⟩ same⟩
  refine ((Fast.tally hk marks hq).step fun N _ total (j : J N) =>
    if h : 0 < total j ∧ total j ≤ m N then some (⟨total j - 1, by omega⟩ : Fin (m N)) else none).of_eq
    fun N x => funext fun j => ?_
  have term (i : Fin (m N)) :
      (if key N x i = query N x j then if ∀ k < i, key N x k ≠ key N x i then i.val + 1 else 0 else 0) =
        if (first fun i => key N x i = query N x j) = some i then i.val + 1 else 0 := by
    by_cases same : key N x i = query N x j <;> simp [first_eq_some, same]
  have decode (found : Option (Fin (m N))) (total : ℕ) (eq : total = ∑ i, if found = some i then i.val + 1 else 0) :
      (if h : 0 < total ∧ total ≤ m N then some (⟨total - 1, by omega⟩ : Fin (m N)) else none) = found := by
    rcases found with _ | i <;> simp at eq <;> simp [eq, Nat.succ_le_iff]
  exact decode _ _ (Finset.sum_congr rfl fun i _ => term i)

end MerklePuzzles
