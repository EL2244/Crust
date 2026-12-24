import RangeAvoidance.Oracles.Consistent
import RangeAvoidance.Smart.DecisionTrees
import RangeAvoidance.Smart.Machines
import RangeAvoidance.Smart.Construction

/-!
# An oracle against smart access

The stage `m` takes the first `√m` machines, each with every advice string, and writes their truth tables at the length `m`
into the oracle. A table whose machine is smart on the finished oracle is then read by a single oracle gate
(Proposition 5.2).
-/

noncomputable section

namespace RangeAvoidance

open Complexity Filter

namespace Smart

/-- A language with smart access has a machine whose truth tables, with the right advice, are those of the language. -/
theorem exists_machine {A L : Lang} {advice : ℕ → ℕ} (hL : L ∈ ESmart (prMAWith A) advice) :
    ∃ M : Machine, ∀ m, ∃ u : List Bool, u.length = advice m ∧ M.Tabulates m u A.boolIndicator (atLength L m) := by
  obtain ⟨Q, ⟨V, c, ⟨arthur, arthur_fast, decides, -⟩, yes, no⟩, main, main_fast, right⟩ := hL
  have accepts (y) : arthur.run A.boolIndicator y = true ↔ y ∈ V := by
    rw [show arthur.run A.boolIndicator = V.boolIndicator from decides, boolIndicator_eq_true]
  let M : Machine := ⟨main, arthur, c, main_fast, arthur_fast⟩
  have consistent := solvedBy_yes Q
  have answers (y : List Bool) (promise : y ∈ Q.yes ∪ Q.no) : M.Answers A.boolIndicator y (Q.yes.boolIndicator y) := by
    simp only [Machine.Answers, M, accepts]
    rcases promise with hy | hy
    · obtain ⟨w, short, likely⟩ := yes y hy
      exact consistent.1 y hy ▸ ⟨⟨w, short⟩, likely⟩
    · exact consistent.2 y hy ▸ fun w => no y hy w.1
  refine ⟨M, fun m => (right m).imp fun u ⟨length, smart⟩ => ⟨length, fun x => ?_⟩⟩
  obtain ⟨output, promise⟩ := smart _ consistent (List.ofFn x) List.length_ofFn
  refine ⟨_, ?_, output.symm⟩
  generalize (List.ofFn x, u, 2 ^ m) = input at promise
  suffices ∀ k ≤ main.rounds input, M.SmartUpTo input k A.boolIndicator (main.answers Q.yes.boolIndicator input k) from
    this _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨_, ih (by omega), _, answers _ (promise k hk), rfl⟩

/-- One oracle gate reads a table that stands in the oracle. -/
theorem inOracleSize_of_stored {A : Lang} {m s : ℕ} {f : (Fin m → Bool) → Bool} (u : List Bool)
    (stored : ∀ x, A.boolIndicator (u ++ List.ofFn x) = f x) (small : u.length + m < s) : InOracleSize A f s := by
  let wire (i : Fin (u.length + m)) : Source (Fin m) 1 :=
    if h : i.val < u.length then .const u[i.val] else .input ⟨i.val - u.length, by omega⟩
  refine ⟨⟨1, fun _ => ⟨u.length + m, fun v => A.boolIndicator (List.ofFn v)⟩, fun _ => wire, fun _ => .gate 0,
    fun _ i _ eq => ?_⟩, fun x => ?_, fun _ => .inr fun _ => rfl, ?_⟩
  · dsimp only [wire] at eq
    split at eq <;> cases eq
  · rw [← stored, Circuit.eval]
    dsimp only
    rw [Circuit.value]
    refine congrArg A.boolIndicator (List.ext_getElem (by simp) fun i _ _ => ?_)
    rw [List.getElem_ofFn, List.getElem_append]
    split <;> rename_i eq <;> dsimp only [wire] at eq <;> split at eq <;> cases eq <;> simp [*]
  · rw [Fin.sum_univ_one]
    dsimp only
    split <;> omega

/-- The stages up to `m` lengthen the prefix by at most `4 m ^ (j + 3)` bits. -/
theorem total_length_le {j m : ℕ} (bits : ℕ → ℕ) (few : ∀ k, bits k ≤ Nat.log 2 (k ^ j)) (pos : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), k.sqrt * 2 ^ bits k * (k * k.sqrt + 1) ≤ 4 * m ^ (j + 3) := by
  have stage (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : k.sqrt * 2 ^ bits k * (k * k.sqrt + 1) ≤ 2 * m ^ (j + 2) := by
    have le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have advice : 2 ^ bits k ≤ m ^ j :=
      (Nat.pow_le_pow_right two_pos ((few k).trans (Nat.log_mono_right (Nat.pow_le_pow_left le j)))).trans
        (Nat.pow_log_le_self 2 (by positivity))
    calc _ = 2 ^ bits k * (k * (k.sqrt * k.sqrt) + k.sqrt) := by ring
      _ ≤ m ^ j * (m * m + m * m) := Nat.mul_le_mul advice (Nat.add_le_add (Nat.mul_le_mul le ((Nat.sqrt_le k).trans le))
          ((Nat.sqrt_le_self k).trans (le.trans (Nat.le_mul_self m))))
      _ = _ := by ring
  calc _ ≤ (m + 1) * (2 * m ^ (j + 2)) := (Finset.sum_le_sum stage).trans (by simp)
    _ ≤ (m + m) * (2 * m ^ (j + 2)) := by gcongr
    _ = _ := by ring

theorem exists_oracle_small_circuits {j : ℕ} {advice : ℕ → ℕ} (little : ∀ m, 2 ≤ m → advice m ≤ Nat.log 2 (m ^ j)) :
    ∃ A : Lang, ∀ L ∈ ESmart (prMAWith A) advice, ∃ c, ∀ᶠ m in atTop, InOracleSize A (atLength L m) (c * m ^ (j + 3)) := by
  let bits (m : ℕ) := min (advice m) (Nat.log 2 (m ^ j))
  obtain ⟨index, injective⟩ := exists_injective_nat Machine
  obtain ⟨A, stored⟩ := exists_oracle (I := fun m => Fin m.sqrt × (Fin (bits m) → Bool))
    (fun m i A z => ∃ M, index M = i.1.val ∧ M.Tabulates m (List.ofFn i.2) A z) fun m => m * m.sqrt
  have same := boolIndicator_setOf A
  refine ⟨{s | A s = true}, fun L hL => ⟨6, ?_⟩⟩
  obtain ⟨M, tabulates⟩ := exists_machine hL
  obtain ⟨c, stable⟩ := M.stable_tabulates j
  refine eventually_atTop.2 ⟨(index M + 3 * c + 2) ^ 2, fun m large => ?_⟩
  have large : index M + 3 * c + 2 ≤ m.sqrt := Nat.le_sqrt'.2 large
  have two : 2 ≤ m := le_trans (by omega) (Nat.sqrt_le_self m)
  obtain ⟨u, length, table⟩ := tabulates m
  have short : u.length ≤ m * j := length.trans_le <| (little m two).trans <|
    (Nat.log_mono_right (Nat.pow_le_pow_left Nat.lt_two_pow_self.le j)).trans (by rw [← pow_mul, Nat.log_pow one_lt_two])
  obtain ⟨v, rfl⟩ : ∃ v : Fin (bits m) → Bool, List.ofFn v = u :=
    (show u.length = bits m from length.trans (min_eq_left (little m two)).symm) ▸ ⟨fun i => u[i.val], by simp⟩
  obtain ⟨address, bound, reads⟩ := stored m (⟨index M, by omega⟩, v)
    ⟨2 ^ ((m + 2) * c), Nat.pow_lt_pow_right one_lt_two (by nlinarith [Nat.zero_le (index M)]),
      (stable m _ short).mono le_rfl fun _ _ ⟨_, eq, out⟩ => injective eq ▸ out⟩ _ ⟨M, rfl, same ▸ table⟩
  refine inOracleSize_of_stored address (same.symm ▸ reads) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at bound
  have := total_length_le bits (fun _ => min_le_right _ _) (Nat.le_of_succ_le two)
  have := Nat.le_self_pow (n := j + 3) (by omega) m
  omega

end Smart

/-- **Proposition 5.2.** -/
theorem oracle_against_smart_access : OracleAgainstSmartAccess := fun _ => Smart.exists_oracle_small_circuits fun _ _ => le_rfl

/-- The case of one bit of advice. -/
theorem smart_bound_does_not_relativize : SmartBoundDoesNotRelativize :=
  Smart.exists_oracle_small_circuits (j := 1) fun m two => Nat.log_pos one_lt_two (by rwa [pow_one])

end RangeAvoidance
