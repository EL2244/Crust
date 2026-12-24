import StatisticalDifference.LowerBound.Concentration
import StatisticalDifference.LowerBound.Hybrid
import Shared.Cryptography.Ideal.Simulation

/-!
# Random instances that no entropy tells apart

We write the random tables as functions on `m` bits and choose the parameters. Throughout, `N = 2 ^ (m / 16)` bounds the number
of queries, the length of the output and the inverse of the gap. There are about `N ^ 8` indices: so many that collisions are
rare, and so few that each occurs often in the table.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Complexity Cryptography Real

variable {I Y : Type} {m q : ℕ} {α β ε N : ℝ}

/-! ## Tables as pairs of functions -/

/-- The pair of functions that a table describes, given a way to write an index and a sign as a string. -/
def functionsOf (write : I × F2 ↪ Str m) (T : F2 × Str m → I × F2) : FunctionPair m := fun z => write (negateIf z.1 (T z))

theorem distance_functionsOf (write : I × F2 ↪ Str m) (T : F2 × Str m → I × F2) :
    (functionsOf write T).distance = tableDistance T :=
  statDist_map_of_injective (law fun r => negateIf 0 (T (0, r))) (law fun r => negateIf 1 (T (1, r))) write.injective

/-- A query to the functions is a query to the table. -/
theorem FewQueries.exists_on_tables {X : Law (QueryAlg (F2 × Str m) (Str m) Y)} (few : FewQueries X q) (write : I × F2 ↪ Str m) :
    ∃ X' : Law (QueryAlg (F2 × Str m) (I × F2) Y),
      FewQueries X' q ∧ ∀ T, outputEntropy X (functionsOf write T) = outputEntropy X' T := by
  refine ⟨X.map (.subst fun z => .ask z fun e => .ret (write (negateIf z.1 e))), fun A' h T => ?_, fun T => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Law.mem_support_map.1 h
    simpa using few A hA fun z => write (negateIf z.1 (T z))
  · simp only [outputEntropy, Law.map_map, QueryAlg.run_subst]
    rfl

/-! ## Parameters -/

/-- The number `M` of indices leaves room to write them, and makes both the sampling errors and the birthday bound small. -/
theorem exists_number_of_indices (two : 2 ≤ N) (size : N ^ 16 = 2 ^ m) :
    ∃ M : ℕ, 0 < M ∧ M * 2 ≤ 2 ^ m ∧ √(M * 2 / 2 ^ m) + √(1 / M) ≤ 3 / N ^ 4 ∧ N ^ 2 / M ≤ (1 / N) ^ 2 := by
  have N0 : 0 < N := by linarith
  have large (k : ℕ) (h : k ≠ 0) : 2 ≤ N ^ k := two.trans (le_self_pow₀ (by linarith) h)
  obtain ⟨M, below, above⟩ : ∃ M : ℕ, M ≤ N ^ 8 ∧ N ^ 8 ≤ 2 * M :=
    ⟨_, Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (N ^ 8), large 8 (by norm_num)]⟩
  have M0 : (0 : ℝ) < M := by linarith [pow_pos N0 8]
  have product := mul_le_mul_of_nonneg_right below (pow_pos N0 8).le
  have entries : √(M * 2 / N ^ 16) ≤ 3 / 2 / N ^ 4 := sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_pos N0 16]⟩
  have biases : √(1 / M) ≤ 3 / 2 / N ^ 4 := sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, div_le_div_iff₀ M0 (by positivity)]
    linarith⟩
  refine ⟨M, Nat.cast_pos.1 M0, (Nat.cast_le (α := ℝ)).1 ?_, size ▸ (add_le_add entries biases).trans_eq (by ring), ?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_left (large 8 (by norm_num)) M0.le]
  · rw [div_pow, div_le_div_iff₀ M0 (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (large 4 (by norm_num)) (pow_pos N0 4).le]

theorem logb_card_option_le (Y : Type) [Fintype Y] : logb 2 (Fintype.card (Option Y)) ≤ logb 2 (Fintype.card Y) + 1 := by
  rw [Fintype.card_option]
  rcases (Fintype.card Y).eq_zero_or_pos with zero | pos
  · simp [zero]
  have one : (1 : ℝ) ≤ Fintype.card Y := Nat.one_le_cast.2 pos
  calc _ ≤ logb 2 (Fintype.card Y * 2) := logb_le_logb_of_le one_lt_two (by push_cast; linarith) (by push_cast; linarith)
    _ = _ := by rw [logb_mul (ne_of_gt (by linarith)) two_ne_zero, logb_self_eq_one one_lt_two]

/-! ## The instances -/

/-- A random pair that is almost always a yes-instance, and one that is almost always a no-instance, on which every algorithm
with `q` queries and a short output has the same expected entropy, up to about `q ε`. -/
structure HardInstances (α β ε N : ℝ) (yes no : Law (FunctionPair m)) : Prop where
  far : yes.pr (·.distance < α) ≤ 6 / N ^ 2
  near : no.pr (β < ·.distance) ≤ 6 / N ^ 2
  alike : ∀ {Y : Type} [Fintype Y] {X : Law (QueryAlg (F2 × Str m) (Str m) Y)} {q : ℕ}, FewQueries X q → q ≤ N →
    logb 2 (Fintype.card Y) ≤ N + 1 → |yes.ex (outputEntropy X) - no.ex (outputEntropy X)| ≤ q * ε + 10 / N

/-- Lemmas 7.4, 7.6 and 7.7 together. -/
theorem exists_hardInstances (two : 2 ≤ N) (size : N ^ 16 = 2 ^ m) (β0 : 0 ≤ β) (α1 : α ≤ 1) (gap : 1 / N ≤ α - β)
    (large : 16 ≤ R α β) : ∃ yes no : Law (FunctionPair m), HardInstances α β (1 / 2 ^ (R α β / 128)) N yes no := by
  have N0 : 0 < N := by linarith
  obtain ⟨μ, ν, moments, far, near⟩ := exists_momentsMatch β0 (sub_pos.1 ((one_div_pos.2 N0).trans_le gap)) α1 large
  obtain ⟨M, M0, room, accurate, birthday⟩ := exists_number_of_indices two size
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨write⟩ : Nonempty (Fin M × F2 ↪ Str m) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  have margin := pow_le_pow_left₀ (one_div_pos.2 N0).le gap 2
  have markov {μ : Law ℝ} (h : IsSymmetricBias μ) : ((hybrid (F2 × Str m) fun _ : Fin M => μ).pr fun T =>
      (1 / N) ^ 2 / 2 ≤ |tableDistance T - μ.ex abs|) ≤ 6 / N ^ 2 := by
    have error := (ex_abs_tableDistance_sub_le (I := Fin M) (Z := Str m) h.bounded).trans (c := 3 / N ^ 4)
      (by simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using accurate)
    refine ((Law.pr_ge_le _ (fun _ => abs_nonneg _) (by positivity)).trans
      (div_le_div_of_nonneg_right error (by positivity))).trans_eq ?_
    field_simp
    norm_num
  refine ⟨(hybrid _ fun _ => μ).map (functionsOf write), (hybrid _ fun _ => ν).map (functionsOf write), ?_, ?_, ?_⟩
  · simp only [Law.pr_map, distance_functionsOf]
    exact (Law.pr_mono _ fun T low => le_abs.2 (.inr (by linarith))).trans (markov moments.left)
  · simp only [Law.pr_map, distance_functionsOf]
    exact (Law.pr_mono _ fun T high => le_abs.2 (.inl (by linarith))).trans (markov moments.right)
  · intro Y _ X q few le short
    obtain ⟨X', few', same⟩ := few.exists_on_tables write
    have bound := moments.abs_ex_outputEntropy_sub_le few' (δ := (1 / N) ^ 2) <| by
      rw [Fintype.card_fin]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ q.cast_nonneg le 2) M.cast_nonneg).trans birthday
    have length : (1 / N) ^ 2 * logb 2 (Fintype.card (Option Y)) ≤ 2 * (1 / N) :=
      (mul_le_mul_of_nonneg_left (c := 2 * N) (by linarith [logb_card_option_le Y]) (sq_nonneg _)).trans_eq (by field_simp)
    rw [sqrt_sq (by positivity)] at bound
    simp only [Law.ex_map, same, ← mul_one_div 10 N]
    linarith

end StatisticalDifference.LowerBound
