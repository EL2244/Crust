import Majority.Statements.Sanity
import Majority.Background.MonotoneSize
import Majority.Background.Xor
import Majority.Slack
import Majority.ParityLeaves
import Majority.Circuits.Alternation
import Majority.Circuits.LogStar
import Majority.Circuits.Counting
import Majority.Circuits.Markov
import Majority.Circuits.Sorting
import Majority.Limits.Resisting
import Shared.Complexity.Boolean.Compose

/-!
# The definitions mean what they should
-/

namespace Majority
open Complexity Finset

theorem sizes_are_attained : SizesAreAttained := fun _ f =>
  ⟨exists_smallest_formula f, exists_smallest_parityFormula f, exists_smallest_monotoneFormula,
    fun ⟨_, monotone, computes, _⟩ => computes ▸ monotone_of_isMonotone monotone⟩

/-- The lower bound is Khrapchenko's. -/
theorem size_of_parity : SizeOfParity := by
  intro n hn f
  have sensitive (i x) : f (flipAt i x) ≠ f x := by simp [f, parity_flipAt]
  refine ⟨?_, ?_, le_antisymm (Lxor_parity _) (ParityLeaves.one_le_Lxor (sensitive ⟨0, hn⟩ fun _ => false))⟩
  · have h := (ex_sensitivity_sq_le_Φ f).trans (Φ_le_L f)
    simp only [sensitivity, filter_true_of_mem fun i _ => sensitive i _, card_univ, Fintype.card_fin, Law.ex_const] at h
    exact_mod_cast h
  · have h := isMeasure_L.parity_le (S := univ) (g := fun (i : Fin n) x => x i) zero_le_one fun i _ =>
      Nat.cast_le_one.2 (L_variable i)
    rw [card_univ, Fintype.card_fin, mul_one] at h
    exact_mod_cast h

theorem restriction_probabilities : RestrictionProbabilities := by
  intro n p ρ h0 h1
  rw [randomRestriction, Law.mass_pi]
  refine prod_congr rfl fun i _ => ?_
  rw [Law.mass_def, Law.pr_eq, ex_restrictionCell h0 h1]
  rcases ρ i with _ | _ | _ <;> simp [div_eq_mul_inv]

theorem circuits_exist : CircuitsExist := fun _ f =>
  ⟨fun hf => let ⟨F, monotone, computes⟩ := exists_monotoneFormula hf; computes ▸ exists_inSize (fun _ => id) F (.inl monotone),
    let ⟨F, computes⟩ := exists_formula f; computes ▸ exists_inSize (B := andOrNot) (fun _ => .inl) F (.inr (.inr rfl))⟩

theorem inverters_exist : InvertersExist := by
  intro n
  let C : Circuit (Fin n) (Fin n) :=
    { size := n, gate := fun _ => notGate, arg := fun j _ => .input j, out := .gate, acyclic := nofun }
  refine ⟨C, fun _ => .inr rfl, fun i => ⟨i, fun x => ?_⟩, rfl, ⟨fun _ => 0, nofun⟩, ?_⟩
  · change C.value x i = _
    rw [Circuit.value]
    rfl
  · exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans (by simp [C])

theorem alternation_examples : AlternationExamples := by
  refine fun n => ⟨fun f hf => csSup_le' fun m ⟨x, chain⟩ => not_lt.1 fun two => ?_,
    le_antisymm (csSup_le' fun m ⟨x, chain⟩ => (chain_le_card chain).trans (Fintype.card_fin n).le) ?_⟩
  · obtain ⟨⟨le₀, ne₀⟩, le₁, ne₁⟩ := And.intro (chain 0 (by omega)) (chain 1 two)
    exact (by decide : ∀ a b c : Bool, a ≤ b → a ≠ b → b ≤ c → ¬b ≠ c) _ _ _ (hf le₀) ne₀ (hf le₁) ne₁
  · refine le_alternation (x := fun k i => i.1 < k) fun k hk => ⟨fun i => by simp [Bool.le_iff_imp]; omega, ?_⟩
    have step : (fun i : Fin n => decide (i.1 < k + 1)) = flipAt ⟨k, hk⟩ fun i => decide (i.1 < k) :=
      funext fun i => by rw [flipAt_apply]; grind
    rw [step, parity_flipAt]
    simp

theorem log_star_of_towers : LogStarOfTowers := ⟨logStar_mono, logStar_one, fun _ => logStar_two_pow⟩

/-! ## Functions that meet the hypotheses, and functions that fail them -/

/-- Majority jumps at the middle. Parity jumps nowhere. -/
theorem jump_examples {n : ℕ} : JumpsAt (majority n) (n / 2) ∧
    ∀ k, 1 ≤ k → k < n → ¬JumpsAt (parity univ : BoolFn (Fin n)) k := by
  refine ⟨fun x y hx hy => by simp only [majority, ne_eq, decide_eq_decide]; omega, fun k low high jump => ?_⟩
  obtain ⟨x, hx⟩ := ParityLeaves.exists_ones_eq (ι := Fin n) (k := k - 1) (by simp; omega)
  obtain ⟨y, hy⟩ := ParityLeaves.exists_ones_eq (ι := Fin n) (k := k + 1) (by simp; omega)
  refine jump x y (by omega) hy ?_
  simp only [parity_eq_decide, ← ones_eq_card, decide_eq_decide]
  omega

/-- So Corollary 8.3 applies to majority. -/
theorem majority_with_parity_leaves : ∃ c > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → c * n ^ 2 ≤ Lxor (majority n) := by
  obtain ⟨c, hc, bound⟩ := quadratic_with_parity_leaves
  refine ⟨c / 9, by positivity, fun n hn => le_trans ?_ (bound n (n / 2) _ (by omega) (by omega) jump_examples.1)⟩
  have third : (n : ℝ) ≤ 3 * (min (n / 2) (n - n / 2) : ℕ) := by norm_cast; omega
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n.cast_nonneg third 2) hc.le]

/-- The conclusion of Remark 14.2: the shrinkage of Theorem 3.1 is false unless log M = Ω(1/ε). -/
theorem range_of_rates_is_needed : ∃ c > (0 : ℝ), ∀ ε M : ℝ, 1 ≤ M →
    (∀ (n : ℕ) (f : BoolFn (Fin n)), ∃ p : ℝ, 1 / M ≤ p ∧ p ≤ 1 ∧
      (randomRestriction (Fin n) p).ex (fun ρ => Lxor (restrict f ρ)) ≤ ε * p ^ 2 * L f + M) →
    c ≤ ε * (1 + Real.logb 2 M) := by
  obtain ⟨c, hc, resists⟩ := some_function_resists
  refine ⟨c, hc, fun ε M hM shrinks => ?_⟩
  obtain ⟨n, f, lower⟩ := resists (1 / M) 1 M (by positivity) ((div_le_one (by positivity)).2 hM) le_rfl
  obtain ⟨p, low, high, upper⟩ := shrinks n f
  have both := (lower p low high).trans_le upper
  rw [one_div_one_div, add_lt_add_iff_right, mul_assoc, mul_assoc] at both
  have := Real.logb_nonneg one_lt_two hM
  exact ((div_lt_iff₀ (by positivity)).1 (lt_of_mul_lt_mul_right both (by positivity))).le

/-- A threshold function is a threshold with any gap. A constant is not. -/
theorem gap_threshold_examples {n k ℓ : ℕ} (gap : 1 ≤ ℓ) : IsGapThreshold (threshold n k) k ℓ ∧
    (ℓ ≤ k → k ≤ n → ∀ b, ¬IsGapThreshold (fun _ : Fin n → Bool => b) k ℓ) := by
  refine ⟨fun x => by simp [threshold]; omega, fun low high b h => ?_⟩
  have one := (h fun _ => true).1 (by simpa [ones_eq_card] using high)
  have zero := (h fun _ => false).2 (by simpa [ones_eq_card] using low)
  cases one.symm.trans zero

/-- Majority and parity meet the hypotheses of Theorem 17.3. -/
theorem counting_circuits_exist {n : ℕ} (hn : 2 ≤ n) : ∀ f ∈ [majority n, parity univ], ∃ C : Circuit (Fin n) Unit,
    C.Over andOrNot ∧ Computes C f ∧ C.size ≤ 352 * n ∧ C.DepthAtMost (352 * Nat.log 2 n) := by
  have symmetric (φ : ℕ → Bool) := (Counting.inSizeDepth_symmetric (Nat.lt_pow_succ_log_self one_lt_two n).le φ).mono
    (show _ ≤ 352 * n by have := Nat.pow_log_le_self 2 (x := n) (by omega); omega)
    (show _ ≤ 352 * Nat.log 2 n by have := Nat.log_pos one_lt_two hn; omega)
  suffices h : ∀ f ∈ [majority n, parity univ], InSizeDepth andOrNot f (352 * n) (352 * Nat.log 2 n) from fun f hf =>
    let ⟨C, basis, size, depth, eval⟩ := h f hf
    ⟨C, basis, ⟨(), fun x => by rw [eval]⟩, size, depth⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨symmetric (n < 2 * ·), (symmetric (· % 2 = 1)).congr fun x => by rw [parity_eq_decide, ones_eq_card]⟩

/-- The models hold the textbook constructions for majority: adders unfold to a formula of polynomial size, and
Batcher's network is a monotone circuit. -/
theorem majority_upper_bounds {n : ℕ} (hn : 1 ≤ n) : L (majority n) ≤ 2 ^ 38 * n ^ 32 ∧
    InSizeDepth .monotone (majority n) (n * Nat.clog 2 n ^ 2) (Nat.clog 2 n ^ 2) := by
  refine ⟨?_, majority_eq_threshold n ▸ Sorting.inSizeDepth_threshold (by omega) (by omega)⟩
  have binary (g : Gate) : andOrNot g → GateSet.binary g := by
    rintro ((rfl | rfl) | rfl) <;> simp [GateSet.binary, Gate.and, Gate.or, notGate]
  obtain ⟨F, size, -, eval⟩ := ((Counting.inSizeDepth_symmetric (Nat.lt_pow_succ_log_self one_lt_two n).le
    (n < 2 * ·)).mono_gates binary).inFormula
  calc L (majority n) ≤ F.size := (show F.eval = majority n from eval) ▸ L_le_size F
    _ ≤ 2 ^ 38 * (2 ^ Nat.log 2 n) ^ 32 := size.trans_eq (by rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, Nat.succ_eq_add_one]; ring)
    _ ≤ _ := by gcongr; exact Nat.pow_log_le_self 2 (by omega)

end Majority
