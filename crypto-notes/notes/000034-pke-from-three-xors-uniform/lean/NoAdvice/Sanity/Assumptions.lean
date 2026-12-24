import NoAdvice.Definitions
import Shared.Complexity.PolyTime
import Shared.Cryptography.Noise.Local

/-! # Tests of the assumptions

Our attackers are probabilistic polynomial-time algorithms in the library's sense, so our forms of one-wayness and LPN
follow from the textbook ones and are no easier to refute. The assumptions fail for problems that are easy. The noisy
ones hold outright where the outputs ignore the key, which the theorems exclude. -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography

/-- An algorithm with polynomially many coins runs in probabilistic polynomial time. -/
theorem RunsIn.ppt {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] {j : ℕ} {A : ∀ n, X n → Law (Y n)}
    (h : RunsIn (· ^ j) A) : PPT A := by
  obtain ⟨run, time, eq⟩ := h
  have call : PolyTime fun p : Σ n, Str (n ^ j) × X n => run p.1 p.2 := time
  exact ⟨fun p => p.1 ^ j, fun p coins => run p.1 (coins, p.2), by polytime, by unfold Efficient; polytime,
    fun _ => eq ..⟩

/-- **One-wayness in the textbook sense implies our assumption.** -/
theorem hardToInvert_of_negligible {k : ℕ} {P : Str k → F2} {distinct : Bool} {m : ℕ → ℕ}
    (h : ∀ A : ∀ n, Tuples n (m n) k × Str (m n) → Law (Str n), PPT A → Cryptography.Negligible fun n =>
      ((hypergraph distinct (n + 1) (m (n + 1)) k).prod (unif _)).ex fun (G, x) =>
        (A _ (G, localFunction P G x)).pr (localFunction P G · = localFunction P G x)) (j : ℕ) :
    HardToInvert P distinct m 1 (· ^ j) := fun A time => by
  have small := (h A time.ppt 0).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by simp))
  obtain ⟨N, small⟩ := eventually_atTop.1 small
  have all (n : ℕ) [NeZero n] (large : N + 2 ≤ n) : (((hypergraph distinct n (m n) k).prod (unif _)).ex fun (G, x) =>
      (A n (G, localFunction P G x)).pr (localFunction P G · = localFunction P G x)) ≤ 1 - 1 / n ^ 1 := by
    have half : (1 / n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (mod_cast le_of_add_le_right large)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
    have := small n (by omega)
    rw [pow_zero, one_mul] at this
    exact this.trans (by rw [pow_one]; linarith)
  exact (eventually_ge_atTop (N + 2)).mono fun u large => all _ (large.trans Nat.lt_two_pow_self.le)

/-- **LPN in the textbook sense implies our assumption.** -/
theorem lpnHard_of_indistinguishable {q C : ℕ} {η : ℕ → ℝ}
    (h : UniformlyIndistinguishable (fun n => (Cryptography.lpn (n ^ q) ((n ^ q) ^ C) (η n)).sample) fun _ => unif _)
    (j : ℕ) : LpnHard q C η (· ^ j) := fun D time => by
  have small := (h D time.ppt j).eventually (ge_mem_nhds zero_lt_one)
  refine ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually small).mono fun u small => ?_
  exact (le_div_iff₀' (by positivity)).2 (by simpa using small)

variable {k c : ℕ} {distinct : Bool} {m T : ℕ → ℕ}

/-- An algorithm that uses no coins. -/
theorem RunsIn.of_efficient {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] {f : ∀ n, X n → Y n}
    (h : Efficient f) : RunsIn T fun n x => .pure (f n x) := by
  unfold Efficient at h
  exact ⟨fun n x => f n x.2, by unfold Efficient; polytime, fun _ _ => (law_const _).symm⟩

/-- **The coins are a clock.** With 2^n of them an attacker has the time to try all keys. -/
theorem not_hardToInvert_exponential (P : Str k → F2) : ¬HardToInvert P distinct m c (2 ^ ·) := fun h => by
  classical
  let search (n : ℕ) (y : Str (2 ^ n) × Tuples n (m n) k × Str (m n)) : Str n :=
    ((allOf (Str n)).find? fun x => localFunction P y.2.1 x = y.2.2).getD 0
  have fast : Efficient search := by
    have coins : PolyTime fun a : Σ n, Str (2 ^ n) × Tuples n (m n) k × Str (m n) => a.2.1 := by polytime
    have outputs : PolyTime fun a : Σ n, Str (2 ^ n) × Tuples n (m n) k × Str (m n) => a.2.2.2 := by polytime
    have time := (PTime.of_listed_fin coins.ptime.listed).pbound
    have length := PTime.of_listed_fin outputs.ptime.listed
    have keys : Listed enc fun a : Σ n, Str (2 ^ n) × Tuples n (m n) k × Str (m n) => Str a.1 :=
      .words PTree.self.fst time
    unfold Efficient search localFunction
    polytime
  obtain ⟨u, fails⟩ := (h (fun n y => law fun coins => search n (coins, y)) ⟨search, fast, fun _ _ => rfl⟩).exists
  refine absurd (le_trans (Law.const_le_ex _ fun (G, x) => (Law.pr_eq_one_iff.2 fun x' eq => ?_).ge) fails)
    (not_le.2 (sub_lt_self _ (by positivity)))
  obtain ⟨coins, rfl⟩ := mem_support_law.1 eq
  obtain ⟨x', found⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun y => localFunction P G y = localFunction P G x)).2 ⟨x, mem_allOf x, by simp⟩)
  simpa [search, found] using List.find?_some found

/-- **A function that shows key bits is inverted.** The attacker reads both the positions and the outputs. -/
theorem not_hardToInvert_projection : ¬HardToInvert (fun z : Str 1 => z 0) distinct m c T := fun h => by
  have outputs : PolyTime fun a : Σ n, Tuples n (m n) 1 × Str (m n) => a.2.2 := by polytime
  have length := PTime.of_listed_fin outputs.ptime.listed
  obtain ⟨u, fails⟩ := (h _ (.of_efficient (f := fun n y (v : Fin n) => if ∃ i, y.1 i 0 = v ∧ y.2 i = 1 then 1 else 0)
    (by unfold Efficient; polytime))).exists
  refine absurd (le_trans (Law.const_le_ex _ fun (G, x) => (Law.pr_eq_one_iff.2 fun x' eq => ?_).ge) fails)
    (not_le.2 (sub_lt_self _ (by positivity)))
  obtain rfl : x' = _ := by simpa using eq
  funext i
  have bit (b : F2) : (if b = 1 then 1 else 0) = b := by revert b; decide
  refine Eq.trans (if_congr ⟨fun ⟨i', same, one⟩ => ?_, fun one => ⟨i, rfl, one⟩⟩ rfl rfl) (bit _)
  exact (congrArg x same).symm.trans one

/-- **With n² outputs it shows the whole key.** -/
theorem not_keyHidden_projection (long : ∀ᶠ n in atTop, n * n ≤ m n) :
    ¬KeyHidden (fun _ (z : Str 1) => .pure (z 0)) distinct m c T := fun h => by
  have powers := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  have outputs : PolyTime fun a : Σ n, Tuples n (m n) 1 × Str (m n) => a.2.2 := by polytime
  have length := PTime.of_listed_fin outputs.ptime.listed
  have small := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (c + 1)).comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds one_pos)
  obtain ⟨u, fails, long, small⟩ := ((h _ (.of_efficient
    (f := fun n y (v : Fin n) => if ∃ i, y.1 i 0 = v ∧ y.2 i = 1 then 1 else 0) (by unfold Efficient; polytime))).and
    (powers.eventually (long.and small))).exists
  have tuples (n : ℕ) [NeZero n] : hypergraph distinct n (m n) 1 = (unif (Fin 1 → Fin n)).iid _ := by
    have all : (Function.Injective : (Fin 1 → Fin n) → Prop) = fun _ => True :=
      funext fun f => eq_true (Function.injective_of_subsingleton f)
    cases distinct
    exacts [unif_fun .., by simp [hypergraph, distinctTuples, all]]
  simp only [tuples, plantedLocal, Law.pi_pure, Law.ex_bind, Law.ex_map, Law.ex_pure, Function.comp] at fails small
  have pos : (1 : ℝ) ≤ (2 ^ u : ℕ) := mod_cast Nat.one_le_two_pow
  set n := 2 ^ u
  have missed (v : Fin n) : (((unif (Fin 1 → Fin n)).iid (Fin (m n))).pr fun G => ∀ i, ¬G i = fun _ => v) ≤
      Real.exp (-n) := by
    rw [Law.pr_iid_forall _ (¬· = fun _ => v), Law.pr_not, pr_unif_eq]
    simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
    have each : (1 : ℝ) - 1 / n ≤ Real.exp (-(1 / n)) := by linarith [Real.add_one_le_exp (-(1 / n : ℝ))]
    have nonneg : (0 : ℝ) ≤ 1 - 1 / n := sub_nonneg.2 ((div_le_one (by linarith)).2 pos)
    refine (pow_le_pow_left₀ nonneg each _).trans ((Real.exp_nat_mul ..).ge.trans (Real.exp_le_exp.2 ?_))
    rw [mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by linarith)]
    exact_mod_cast long
  have some := Law.pr_exists_le_card_mul_const _ missed
  have covered := Law.pr_not ((unif (Fin 1 → Fin n)).iid (Fin (m n))) fun G => ∃ v, ∀ i, ¬G i = fun _ => v
  have rare : (n : ℝ) * Real.exp (-n) < 1 / n ^ c := by
    rw [lt_div_iff₀ (by positivity)]
    exact lt_of_eq_of_lt (by ring) small
  rw [Fintype.card_fin] at some
  refine absurd (le_trans (Law.pr_le_ex _ (E := fun G => ¬∃ v, ∀ i, ¬G i = fun _ => v)
    (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) fun G all => Law.const_le_ex _ fun x =>
      (Law.pr_eq_one_iff.2 fun x' eq => .inl ?_).ge) fails) (not_le.2 (covered ▸ by linarith))
  obtain rfl : x' = _ := by simpa using eq
  funext v
  obtain ⟨i, hi⟩ : ∃ i, G i = fun _ => v := by simpa using not_exists.1 all v
  have bit (b : F2) : (if b = 1 then 1 else 0) = b := by revert b; decide
  exact Eq.trans (if_congr ⟨fun ⟨_, same, one⟩ => same ▸ one, fun one => ⟨i, congrFun hi 0, by rwa [hi]⟩⟩ rfl rfl)
    (bit _)

open Matrix in
/-- A test that accepts the vectors A s tells them from uniform ones. -/
theorem pr_in_range {a b : ℕ} (A : Matrix (Fin b) (Fin a) F2) :
    ((unif (Str b)).pr fun y => ∃ s, A *ᵥ s = y) ≤ 2 ^ a / 2 ^ b :=
  (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ b) fun s =>
    ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq _)).trans_le (by simp)).trans_eq (by simp [div_eq_mul_inv])

open Matrix in
/-- **LPN without noise is easy,** by Gaussian elimination. -/
theorem not_lpnHard_without_noise {q C : ℕ} (pos : 0 < q) (many : 2 ≤ C) (three : ∀ᶠ n in atTop, 3 ≤ T n) :
    ¬LpnHard q C 0 T := fun h => by
  classical
  have powers := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  have test : Efficient fun n (y : Matrix (Fin ((n ^ q) ^ C)) (Fin (n ^ q)) F2 × Str ((n ^ q) ^ C)) =>
    if ∃ s, y.1 *ᵥ s = y.2 then (1 : F2) else 0 := by unfold Efficient; polytime
  obtain ⟨u, fails, three, two⟩ :=
    ((h _ (.of_efficient test)).and ((powers.eventually three).and (powers.eventually_ge_atTop 2))).exists
  generalize 2 ^ u = n at fails three two
  have long : n ^ q + 1 ≤ (n ^ q) ^ C := by
    have := two.trans (Nat.le_self_pow pos.ne' n)
    have := Nat.pow_le_pow_right (show 0 < n ^ q by omega) many
    nlinarith
  have noiseless : bernoulliBits (Fin ((n ^ q) ^ C)) 0 = .pure 0 := by
    rw [bernoulliBits, bernoulliBit, coin_zero]
    exact Law.pi_pure _
  have half : (2 : ℝ) ^ n ^ q / 2 ^ (n ^ q) ^ C ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ one_le_two long
  have third : (1 : ℝ) / T n ≤ 1 / 3 := one_div_le_one_div_of_le three_pos (mod_cast three)
  have uniform := (unif (Matrix (Fin ((n ^ q) ^ C)) (Fin (n ^ q)) F2)).ex_le_const fun A => (pr_in_range A).trans half
  replace fails := (le_abs_self _).trans fails
  simp [NoisyEquations.sample, NoisyEquations.planted, Cryptography.lpn, noiseless, Law.pr_pure, ex_unif_pair] at fails
  simp only [Law.pr_eq] at uniform
  rw [one_div] at third
  linarith

open Matrix in
/-- **So is sparse LPN without noise.** -/
theorem not_outputsHidden_without_noise (long : ∀ᶠ n in atTop, 2 * n ≤ m n) :
    ¬OutputsHidden (k := k) (fun _ => noisyXor 0) (1 / 2) distinct m c T := fun h => by
  classical
  have powers := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  have outputs : PolyTime fun a : Σ n, Tuples n (m n) k × Str (m n) => a.2.2 := by polytime
  have length := PTime.of_listed_fin outputs.ptime.listed
  have test : Efficient fun n (y : Tuples n (m n) k × Str (m n)) =>
    if ∃ s, incidence y.1 *ᵥ s = y.2 then (1 : F2) else 0 := by unfold Efficient; polytime
  have small := (tendsto_pow_const_div_const_pow_of_one_lt c (one_lt_two (α := ℝ))).eventually (gt_mem_nhds one_pos)
  obtain ⟨u, fails, long, small⟩ := ((h _ (.of_efficient test)).and (powers.eventually (long.and small))).exists
  have pos := Nat.two_pow_pos u
  dsimp only at fails
  generalize hypergraph distinct (2 ^ u) (m (2 ^ u)) k = tuples at fails
  generalize 2 ^ u = n at tuples fails long small pos
  have noiseless : bernoulliBits (Fin (m n)) 0 = .pure 0 := by
    rw [bernoulliBits, bernoulliBit, coin_zero]
    exact Law.pi_pure _
  have rare : (2 : ℝ) ^ n / 2 ^ m n < 1 / n ^ c := by
    rw [div_lt_one (by positivity)] at small
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_lt_mul_of_pos_left small (by positivity)).trans_le
      ((pow_add ..).ge.trans (pow_le_pow_right₀ one_le_two (by omega)))
  have uniform := tuples.ex_le_const fun G => pr_in_range (incidence G)
  replace fails := (le_abs_self _).trans fails
  rw [plantedLocal_noisyXor, bernoulli_half, noiseless] at fails
  simp [Law.pr_pure, Law.ex_prod] at fails
  simp only [Law.pr_eq] at uniform
  rw [one_div] at rare
  linarith

/-- **Outputs that ignore the key are hidden.** So the theorems need predicates that are not constant, and rates away
from 1/2. -/
theorem outputsHidden_of_constant (p : ℝ) : OutputsHidden (k := k) (fun _ _ => bernoulliBit p) p distinct m c T :=
  fun D _ => .of_forall fun u => by
    have same : (plantedLocal (hypergraph distinct (2 ^ u) (m (2 ^ u)) k) fun _ => bernoulliBit p).map Prod.fst =
        (hypergraph distinct (2 ^ u) (m (2 ^ u)) k).prod (bernoulliBits _ p) := by
      simp [plantedLocal, Law.prod, bernoulliBits]
    simp only [same, advantage, sub_self, abs_zero, sub_nonneg]
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (mod_cast Nat.one_le_two_pow))

/-- **So is their key.** -/
theorem keyHidden_of_constant (ν : Law F2) : KeyHidden (k := k) (fun _ _ => ν) distinct m 1 T := fun A _ => by
  filter_upwards [eventually_ge_atTop 1] with u large
  have two : 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos large
  generalize hypergraph distinct (2 ^ u) (m (2 ^ u)) k = tuples
  generalize 2 ^ u = n at two tuples ⊢
  have guess (x' : Str n) : ((unif (Str n)).pr fun x => SameKey (k := k) (fun _ => ν) x' x) ≤ 1 - 1 / n ^ 1 := by
    have each (y : Str n) : (unif (Str n)).pr (· = y) ≤ 1 / 4 := (pr_unif_eq y).trans_le <|
      one_div_le_one_div_of_le four_pos (by simpa using (mod_cast Nat.pow_le_pow_right two_pos two : (4 : ℝ) ≤ 2 ^ n))
    have half : (1 / n ^ 1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by simpa using mod_cast two)
    have := (unif (Str n)).pr_le_add (E := fun x => SameKey (k := k) (fun _ => ν) x' x) (F := (· = x'))
      (G := (· = x' - 1)) fun x => Or.imp Eq.symm fun h => eq_sub_of_add_eq h.2.symm
    linarith [each x', each (x' - 1)]
  simp only [plantedLocal, Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun G => ?_
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun y => ?_)
  exact (Law.ex_comm ..).trans_le (Law.ex_le_const _ guess)

end NoAdvice.Paper
