import SparseSearchToDecision.Background.Reductions
import SparseSearchToDecision.Lpn.RunningTime
import SparseSearchToDecision.QuantitativeStatements

/-!
# The reduction for sparse LPN (Section 6)

The algorithm is `Lpn.solver`, in `Lpn/Algorithm`. It works for three reasons.

* Some component of the predictor can be measured on short lists, and its sign depends on a few bits of the key. This
  gives a test that reacts to a single bit (`exists_sensitive_test`, Lemma 6.2).
* With a little advice, such a test reads all bits of the key from the same lists (`IsSensitive.exists_advice`).
* Trying every value of the advice costs time but no samples, and further samples select the key among the candidates
  (`le_pr_selectFrom`, from Lemma 6.3).
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

namespace Lpn
variable {n m k b L M m' : ℕ} [NeZero n] {model : Positions} {η : ℝ} {D : Samples n m k → Law F2}

/-- **Step 1: recovering the key with advice.** For every key, some value of the advice makes it the candidate. -/
theorem exists_good_advice (h : Hypotheses model η b L D) (two : 2 ≤ n)
    (enough : 2 ^ 29 * k ^ 2 * (b * L ^ 3 * m) * Nat.log 2 n ≤ M) (x : Str n) : ∃ advice : Advice n m k L,
    (((model.sample (noisyXor η) x).iid (Fin M)).bind (candidate b L D advice)).pr (· ≠ x) ≤ 1 / n := by
  obtain ⟨j, a, S, z, small, sensitive⟩ := exists_sensitive_test h
  obtain ⟨u, ξ, known, reads⟩ := sensitive.exists_advice (by positivity) (M / (m * listLength b L)) x
  obtain ⟨written, rfl, agrees⟩ := Table.exists_agree z small (a, 0)
  rw [← test_congr agrees, ← iid_map_batches, Law.map_bind] at reads
  exact ⟨(j, a, written, u, ξ, known), reads.trans (reading_error_le two h.k_pos h.m_pos h.b_pos h.L_pos enough)⟩

/-- **Step 2: removing the advice.** The list of all candidates contains the key, and the key is selected from it. -/
theorem solver_succeeds (h : Hypotheses model η b L D) (two : 2 ≤ n) (m_le : m ≤ n ^ k)
    (to_read : 2 ^ 29 * k ^ 2 * (b * L ^ 3 * m) * Nat.log 2 n ≤ m' / 2)
    (to_select : (8 * (20 * k + 4 + 1) : ℕ) * (L * n / (1 - 2 * η) ^ 2) * Nat.log 2 n ≤ (m' / 2 : ℕ)) (x : Str n) :
    1 - 2 / (n : ℝ) ≤ ((withKey (model.hypergraph n m' k) (noisyXor η) x).bind (solver b L D)).pr (IsKey k x) := by
  obtain ⟨good, reads⟩ := exists_good_advice h two to_read x
  let half := (model.sample (noisyXor η : Predicate k) x).iid (Fin (m' / 2))
  let candidates (Z : Fin (m' / 2) → Sample n k) := Law.pi fun advice => candidate b L D advice Z
  have listed : 1 - 1 / (n : ℝ) ≤ (half.bind candidates).pr fun list => ∃ advice, list advice = x :=
    calc _ ≤ (half.bind (candidate b L D good)).pr (· = x) := sub_le_comm.1 ((Law.pr_not _ _).symm.trans_le reads)
      _ = (half.bind candidates).pr fun list => list good = x :=
          half.ex_congr fun Z => (Law.pr_pi_apply (fun advice => candidate b L D advice Z) good (· = x)).symm
      _ ≤ _ := Law.pr_mono _ fun list is_key => ⟨good, is_key⟩
  have selected := selection_error_le two h.L_pos h.η_lt (card_advice_le two m_le h.L_pos) to_select
  calc 1 - 2 / (n : ℝ) = 1 - 1 / n - 1 / n := by ring
    _ ≤ _ := sub_le_sub listed selected
    _ ≤ _ := le_pr_selectFrom model h.k_pos h.large h.η_nonneg h.η_lt (Nat.mul_div_le m' 2) candidates x

end Lpn

/-- **Theorem 6.1.** -/
theorem lpn_reduction : LpnReduction := by
  intro k three
  obtain ⟨C, rare, large, for_reading, for_selecting⟩ :=
    ((eventually_closedBound_le k k (ε := 1 / 64) (by norm_num)).and <| (eventually_ge_atTop (4 * k ^ 2)).and <|
      (eventually_gt_atTop (2 * (2 ^ 29 * k ^ 2))).and (eventually_gt_atTop (2 * (8 * (20 * k + 4 + 1))))).exists
  have C_pos : 0 < C := Nat.zero_lt_of_lt for_selecting
  obtain ⟨R, fast, is_solver⟩ := Lpn.exists_oracleSolver k
  refine ⟨C, R, fast, fun model n m b L m' _ η D x inRange nonneg lt_half distinguishes enough => ?_⟩
  have h : Lpn.Hypotheses model η b L D :=
    ⟨by omega, inRange.m_pos, two_pos.trans_le inRange.two_le_b, inRange.L_pos, large.trans inRange.large,
      rare n m b L inRange, nonneg, lt_half, distinguishes⟩
  obtain ⟨to_read, to_select⟩ := Lpn.le_half (X := b * L ^ 3 * m) (Y := L * n / (1 - 2 * η) ^ 2) (m' := m')
    inRange.two_le (Nat.mul_pos (Nat.mul_pos h.b_pos (Nat.pow_pos h.L_pos)) h.m_pos) (by positivity) for_reading
    for_selecting (by push_cast; exact enough)
  rw [is_solver ⟨n, m, b, L, m'⟩ (inRange.mono C_pos) D]
  exact Lpn.solver_succeeds h inRange.two_le (inRange.m_le C_pos) to_read to_select x

/-! ## The solver for an efficient distinguisher -/

/-- In unary, the parameters have a length polynomial in `m' n ^ L`. -/
private theorem codeLength_parameters_le {k n m b L m' : ℕ} (inRange : InRange 1 k n m b L) (pos : 0 < m') :
    codeLength (⟨n, m, b, L, m'⟩ : Parameters) + n ^ L + 1 ≤ (m' * n ^ L) ^ (k + 20) := by
  have length : codeLength (⟨n, m, b, L, m'⟩ : Parameters) = 2 * (n + m + b + L + m') + 9 := by
    rw [codeLength_eq]
    change (enc n).size + ((enc m).size + ((enc b).size + ((enc L).size + (enc m').size + 1) + 1) + 1) + 1 = _
    simp only [size_enc_nat]
    ring
  have power_le : n ^ L ≤ m' * n ^ L := Nat.le_mul_of_pos_left _ pos
  have m'_le : m' ≤ m' * n ^ L := Nat.le_mul_of_pos_right _ (Nat.pow_pos (two_pos.trans_le inRange.two_le))
  generalize m' * n ^ L = T at *
  have n_le : n ≤ T := (Nat.le_self_pow inRange.L_pos.ne' n).trans power_le
  have two : 2 ≤ T := inRange.two_le.trans n_le
  have b_le : b ≤ T := inRange.b_le.trans n_le
  have L_le : L ≤ T := (le_pow_self inRange.two_le L).trans power_le
  have m_le : m ≤ T ^ k := (inRange.m_le one_pos).trans (Nat.pow_le_pow_left n_le k)
  rw [length]
  pow_bound

/-- With a circuit as its oracle, the reduction is a circuit. -/
theorem exists_solver_circuit {k : ℕ} (three : 3 ≤ k) : ∃ C : ℕ,
    ∀ (model : Positions) (n m b L m' s : ℕ) [NeZero n] (η : ℝ) (D : Samples n m k → F2),
      InRange C k n m b L → 0 ≤ η → η < 1 / 2 → HasCirc D s →
      m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤
        labelAdvantage (model.hypergraph n m k) (noisyXor η) (rejectCovers k L (deterministic D)) →
      C * (b * L ^ 3 * m + L * n / (1 - 2 * η) ^ 2) * Nat.log 2 n ≤ m' →
      ∃ solver : Samples n m' k → Str n, HasCirc solver ((s + 1) * (m' * n ^ L) ^ C) ∧
        1 - 2 / (n : ℝ) ≤ recoveryProb (model.hypergraph n m' k) η (deterministic solver) := by
  obtain ⟨C, R, fast, succeeds⟩ := lpn_reduction k three
  have given : PTime (paddedBy fun p : Parameters => p.n ^ p.L) fun p => p := .paddedBy_self
  obtain ⟨c, circuits⟩ := fast.randomCirc (by polytime) (by polytime) (by polytime)
  refine ⟨C + 1 + (k + 20) * c, fun model n m b L m' s _ η D inRange nonneg lt_half small distinguishes enough => ?_⟩
  have m'_pos : 0 < m' := by
    obtain ⟨-, m_pos, L_pos, two_le_b, -, -⟩ := id inRange
    have log_pos := Nat.log_pos one_lt_two inRange.two_le
    exact Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) enough)
  obtain ⟨solver, circuit, as_good⟩ := (circuits ⟨n, m, b, L, m'⟩ s D small).exists_circuit
    (plantedLocal (model.hypergraph n m' k) (noisyXor η)) Prod.fst fun ω => IsKey k ω.2
  refine ⟨solver, circuit.mono (Nat.mul_le_mul_left _ ?_), ?_⟩
  · calc _ ≤ ((m' * n ^ L) ^ (k + 20)) ^ c :=
          Nat.pow_le_pow_left (codeLength_parameters_le (inRange.mono (by omega)) m'_pos) c
      _ ≤ _ := (pow_mul _ _ _).symm.trans_le
          (Nat.pow_le_pow_right (Nat.mul_pos m'_pos (Nat.pow_pos (NeZero.pos n))) (Nat.le_add_left _ _))
  · calc _ ≤ recoveryProb (model.hypergraph n m' k) η ((R ⟨n, m, b, L, m'⟩).run (deterministic D)) :=
          Lpn.le_recoveryProb fun x => succeeds model n m b L m' η _ x (inRange.mono (by omega)) nonneg lt_half
            distinguishes (le_trans (by gcongr; omega) enough)
      _ ≤ _ := as_good

/-- If `L` is constant and the oracle runs in probabilistic polynomial time, then so does the reduction. -/
theorem exists_solver_ppt {k : ℕ} (three : 3 ≤ k) : ∃ C : ℕ,
    ∀ (m b m' : ℕ → ℕ) (L : ℕ) (D : ∀ n, Samples n (m n) k → Law F2), PolyTime m → PolyTime b → PPT D →
      ∃ solver : ∀ n, Samples n (m' n) k → Law (Str n), PPT solver ∧
        ∀ (model : Positions) (n : ℕ) [NeZero n] (η : ℝ), InRange C k n (m n) (b n) L → 0 ≤ η → η < 1 / 2 →
          m n * (b n : ℝ) ^ (-(L : ℝ) / 2) ≤
            labelAdvantage (model.hypergraph n (m n) k) (noisyXor η) (rejectCovers k L (D n)) →
          C * (b n * L ^ 3 * m n + L * n / (1 - 2 * η) ^ 2) * Nat.log 2 n ≤ m' n →
          1 - 2 / (n : ℝ) ≤ recoveryProb (model.hypergraph n (m' n) k) η (solver n) := by
  obtain ⟨C, R, fast, succeeds⟩ := lpn_reduction k three
  refine ⟨C, fun m b m' L D hm hb oracle => ⟨fun n => (R ⟨n, m n, b n, L, m' n⟩).run (D n), ?_, ?_⟩⟩
  · -- The solver counts its own samples, so `m'` need not be computable.
    have counted : PTime (ext enc fun n => Samples n (m' n) k) fun q => m' q.1 :=
      .of_listed_fin (PTime.var (ι := fun n => Samples n (m' n) k)).snd.listed
    have length : PTime (ext enc fun n => Samples n (m' n) k) fun q => q.1 := PTime.self.weaken
    have told := length.pair (hm.ptime.weaken.pair (hb.ptime.weaken.pair ((PTime.const L).pair counted)))
    exact ppt_iff.2 (fast.psample (a := fun q : Σ n, Samples n (m' n) k => ⟨q.1, m q.1, b q.1, L, m' q.1⟩)
      (D := fun q => D q.1) told (length.powConst L).pbound (oracle.call length.weaken .var) .var)
  · intro model n _ η inRange nonneg lt_half distinguishes enough
    exact Lpn.le_recoveryProb fun x => succeeds model n _ _ L _ η (D n) x inRange nonneg lt_half distinguishes enough

end SparseSearchToDecision
