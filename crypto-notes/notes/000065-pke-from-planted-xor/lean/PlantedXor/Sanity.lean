import PlantedXor.Attackers.Tables
import PlantedXor.Hybrids.Reduction
import PlantedXor.Scheme.Correctness
import PlantedXor.Statements
import PlantedXor.Variants.TableSize
import Shared.Algebra.Counting.RandomMatrix
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Efficient
import Shared.Cryptography.Noise.FixedWeight
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Rank
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# Tests of the definitions

Nobody knows how to prove the assumption. But the definitions of hardness hold where they should, for instance with so many
summands that their XOR is nearly uniform, and fail where they should, with too few summands. At the sizes that matter, the
conclusions could not hold for statistical reasons. And an attacker in our form of the chosen-ciphertext game can make use
of its oracle.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset Matrix

theorem planted_close {L M t : ℕ} (le : t ≤ M) : Close (√(2 ^ L / M.choose t) / 2) (planted L M t) (unif _) := by
  have close := leftover_hash (κ := unif (Matrix (Fin L) (Fin M) F2)) (h := fun H z => H *ᵥ z) isUniversalHash_mulVec
    ((fixedWeight M t).collision_le (p := 1 / M.choose t) fun z => by
      rw [mass_fixedWeight le]
      split_ifs
      exacts [le_rfl, by positivity])
  rw [unif_prod_unif, mul_one_div, show (Fintype.card (Fin L → F2) : ℝ) = 2 ^ L by simp] at close
  exact close

/-- With many more sets of summands than strings of `L` bits, the problem is hard for circuits of any size. -/
theorem many_summands_are_hard {L M t : ℕ} (le : t ≤ M) (S : ℕ) : DecisionHard L M t S (√(2 ^ L / M.choose t) / 2) :=
  (planted_close le).indist

/-- So is the search problem, because `y` does not determine the summands. -/
theorem many_summands_are_hidden {L M t : ℕ} (le : t ≤ M) (S : ℕ) : SearchHard L M t S (2 ^ L / M.choose t) := by
  intro A _
  change ((unif (Matrix (Fin L) (Fin M) F2)).ex fun H => (fixedWeight M t).pr fun z => A (H, H *ᵥ z) = z) ≤ _
  refine Law.ex_le_const _ fun H => le_trans
    (Law.pr_mono (E' := fun z => ∃ y : Str L, z = A (H, y)) (fixedWeight M t) fun z found => ⟨H *ᵥ z, Eq.symm found⟩)
    ((Law.pr_exists_le_card_mul_const _ (E := fun (y : Str L) z => z = A (H, y)) (p := 1 / M.choose t) fun y => ?_).trans_eq
      (by simp [div_eq_mul_inv]))
  refine (mass_fixedWeight le _).trans_le ?_
  split_ifs
  exacts [le_rfl, by positivity]

/-- A circuit without gates guesses the summands. -/
theorem le_of_searchHard {L M t S : ℕ} {ε : ℝ} (le : t ≤ M) (hard : SearchHard L M t S ε) : 1 / M.choose t ≤ ε := by
  obtain ⟨z, hz⟩ := card_pos.1 (Noise.card_weight M t ▸ Nat.choose_pos le)
  have guess : ((unif (Matrix (Fin L) (Fin M) F2)).ex fun _ => (fixedWeight M t).pr fun e => z = e) ≤ ε :=
    hard (fun _ => z) (IsProj.const z).hasCirc
  rw [Law.ex_const] at guess
  exact (((mass_fixedWeight le z).trans (ite_eq_left (mem_filter.1 hz).2)).ge.trans
    (Law.pr_mono _ fun _ eq => Eq.symm eq)).trans guess

/-- So the hypothesis of Theorem 1.1 fails for a constant number of summands. -/
theorem not_searchHard_const (L : ℕ → ℕ) (k : ℕ) : ¬Polynomially fun M => SearchHard (L M) M k := fun hard => by
  obtain ⟨M, hard, le, two⟩ := ((hard (k + 1)).and ((eventually_ge_atTop k).and (eventually_ge_atTop 2))).exists
  have few : M.choose k < M ^ (k + 1) := (Nat.choose_le_pow M k).trans_lt (Nat.pow_lt_pow_right two k.lt_succ_self)
  exact absurd (le_of_searchHard le hard) (not_le.2 (one_div_lt_one_div_of_lt (mod_cast Nat.choose_pos le) (mod_cast few)))

theorem two_pow_div_choose_le {L M : ℕ} (four : 4 ≤ L) (le : 2 * L ≤ M) : (2 : ℝ) ^ L / M.choose L ≤ L / 2 ^ L := by
  have many : 4 ^ L ≤ L * M.choose L :=
    (Nat.four_pow_lt_mul_centralBinom L four).le.trans (Nat.mul_le_mul_left L (Nat.choose_le_choose L le))
  rw [div_le_div_iff₀ (mod_cast Nat.choose_pos (by omega)) (by positivity), ← mul_pow]
  norm_num
  exact_mod_cast many

/-- It holds with as many summands as the strings have bits. -/
theorem searchHard_of_length {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) :
    Polynomially fun M => SearchHard ⌊(M : ℝ) ^ δ⌋₊ M ⌊(M : ℝ) ^ δ⌋₊ := fun c => by
  have sizes : ∀ᶠ M : ℕ in atTop, 4 ≤ ⌊(M : ℝ) ^ δ⌋₊ ∧ 2 * ⌊(M : ℝ) ^ δ⌋₊ ≤ M ∧
    (⌊(M : ℝ) ^ δ⌋₊ : ℝ) / 2 ^ ⌊(M : ℝ) ^ δ⌋₊ ≤ 1 / (M ^ c : ℕ) := by growth
  filter_upwards [sizes] with M ⟨four, le, small⟩
  exact Unpredictable.mono (many_summands_are_hidden (by omega) _) le_rfl ((two_pow_div_choose_le four le).trans small)

theorem eventually_planted_close {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) (j : ℕ) :
    ∀ᶠ w in atTop, Close (1 / (tableSize δ w : ℝ) ^ j) (planted (2 ^ w) (tableSize δ w) (2 ^ w)) (unif _) := by
  have small : ∀ᶠ L : ℕ in atTop, 4 ≤ L ∧ (L : ℝ) / 2 ^ L ≤ (1 / ((L : ℝ) ^ ratio δ) ^ j) ^ 2 := by growth
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually small, eventually_gt_atTop 0]
    with w ⟨four, small⟩ long
  have strings : (tableSize δ w : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ ratio δ := by
    exact_mod_cast (by simpa using tableSize_le_pow_ratio δ w 1 : tableSize δ w ≤ (2 ^ w) ^ ratio δ)
  have hM : (0 : ℝ) < tableSize δ w := mod_cast Nat.two_pow_pos _
  refine (planted_close (length_le_tableSize pos lt w)).mono ((half_le_self (Real.sqrt_nonneg _)).trans ?_)
  refine (Real.sqrt_le_iff.2 ⟨by positivity,
    (two_pow_div_choose_le four (Variants.two_mul_le_tableSize pos lt long)).trans small⟩).trans ?_
  gcongr

/-- Both forms of the assumption hold for `α = δ`, which lies above the range of the theorems. -/
theorem assumptions_hold {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) : Assumption δ δ ∧ UniformAssumption δ δ :=
  ⟨fun j => (eventually_planted_close pos lt j).mono fun w close => ⟨2 ^ w, Variants.two_pow_le_rpow pos w, close.indist⟩,
    (2 ^ ·), (polyTimeIn_pow_iff (.const 2) PTime.self).2 (PTime.paddedBy_bound _),
    .of_forall (Variants.two_pow_le_rpow pos),
    fun A _ j => (eventually_planted_close pos lt j).mono fun w close => close.bind_left (A w) (· = 1)⟩

/-- With one summand, a circuit of polynomial size looks for `y` in the table. -/
theorem one_summand_is_easy :
    ∃ C, ∀ L M ε, 0 < M → DecisionHard L M 1 ((2 * (L + M) + 4) ^ C) ε → 1 - M / 2 ^ L ≤ ε := by
  obtain ⟨s, ⟨C, small⟩, circuit⟩ := PTime.hasCirc (e := enc) (X := fun p : ℕ × ℕ => Instance p.1 p.2) (Y := fun _ => F2)
    (f := fun _ x => if ∃ j, ∀ i, x.2 i = x.1 i j then 1 else 0) (by polytime) (by ptime [PSpace.matrix]) (.const F2)
  refine ⟨C, fun L M ε pos hard => ?_⟩
  have size : (enc (L, M)).size + 1 = 2 * (L + M) + 4 := by
    show (enc L).size + (enc M).size + 1 + 1 = _
    rw [size_enc_nat, size_enc_nat]
    omega
  have gap := (le_abs_self _).trans (hard _ ((circuit (L, M)).mono (size ▸ small (L, M))))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at gap
  refine le_trans (sub_le_sub ?_ ?_) gap
  · refine (Law.pr_eq_one_iff.2 fun x mem => ?_).ge
    simp only [planted, withSolution, syndromeDecoding, Law.mem_support_map, Law.mem_support_bind] at mem
    obtain ⟨_, ⟨H, -, z, hz, rfl⟩, rfl⟩ := mem
    obtain ⟨j, only⟩ := card_eq_one.1 ((mem_support_fixedWeight pos).1 hz)
    have unit (k) : z k = if k = j then 1 else 0 := by
      have mem : z k ≠ 0 ↔ k = j := by simpa using Finset.ext_iff.1 only k
      grind [F2.eq_zero_or_one (z k)]
    exact ⟨j, fun i => by simp [mulVec, dotProduct, unit]⟩
  · rw [pr_unif_prod]
    refine Law.ex_le_const _ fun H => (Law.pr_exists_le_card_mul_const (p := 1 / 2 ^ L) _ fun j => ?_).trans_eq
      (by rw [Fintype.card_fin, mul_one_div])
    exact (Law.pr_mono _ fun _ eq => funext eq).trans ((pr_unif_eq fun i => H i j).trans_le (by simp))

/-- A solution can be checked. So the search problem is at least as hard as the decision problem, as long as few strings
are sums of `t` others. This is the converse of `SearchToDecision`. -/
theorem searchHard_of_decisionHard : ∃ C, ∀ L M t S ε, t ≤ M →
    DecisionHard L M t (S + (2 * (L + M + t) + 6) ^ C) ε → SearchHard L M t S (ε + M.choose t / 2 ^ L) := by
  obtain ⟨s, ⟨C, small⟩, circuit⟩ := PTime.hasCirc (e := enc) (X := fun p : ℕ × ℕ × ℕ => Instance p.1 p.2.1 × Str p.2.1)
    (Y := fun _ => F2) (f := fun p x => if hammingNorm x.2 = p.2.2 ∧ x.1.2 = x.1.1 *ᵥ x.2 then 1 else 0) (by polytime)
    (by ptime [PSpace.matrix]) (.const F2)
  refine ⟨C, fun L M t S ε le hard A hA => ?_⟩
  have size : (enc (L, M, t)).size + 1 = 2 * (L + M + t) + 6 := by
    show (enc L).size + ((enc M).size + (enc t).size + 1) + 1 + 1 = _
    rw [size_enc_nat, size_enc_nat, size_enc_nat]
    omega
  have gap := (le_abs_self _).trans (hard _ (hA.share ((circuit (L, M, t)).mono (size ▸ small (L, M, t)))))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at gap
  refine le_trans ?_ ((sub_le_iff_le_add.1 gap).trans (add_le_add le_rfl ?_))
  · refine (withSolution L M t).pr_mono_support fun x mem found => ?_
    simp only [withSolution, syndromeDecoding, Law.mem_support_map, Law.mem_support_bind] at mem
    obtain ⟨H, -, z, hz, rfl⟩ := mem
    simpa only [found, and_true] using (mem_support_fixedWeight le).1 hz
  · rw [pr_unif_prod, ← Noise.card_weight M t, ← Fintype.card_subtype, ← mul_one_div]
    refine Law.ex_le_const _ fun H => le_trans (Law.pr_mono _ fun y solved => ⟨⟨_, solved.1⟩, solved.2⟩)
      (Law.pr_exists_le_card_mul_const _ (E := fun (z : {z : Str M // hammingNorm z = t}) y => y = H *ᵥ z.1) fun z => ?_)
    exact (pr_unif_eq (H *ᵥ z.1)).trans_le (by simp)

theorem eventually_few_strings {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ w in atTop, 6 ≤ tableSize δ w ∧ 4 * (tableSize δ w : ℝ) ^ 2 ≤ 2 ^ 2 ^ w := by
  have small : ∀ᶠ L : ℕ in atTop, 4 * ((L : ℝ) ^ ratio δ) ^ 2 ≤ 2 ^ L := by growth
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually small,
    (Variants.tendsto_tableSize pos).eventually_ge_atTop 6] with w small six
  have strings : (tableSize δ w : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ ratio δ := by
    exact_mod_cast (by simpa using tableSize_le_pow_ratio δ w 1 : tableSize δ w ≤ (2 ^ w) ^ ratio δ)
  exact ⟨six, le_trans (by gcongr) small⟩

/-- The assumption about circuits fails for `α = 0`, which allows at most one summand. -/
theorem not_assumption_zero {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) : ¬Assumption δ 0 := fun hard => by
  obtain ⟨C, search⟩ := searchHard_of_decisionHard
  obtain ⟨w, ⟨t, few, hard⟩, six, small⟩ := ((hard (2 * C + 2)).and (eventually_few_strings pos)).exists
  have short := length_le_tableSize pos lt w
  generalize tableSize δ w = M at *
  generalize 2 ^ w = L at *
  have one : t ≤ 1 := by simpa using few
  have size : 0 + (2 * (L + M + t) + 6) ^ C ≤ M ^ (2 * C + 2) := by
    rw [zero_add]
    refine (Nat.pow_le_pow_left (by nlinarith : _ ≤ M ^ 2) C).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have guess := le_of_searchHard (by omega) (search L M t 0 _ (by omega) (Indist.mono hard size le_rfl))
  have sets : (M.choose t : ℝ) ≤ M := by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    all_goals simp
    omega
  have six : (6 : ℝ) ≤ M := mod_cast six
  have some : (0 : ℝ) < M.choose t := mod_cast Nat.choose_pos (by omega)
  have first : 1 / (M : ℝ) ≤ 1 / M.choose t := by gcongr
  have second : 1 / (M : ℝ) ^ (2 * C + 2) ≤ 1 / (4 * M) :=
    one_div_le_one_div_of_le (by positivity) (le_trans (by nlinarith : _ ≤ (M : ℝ) ^ 2)
      (pow_le_pow_right₀ (by linarith) (by omega)))
  have third : (M.choose t : ℝ) / 2 ^ L ≤ 1 / (4 * M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have whole : 1 / (M : ℝ) = 4 * (1 / (4 * M)) := by field_simp
  have : 0 < 1 / (4 * (M : ℝ)) := by positivity
  linarith

/-- The test that looks for `y` among the strings and zero. -/
def isListed {L M : ℕ} (x : Instance L M) : F2 := if (∀ i, x.2 i = 0) ∨ ∃ j, ∀ i, x.2 i = x.1 i j then 1 else 0

theorem ptime_isListed {β : Type} {e : β → Tree} {L M : β → ℕ} {x : ∀ b, Instance (L b) (M b)} (hL : PTime e L)
    (hM : PTime e M) (hx : PTime e x) : PTime e fun b => isListed (x b) := by
  unfold isListed
  polytime

theorem le_advantage_isListed {L M t : ℕ} (one : t ≤ 1) (pos : 0 < M) :
    1 - (1 + M) / 2 ^ L ≤ advantage (fun x => .pure (isListed x)) (planted L M t) (unif _) := by
  refine le_trans (sub_le_sub ?_ ?_) (le_abs_self _)
  all_goals
    change _ ≤ _
    simp only [← Law.map.eq_1, Law.pr_map, isListed, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  · refine (Law.pr_eq_one_iff.2 fun x mem => ?_).ge
    simp only [planted, withSolution, syndromeDecoding, Law.mem_support_map, Law.mem_support_bind] at mem
    obtain ⟨_, ⟨H, -, z, hz, rfl⟩, rfl⟩ := mem
    have weight := (mem_support_fixedWeight (by omega)).1 hz
    obtain zero | unit : t = 0 ∨ t = 1 := by omega
    · exact .inl fun i => by simp [hammingNorm_eq_zero.1 (weight.trans zero)]
    · obtain ⟨j, only⟩ := card_eq_one.1 (weight.trans unit)
      have unit (k) : z k = if k = j then 1 else 0 := by
        have mem : z k ≠ 0 ↔ k = j := by simpa using Finset.ext_iff.1 only k
        grind [F2.eq_zero_or_one (z k)]
      exact .inr ⟨j, fun i => by simp [mulVec, dotProduct, unit]⟩
  · have point (v : Str L) : ((unif (Str L)).pr fun y => ∀ i, y i = v i) ≤ 1 / 2 ^ L :=
      (Law.pr_mono _ fun _ eq => funext eq).trans ((pr_unif_eq v).trans_le (by simp))
    rw [pr_unif_prod, add_div, ← mul_one_div (M : ℝ)]
    exact Law.ex_le_const _ fun H => (Law.pr_or_le _ _ _).trans (add_le_add (point 0)
      ((Law.pr_exists_le_card_mul_const _ fun j => point fun i => H i j).trans_eq (by rw [Fintype.card_fin])))

/-- So does the assumption about algorithms. -/
theorem not_uniformAssumption_zero {δ : ℝ} (pos : 0 < δ) : ¬UniformAssumption δ 0 := by
  rintro ⟨t, -, few, hard⟩
  have hL : PTime (ext enc fun w => Instance (2 ^ w) (tableSize δ w)) fun p => 2 ^ p.1 := .of_listed_fin PTime.var.snd.listed
  have hM : PTime (ext enc fun w => Instance (2 ^ w) (tableSize δ w)) fun p => tableSize δ p.1 :=
    .of_listed_fin (PTime.app _ (fun p => ⟨0, Nat.two_pow_pos _⟩) PTime.var.fst.rows (PTime.finMk (.const 0))).listed
  have hard := hard (fun _ x => .pure (isListed x)) (ppt_iff.2 (.pure (ptime_isListed hL hM .var))) 1
  obtain ⟨w, few, hard, six, small⟩ := (few.and (hard.and (eventually_few_strings pos))).exists
  have gap := (le_advantage_isListed (M := tableSize δ w) (by simpa using few) (Nat.two_pow_pos _)).trans hard
  have six : (6 : ℝ) ≤ tableSize δ w := mod_cast six
  have first : 1 / (tableSize δ w : ℝ) ^ 1 ≤ 1 / 6 := by rw [pow_one]; gcongr
  have second : (1 + (tableSize δ w : ℝ)) / 2 ^ 2 ^ w ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact absurd (gap.trans first) (not_le.2 (by linarith))

/-- The simplest reduction hands the instance to the test, and fails exactly when the test does. -/
theorem exists_reduction {D w : ℕ} {α : Type} [Setting D α] (hw : Admissible α w) :
    ∃ R : Reduction fun a : α => Instance (q a ^ w) (strings w a), ∀ a φ ε, R.Fails a φ ε ↔ |gap w a φ| ≤ ε :=
  ⟨⟨w, fun _ => 1, fun _ _ H => .pure H, hw, .const 1, by fast⟩, fun _ _ _ => ⟨fun h => h ⟨0, one_pos⟩, fun h _ => h⟩⟩

theorem dec_eq_of_correct {PK SK M C : Type} {E : Encryption PK SK M C} (correct : E.Correct 0) {μ keys c}
    (hk : keys ∈ E.gen.support) (hc : c ∈ (E.enc keys.1 μ).support) : E.dec keys.2 c = some μ :=
  not_not.1 (Law.pr_eq_zero_iff.1 ((E.gen.ex_eq_zero_iff fun _ => Law.pr_nonneg _ _).1
    ((correct μ).antisymm (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)) keys hk) c hc)

/-- Keys and ciphertexts of a scheme that never errs are statistically far from uniform. So the theorems that they look
uniform do depend on the size of the attacker. -/
theorem far_from_uniform {PK SK C : Type} [Finite PK] [Nonempty PK] [Finite C] [Nonempty C] {E : Encryption PK SK F2 C}
    (correct : E.Correct 0) {ε : ℝ} (close : ∀ μ, Close ε (E.view fun _ => μ) (unif _)) : 1 / 2 ≤ ε := by
  have gap := ((close 0).trans (close 1).symm).pr_le (· ∈ (E.view fun _ => 0).support)
  rw [Law.pr_eq_one_iff.2 fun _ mem => mem, Law.pr_eq_zero_iff.2] at gap
  · linarith
  · simp only [Encryption.view, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨keys, hk, c, hc, rfl⟩ ⟨keys', -, c', hc', eq⟩
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    exact absurd ((dec_eq_of_correct correct hk hc).symm.trans (dec_eq_of_correct correct hk (same ▸ hc'))) (by decide)

/-- With secrets of weight zero the scheme is broken, since anyone can decrypt. -/
theorem no_secret_is_broken : ∃ C, ∀ n J r ε, 2 * r < n →
    (scheme n r (fixedWeight J 0)).Hides ((2 * (n + J) + 4) ^ C) ε → 1 ≤ ε := by
  obtain ⟨s, ⟨C, small⟩, circuit⟩ := PTime.hasCirc (e := enc)
    (X := fun p : ℕ × ℕ => (Fin (p.2 + 1) → Fin p.2 → Square p.1) × (Fin (p.2 + 1) → Square p.1)) (Y := fun _ => F2)
    (f := fun p x => if 2 * (x.2 0).rank < p.1 then 0 else 1) (by polytime) (by ptime [PSpace.matrix]) (.const F2)
  refine ⟨C, fun n J r ε low hides => ?_⟩
  have size : (enc (n, J)).size + 1 = 2 * (n + J) + 4 := by
    show (enc n).size + (enc J).size + 1 + 1 = _
    rw [size_enc_nat, size_enc_nat]
    omega
  have zero {z : Str J} (hz : z ∈ (fixedWeight J 0).support) : hammingNorm z = 0 :=
    (mem_support_fixedWeight J.zero_le).1 hz
  have correct : (scheme n r (fixedWeight J 0)).Correct 0 := scheme_correct (t := 0) (fun _ hz => (zero hz).le) (by omega)
  have reads (μ : F2) (x) (mem : x ∈ ((scheme n r (fixedWeight J 0)).view fun _ => μ).support) :
      (if 2 * (x.2 0).rank < n then 0 else 1) = μ := by
    simp only [Encryption.view, Law.mem_support_bind, Law.mem_support_map] at mem
    obtain ⟨keys, hk, c, hc, rfl⟩ := mem
    have decrypts := dec_eq_of_correct correct hk hc
    simp only [scheme_gen, Law.mem_support_bind, Law.mem_support_map] at hk
    obtain ⟨T, -, z, hz, row, -, rfl⟩ := hk
    simpa [scheme, hammingNorm_eq_zero.1 (zero hz)] using decrypts
  have gap := (le_abs_self _).trans (hides 1 0 _ ((circuit (n, J)).mono (size ▸ small (n, J))))
  rwa [Law.pr_eq_one_iff.2 (reads 1), Law.pr_eq_zero_iff.2 fun x mem eq => zero_ne_one ((reads 0 x mem).symm.trans eq),
    sub_zero] at gap

/-- An instance of MinRank is far from uniform too, if the coefficients and the two factors of the noise together have
fewer bits than one matrix. -/
theorem minRank_far_from_uniform {n K r : ℕ} {ε : ℝ} (close : Close ε (minRank n K r) (unif _)) :
    1 - 2 ^ (K + 2 * n * r) / 2 ^ (n * n) ≤ ε := by
  let Solves (c : Str K × Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2) (x : (Fin K → Square n) × Square n) :=
    x.2 = ∑ k, c.1 k • x.1 k + c.2.1 * c.2.2
  have solvable : ((minRank n K r).pr fun x => ∃ c, Solves c x) = 1 := Law.pr_eq_one_iff.2 fun x mem => by
    obtain ⟨T, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨s, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨AB, rfl⟩ := (mem_support_law (X := fun AB : Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2 =>
      (T, ∑ k, s k • T k + AB.1 * AB.2))).1 mem
    exact ⟨(s, AB), rfl⟩
  have size (a b : ℕ) : Fintype.card (Matrix (Fin a) (Fin b) F2) = 2 ^ (a * b) :=
    (Fintype.card_congr of.symm).trans (by simp [pow_mul'])
  have rare : ((unif _).pr fun x => ∃ c, Solves c x) ≤ 2 ^ (K + 2 * n * r) / 2 ^ (n * n) := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun T => (Law.pr_exists_le_card_mul_const _ (E := fun c A => Solves c (T, A))
      (p := 1 / Fintype.card (Square n)) fun c => (pr_unif_eq (∑ k, c.1 k • T k + c.2.1 * c.2.2)).le).trans_eq ?_
    simp only [Fintype.card_prod, size, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, Nat.cast_pow,
      Nat.cast_ofNat, mul_one_div, Nat.mul_comm r, Nat.two_mul, Nat.add_mul]
  linarith [close.pr_le fun x => ∃ c, Solves c x]

/-- Without noise, MinRank is a system of linear equations, and a circuit of polynomial size tests it by a rank. -/
theorem minRank_without_noise : ∃ C, ∀ n K ε,
    Pseudorandom (minRank n K 0) ((2 * (n + K) + 4) ^ C) ε → 1 - 2 ^ (K + 1) / 2 ^ (n * n) ≤ ε := by
  let rows {n K : ℕ} (x : (Fin K → Square n) × Square n) : Matrix (Option (Fin K)) (Fin n × Fin n) F2 :=
    of fun k ij => k.elim (x.2 ij.1 ij.2) fun k => x.1 k ij.1 ij.2
  obtain ⟨s, ⟨C, small⟩, circuit⟩ := PTime.hasCirc (e := enc)
    (X := fun p : ℕ × ℕ => (Fin p.2 → Square p.1) × Square p.1) (Y := fun _ => F2)
    (f := fun p x => if (rows x).rank ≠ p.2 + 1 then 1 else 0) (by dsimp only [rows]; polytime)
    (by ptime [PSpace.matrix]) (.const F2)
  refine ⟨C, fun n K ε hard => ?_⟩
  have size : (enc (n, K)).size + 1 = 2 * (n + K) + 4 := by
    show (enc n).size + (enc K).size + 1 + 1 = _
    rw [size_enc_nat, size_enc_nat]
    omega
  have gap := (le_abs_self _).trans (hard _ ((circuit (n, K)).mono (size ▸ small (n, K))))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at gap
  refine le_trans (sub_le_sub ?_ ?_) gap
  · refine (Law.pr_eq_one_iff.2 fun x mem => ?_).ge
    obtain ⟨T, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨s, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨AB, rfl⟩ := (mem_support_law (X := fun AB : Matrix (Fin n) (Fin 0) F2 × Matrix (Fin 0) (Fin n) F2 =>
      (T, ∑ k, s k • T k + AB.1 * AB.2))).1 mem
    have product : rows (T, ∑ k, s k • T k + AB.1 * AB.2) =
        (of fun (k : Option (Fin K)) l => k.elim (s l) fun k => if k = l then 1 else 0) *
          of fun l (ij : Fin n × Fin n) => T l ij.1 ij.2 := by
      ext k ij
      cases k <;> simp [rows, mul_apply, Matrix.sum_apply]
    rw [product]
    exact ((rank_mul_le_left _ _).trans_lt ((rank_le_card_width _).trans_lt (by simp))).ne
  · have uniform : Function.Bijective (rows (n := n) (K := K)) := Function.bijective_iff_has_inverse.2
      ⟨fun A => (fun k => of fun i j => A (some k) (i, j), of fun i j => A none (i, j)), fun _ => rfl,
        fun A => by ext k ij; cases k <;> rfl⟩
    have rare := pr_rank_ne_card_height_le (K := F2) (m := Option (Fin K)) (n := Fin n × Fin n)
    rw [← law_bijective uniform, law, Law.pr_map] at rare
    simpa using rare

/-- A product of more than `k` bits is not a polynomial of degree `k`, in any dimension and with any coefficients, unless
there is an error. So `NearlyPolynomial` does not hold for free. -/
theorem le_of_nearlyPolynomial {p k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Finset (Fin p)}
    {Φ : Finset (Fin p) → Matrix ι ι F2} {ε : ℝ} (lt : k < #S)
    (near : NearlyPolynomial (fun π => (∏ i ∈ S, π i) • 1) Φ k ε) : 1 / 2 ^ #S ≤ ε := by
  let point (T : Finset (Fin p)) : Str p := fun i => if i ∈ T then 1 else 0
  have value (I T : Finset (Fin p)) : ∏ i ∈ I, point T i = if I ⊆ T then 1 else 0 := by
    split_ifs with sub
    · exact prod_eq_one fun i mem => ite_eq_left (sub mem)
    · obtain ⟨i, mem, notMem⟩ := not_subset.1 sub
      exact prod_eq_zero mem (ite_eq_right notMem)
  have vanishes (I : Finset (Fin p)) (low : #I ≤ k) : ∑ T ∈ S.powerset, ∏ i ∈ I, point T i = 0 := by
    obtain ⟨j, mem, notMem⟩ := exists_mem_notMem_of_card_lt_card (low.trans_lt lt)
    rw [← insert_erase mem, sum_powerset_insert (notMem_erase j S)]
    simp only [value, subset_insert_iff_of_notMem notMem]
    exact CharTwo.add_self_eq_zero _
  have top : ∑ T ∈ S.powerset, ∏ i ∈ S, point T i = 1 := by
    rw [sum_eq_single_of_mem S (mem_powerset_self S) fun T mem ne =>
      (value S T).trans (ite_eq_right fun sub => ne ((mem_powerset.1 mem).antisymm sub)), value, ite_eq_left Subset.rfl]
  have total : ∑ T ∈ S.powerset, ((∏ i ∈ S, point T i) • (1 : Matrix ι ι F2) -
      ∑ I : Finset (Fin p) with #I ≤ k, (∏ i ∈ I, point T i) • Φ I) = 1 := by
    rw [sum_sub_distrib, ← sum_smul, top, one_smul, sum_comm, sum_eq_zero fun I mem => ?_, sub_zero]
    rw [← sum_smul, vanishes I (mem_filter.1 mem).2, zero_smul]
  have full := total ▸ rank_sum_le S.powerset _
  have each := sum_le_card_nsmul S.powerset _ _ fun T _ => near (point T)
  rw [rank_one, ← Nat.cast_le (α := ℝ), Nat.cast_sum] at full
  rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two] at each
  have pos : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right ((one_mul _).trans_le ((full.trans each).trans_eq (by ring))) pos

/-- A scheme whose ciphertexts do not depend on the message wins the game, so only correctness rules it out. -/
theorem uniformlyCCA_of_ignores {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n))}
    (ignores : ∀ n pk m m', (E n).enc pk m = (E n).enc pk m') : UniformlyCCA E := fun _ _ _ _ _ _ =>
  negligible_def.2 fun j => .of_forall fun n => by
    simp only [Encryption.ccaGame, ignores n _ _ 0, sub_self, abs_zero]
    positivity

/-- A correct scheme that ignores the first bit of its ciphertexts is not secure in the sense of `UniformlyCCA`. The
attacker flips that bit of the challenge and asks for the decryption. -/
theorem not_uniformlyCCA_of_malleable {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n + 1))}
    (correct : ∀ n, (E n).Correct 0) (ignores : ∀ n sk x y, Fin.tail x = Fin.tail y → (E n).dec sk x = (E n).dec sk y) :
    ¬UniformlyCCA E := fun secure => by
  let flip (l : List F2) : List F2 := (l.getD 0 0 + 1) :: l.drop 1
  obtain ⟨k, short⟩ := PTime.size (e := enc) (f := fun x : List F2 × List F2 => flip x.2) (by polytime)
  simp only [← codeLength_eq] at short
  have small := secure (fun _ => 0) ⟨fun _ => 0, fun _ _ => [], fun _ _ => (fun b => [b], [])⟩
    ⟨fun _ => 1, fun x _ => flip x.2, fun _ answers => ((answers.getD 0 none).getD []).getD 0 0⟩ (by polytime)
    ⟨by polytime, by polytime, by polytime, 0, fun _ _ lt => absurd lt (Nat.not_lt_zero _)⟩
    ⟨by polytime, by polytime, by polytime, k, fun x _ _ => short x⟩
  obtain ⟨n, small, two⟩ := ((small.abs_le_inv_pow 1).and (Filter.eventually_ge_atTop 2)).exists
  have flipped (x : Str (c n + 1)) : readStr _ (flip (List.ofFn x)) = (Fin.cons (x 0 + 1) (Fin.tail x) : Str (c n + 1)) :=
    funext (Fin.cases (by simp [readStr, flip]) fun i => by simp [readStr, flip, Fin.tail])
  have wins (b : F2) : (E n).ccaGame (fun _ _ => (fun b => readStr n [b], ([] : List F2)))
      (fun dec x => ((onLists dec (flip (List.ofFn x.2))).getD []).getD 0 0) b = .pure b := by
    refine (Law.bind_congr_support _ fun keys hk => (Law.map_congr_support _ (g := fun _ => b) fun x hx => ?_).trans
      (Law.map_const _ _)).trans (Law.bind_const _ _)
    have other : (Fin.cons (x 0 + 1) (Fin.tail x) : Str (c n + 1)) ≠ x := fun eq => by simpa using congrFun eq 0
    simp only [onLists, flipped, ite_eq_right other, ignores n keys.2 _ x (Fin.tail_cons _ _), dec_eq_of_correct (correct n) hk hx]
    simp [readStr, show 0 < n by omega]
  replace small : |((unif (Str 0)).bind fun _ => .pure 0).pr (· = (1 : F2)) -
      ((unif (Str 0)).bind fun _ => .pure 1).pr (· = (1 : F2))| ≤ 1 / (n : ℝ) ^ 1 := by
    rw [← wins 0, ← wins 1]
    exact small
  have two : (2 : ℝ) ≤ n := by exact_mod_cast two
  simp only [Law.bind_const, Law.pr_pure, zero_ne_one, ite_true, ite_false, zero_sub, abs_neg, abs_one, pow_one] at small
  linarith [(one_le_div (by linarith)).1 small]

end PlantedXor
