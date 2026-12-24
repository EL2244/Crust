import Shared.Cryptography.Basic
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic
import WorstCaseCodes.Converse.FixedError
import WorstCaseCodes.Converse.SymmetricCodes

/-!
# Tests of Assumption 1.1

None of this is used in the proofs. It answers four questions that a reader of `DecodingHard` might ask. Are there such
codes? Is it the size of the circuit that makes it fail? Is the distance needed? And does it matter which basis it is given?
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter Finset LinearCode Matrix

variable {a d₀ κ w : ℝ} {n : ℕ}

/-! ## There are such codes -/

/-- At every large even length there is a self-orthogonal code of dimension `n / 2` and distance at least `n / 10`. -/
theorem good_codes_exist :
    ∀ᶠ n in atTop, Even n → ∃ C : BinaryCode n, SelfOrthogonal C ∧ 2 * C.dim = n ∧ C.DistanceAtLeast (1 / 10 * n) := by
  filter_upwards [eventually_ge_atTop 202] with n large ⟨half, even⟩
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, n = 2 * ℓ + 2 := ⟨half - 1, by omega⟩
  obtain ⟨S, -, far⟩ := Law.exists_not_of_pr_lt_one _ ((pr_symmetricCode_near_le (ℓ := ℓ) (by omega)).trans_lt (by norm_num))
  have total := (symmetricCode S.val).dim_add_dim_dual
  rw [symmetricCode_selfDual, Fintype.card_fin] at total
  exact ⟨_, selfOrthogonal_of_selfDual (symmetricCode_selfDual S), by omega, not_not.1 far⟩

/-! ## The assumption is about computation -/

/-- Search the whole coset for a word of weight below `3w / 2`. -/
private def exhaustive (w : ℝ) : WordDecoder n := fun (G, x) =>
  Classical.epsilon fun e => x + e ∈ ofGenerator G ∧ hammingNorm e < 3 * w / 2

private theorem failureProb_exhaustive_le {C : BinaryCode n} (far : C.DistanceAtLeast (3 * w)) (pos : 0 < w) (le : w ≤ n) :
    failureProb C w (fun x => .pure (exhaustive w (echelon C, x))) ≤ 4 / w := by
  have n_pos := pos.trans_le le
  have weights := pr_bernoulli_hammingNorm (ι := Fin n) (div_pos pos n_pos).le ((div_le_one n_pos).2 le)
    fun t => w / 2 ≤ |(t : ℝ) - w|
  rw [Fintype.card_fin] at weights
  refine Law.ex_le_const _ fun c => le_trans ?_ (weights.trans_le (pr_atypical_weight_le pos le))
  refine Law.pr_mono (E := fun e => exhaustive w (echelon C, c + e) ≠ e) _ fun e => not_imp_comm.1 fun typical => ?_
  have light : hammingNorm e < 3 * w / 2 := by linarith [(abs_lt.1 (not_le.1 typical)).2]
  have coset : c + e + e ∈ C := by simp [add_assoc, LinearBits.add_self]
  have spans : ofGenerator (echelon C) = C := span_echelon C
  obtain ⟨found, light'⟩ := Classical.epsilon_spec
    (p := fun y : Str n => c + e + y ∈ ofGenerator (echelon C) ∧ hammingNorm y < 3 * w / 2) ⟨e, spans.ge coset, light⟩
  exact eq_of_light_in_coset far coset (spans.le found) ((add_lt_add light' light).trans_eq (add_halves _))

/-- With no bound on the size of the circuit, the assumption is false: one circuit decodes in all codes of that distance. -/
theorem large_circuit_decodes (pos : 0 < a) (lt : a < 1) (hd : 0 < d₀) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∃ (size : ℕ) (circuit : Matrix (Fin n) (Fin n) F2 × Str n → Law (Str n)), HasRandomCirc circuit size ∧
      ∀ C : BinaryCode n, C.DistanceAtLeast (d₀ * n) →
        failureProb C ((n : ℝ) ^ a) (fun x => circuit (echelon C, x)) ≤ κ := by
  have errors : ∀ᶠ n : ℕ in atTop, 4 / κ ≤ (n : ℝ) ^ a ∧ 3 * (n : ℝ) ^ a ≤ d₀ * n ∧ (n : ℝ) ^ a ≤ n := by growth
  filter_upwards [errors] with n ⟨many, few, le⟩
  have w_pos : 0 < (n : ℝ) ^ a := lt_of_lt_of_le (by positivity) many
  refine ⟨_, fun x => .pure (exhaustive ((n : ℝ) ^ a) x),
    ⟨0, Nat.zero_le _, fun p => exhaustive ((n : ℝ) ^ a) p.1, .table _, fun _ => (law_const _).symm⟩, fun C far => ?_⟩
  refine (failureProb_exhaustive_le (far.mono le_rfl few) w_pos le).trans ?_
  rwa [div_le_iff₀ w_pos, mul_comm, ← div_le_iff₀ hκ]

/-- With a negative exponent there is usually no error, and a circuit without gates decodes. So small circuits can refute the
assumption. -/
theorem decodingEasy_of_neg (neg : a < 0) : DecodingEasy a := by
  refine ⟨0, fun d₀ _ κ hκ => ?_⟩
  have rare : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (n : ℝ) ^ a ≤ κ ∧ (n : ℝ) ^ a ≤ n := by growth
  have even : ∃ᶠ n : ℕ in atTop, Even n := Nat.frequently_even
  refine (even.and_eventually rare).mono fun n ⟨even, pos, small, le⟩ => ⟨even, fun _ => .pure 0,
    ⟨0, Nat.zero_le _, fun _ => 0, (IsProj.const _).hasCirc, fun _ => (law_const _).symm⟩, fun C _ _ => ?_⟩
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have rate : 0 ≤ (n : ℝ) ^ a / n := by positivity
  refine Law.ex_le_const _ fun c => le_trans (Law.pr_mono (E := fun e : Str n => 0 ≠ e) (E' := fun e => ∃ i, e i ≠ 0) _
    fun e ne => Function.ne_iff.1 ne.symm) ?_
  refine (Law.pr_exists_le_card_mul_const _ fun i : Fin n =>
    ((Law.pr_pi_apply (fun _ : Fin n => bernoulliBit ((n : ℝ) ^ a / n)) i (· ≠ 0)).trans
      (pr_bernoulliBit_ne_zero rate ((div_le_one n_pos).2 le))).le).trans ?_
  rwa [Fintype.card_fin, mul_div_cancel₀ _ n_pos.ne']

/-! ## The distance is needed -/

/-- In the code `{00, 11}ᵐ`, an error and its mirror image are equally likely and lie in the same coset. So every decoder
fails on one of them, unless they are equal. -/
private theorem exists_ambiguous_code (m : ℕ) (many : 4 ≤ w) (few : 2 * w ≤ (m + m : ℕ)) :
    ∃ C : BinaryCode (m + m), SelfOrthogonal C ∧ ∀ decoder, 1 / 3 ≤ failureProb C w decoder := by
  let σ : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  let join (x y : Str m) : Str (m + m) := Sum.elim x y ∘ σ
  let C : BinaryCode (m + m) := restrict (⊤ : BinaryCode m) (Sum.elim id id ∘ σ)
  have mem {c} : c ∈ C ↔ ∃ x, join x x = c := mem_restrict.trans <| exists_congr fun x => by
    rw [← Function.comp_assoc, Sum.comp_elim]
    exact and_iff_right trivial
  refine ⟨C, fun c hc c' hc' => ?_, fun decoder => ?_⟩
  · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (mem.1 hc) (mem.1 hc')
    rw [comp_equiv_dotProduct_comp_equiv, sumElim_dotProduct_sumElim, CharTwo.add_self_eq_zero]
  have n_pos : (0 : ℝ) < (m + m : ℕ) := by linarith
  set η := w / (m + m : ℕ) with hη
  have nonneg : 0 ≤ η := div_nonneg (by linarith) n_pos.le
  have half : η ≤ 1 / 2 := (div_le_iff₀ n_pos).2 (by linarith)
  let μ := bernoulliBits (Fin m) η
  let fails (x y : Str m) : ℝ := (unif C).ex fun c => (decoder (c + join x y)).pr (· ≠ join x y)
  have halves : failureProb C w decoder = μ.ex fun x => μ.ex (fails x) := by
    rw [failureProb, Law.ex_comm, bernoulliBits, Law.iid,
      ← Law.pi_map_comp (fun _ : Fin m ⊕ Fin m => bernoulliBit η) σ.injective, Law.pi_sumElim]
    rfl
  have mirror (x y : Str m) : (if y ≠ x then 1 else 0) ≤ fails x y + fails y x := by
    have moves : join (x + y) (x + y) + join y x = join x y := funext fun i => by
      simp only [join, Pi.add_apply, Function.comp]
      cases σ i <;> simp [add_comm, add_left_comm, CharTwo.add_self_eq_zero, CharTwo.add_cancel_left]
    have shifted : fails y x = (unif C).ex fun c => (decoder (c + join x y)).pr (· ≠ join y x) := by
      refine (ex_unif_comp (law_add_right (⟨_, mem.2 ⟨x + y, rfl⟩⟩ : C)) _).symm.trans ?_
      simp only [Submodule.coe_add, add_assoc, moves]
    rw [shifted, ← Law.ex_add]
    refine Law.const_le_ex _ fun c => le_trans ?_ (Law.pr_or_le _ _ _)
    split_ifs with ne
    · have distinct : join x y ≠ join y x := fun eq =>
        ne (funext fun i => by simpa [join] using congrFun eq (σ.symm (.inr i)))
      exact (Law.pr_eq_one _ fun z => not_and_or.1 fun both => distinct (both.1.symm.trans both.2)).ge
    · exact Law.pr_nonneg _ _
  have unlikely (x : Str m) : μ.mass x ≤ 1 / 3 :=
    calc μ.mass x ≤ ∏ _i : Fin m, (1 - η) := (mass_bernoulli nonneg (by linarith) x).trans_le <|
          Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> linarith) fun _ _ => by split_ifs <;> linarith
      _ ≤ Real.exp (-(m * η)) := by simpa using Real.one_sub_pow_le_exp_neg_mul (x := η) (by linarith) m
      _ ≤ Real.exp (-2) := Real.exp_le_exp.2 <| by
          have mean := (eq_div_iff n_pos.ne').1 hη
          push_cast at mean
          linarith
      _ ≤ 1 / 3 := by numerical
  have differ (x : Str m) : 2 / 3 ≤ μ.ex fun y => fails x y + fails y x := by
    refine le_trans ?_ (μ.ex_mono (mirror x))
    rw [← Law.pr_eq, Law.pr_not]
    linarith [unlikely x, μ.mass_def x]
  have both := μ.const_le_ex differ
  simp only [Law.ex_add] at both
  linarith [μ.ex_comm μ fails]

/-- Without the condition on the distance, the assumption would be trivially true (Section 1.2). -/
theorem distance_needed (pos : 0 < a) (lt : a < 1) : ∀ᶠ n in atTop, Even n →
    ∃ C : BinaryCode n, SelfOrthogonal C ∧ ∀ decoder, 1 / 3 ≤ failureProb C ((n : ℝ) ^ a) decoder := by
  have errors : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ a ∧ 2 * (n : ℝ) ^ a ≤ n := by growth
  filter_upwards [errors]
  rintro _ ⟨many, few⟩ ⟨m, rfl⟩
  exact exists_ambiguous_code m many few

/-! ## The basis does not matter -/

/-- The assumption says the same if the generator matrix is chosen after the circuit too, because a circuit can bring it into
echelon form. -/
theorem decodingHard_iff_any_generator : DecodingHard a ↔
    ∃ d₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ c : ℕ, ∀ᶠ n in atTop, Even n →
      ∀ circuit : Matrix (Fin n) (Fin n) F2 × Str n → Law (Str n), HasRandomCirc circuit (n ^ c) →
        ∃ G : Matrix (Fin n) (Fin n) F2, SelfOrthogonal (ofGenerator G) ∧ (ofGenerator G).DistanceAtLeast (d₀ * n) ∧
          κ < failureProb (ofGenerator G) ((n : ℝ) ^ a) fun x => circuit (G, x) := by
  refine exists_congr fun d₀ => and_congr_right fun _ => exists_congr fun κ => and_congr_right fun _ =>
    ⟨fun hard c => (hard c).mono fun n hard even circuit small => ?_, fun hard c => ?_⟩
  · obtain ⟨C, fails⟩ := hard even circuit small
    exact ⟨echelon C, by rwa [show ofGenerator (echelon C) = C from span_echelon C]⟩
  obtain ⟨s, bounded, reduces⟩ : PolySize fun n (G : Matrix (Fin n) (Fin n) F2) => echelon (ofGenerator G) :=
    Efficient.polySize (by unfold Efficient ofGenerator; polytime)
  obtain ⟨c', room⟩ := Shared.polyBounded_iff_eventually.1 ((Shared.PolyBounded.id.pow c).add bounded)
  filter_upwards [hard c', room] with n hard (room : n ^ c + s n ≤ n ^ c') even circuit ⟨coins, few, g, small, eq⟩
  have wires := IsProj.id (α := (Matrix (Fin n) (Fin n) F2 × Str n) × Str coins)
  have composed := small.comp
    ((((reduces n).comp_proj wires.fst.fst).prodMk (wires.fst.snd.hasCirc (s := 0))).prodMk (wires.snd.hasCirc (s := 0)))
  obtain ⟨G, fails⟩ := hard even (fun p => circuit (echelon (ofGenerator p.1), p.2))
    ⟨coins, by omega, _, composed.mono room, fun _ => eq _⟩
  exact ⟨_, fails⟩

/-- `DecodingEasy` gives one sequence of lengths and circuits that serves for all `d₀` and `κ`, and for any generator matrix. -/
theorem DecodingEasy.one_family (easy : DecodingEasy a) :
    ∃ (c : ℕ) (n : ℕ → ℕ) (circuit : ∀ j, Matrix (Fin (n j)) (Fin (n j)) F2 × Str (n j) → Law (Str (n j))),
      StrictMono n ∧ (∀ j, HasRandomCirc (circuit j) (n j ^ c)) ∧ ∀ d₀ > (0 : ℝ), ∀ κ > (0 : ℝ), ∀ᶠ j in atTop,
        ∀ G, SelfOrthogonal (ofGenerator G) → (ofGenerator G).DistanceAtLeast (d₀ * n j) →
          failureProb (ofGenerator G) ((n j : ℝ) ^ a) (fun x => circuit j (G, x)) ≤ κ := by
  obtain ⟨c, easy⟩ := easy
  obtain ⟨s, bounded, reduces⟩ : PolySize fun n (G : Matrix (Fin n) (Fin n) F2) => echelon (ofGenerator G) :=
    Efficient.polySize (by unfold Efficient ofGenerator; polytime)
  obtain ⟨c', room⟩ := Shared.polyBounded_iff_eventually.1 ((Shared.PolyBounded.id.pow c).add bounded)
  obtain ⟨n, mono, each⟩ := extraction_forall_of_frequently fun j : ℕ =>
    (easy _ (Nat.one_div_pos_of_nat (n := j)) _ (Nat.one_div_pos_of_nat (n := j))).and_eventually room
  choose circuit small decodes using fun j => (each j).1.2
  refine ⟨c', n, fun j p => circuit j (echelon (ofGenerator p.1), p.2), mono, fun j => ?_, fun d₀ hd κ hκ => ?_⟩
  · obtain ⟨coins, few, g, small, eq⟩ := small j
    have room : n j ^ c + s (n j) ≤ n j ^ c' := (each j).2
    have wires := IsProj.id (α := (Matrix (Fin (n j)) (Fin (n j)) F2 × Str (n j)) × Str coins)
    have composed := small.comp ((((reduces (n j)).comp_proj wires.fst.fst).prodMk
      (wires.fst.snd.hasCirc (s := 0))).prodMk (wires.snd.hasCirc (s := 0)))
    exact ⟨coins, by omega, _, composed.mono room, fun _ => eq _⟩
  · have late : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) ≤ d₀ ∧ 1 / ((j : ℝ) + 1) ≤ κ := by growth
    exact late.mono fun j both G orthogonal far => (decodes j _ orthogonal
      (far.mono le_rfl (mul_le_mul_of_nonneg_right both.1 (n j).cast_nonneg))).trans both.2

end WorstCaseCodes
