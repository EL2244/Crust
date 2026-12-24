import FunctionInversion.Intersections.Configurations

/-!
# Testing for intersections

The tests of one round, from Section 8.3. Each step `s` of the round's segment comes with a tree `D s`, and the test of
a trial runs that tree for as many steps as the witness says. The trial *passes* if its run meets an earlier one.

On a uniform function few trials pass, whatever the witness is (`tests_sound`). But if the runs all cover a large part
of one host, then nearly all of them must pass (`tests_complete`).
-/

noncomputable section
namespace FunctionInversion
open Finset Real

variable [Parameters] [Setting] (D : Fin t → Tree U Y)

/-- A test stops before its run `V` meets the earlier tests, or becomes so easy to hit that later tests could meet it
without any luck. -/
def Stops (earlier V : Finset U) : Prop := Meets V earlier ∨ 1 / (P : ℝ) ^ 37 < hitChance D V

theorem stops_mono (earlier : Finset U) : Monotone (Stops D earlier) := fun _ _ sub =>
  Or.imp (·.mono sub (Subset.refl _))
    (·.trans_le (Law.ex_mono _ fun _ => Law.pr_mono _ fun _ h => h.mono (Subset.refl _) sub))

theorem not_stops_empty (earlier : Finset U) : ¬Stops D earlier ∅ := by
  simp [Stops, hitChance, Meets]

/-- The points that the test of `τ` queries. -/
def test (τ : Trial) (earlier : Finset U) : (U → Y) → Finset U :=
  ((D τ.step).stopBefore (Stops D earlier) (stops_mono D earlier)).first τ.entry

/-- The points that the tests of a list of trials query. -/
def tested : List Trial → (U → Y) → Finset U
  | [], _ => ∅
  | τ :: τs, f => tested τs f ∪ test D τ (tested τs f) f

/-- The number of trials that pass, which means that their test was stopped. -/
def passCount : List Trial → (U → Y) → ℝ
  | [], _ => 0
  | τ :: τs, f => passCount τs f + 𝟙[Stops D (tested D τs f) ((D τ.step).first τ.entry f)]

/-- The number of nonzero entries. -/
def entryCount (τs : List Trial) : ℝ := (τs.map fun τ => 𝟙[τ.entry ≠ 0]).sum

theorem entryCount_nonneg (τs : List Trial) : 0 ≤ entryCount τs :=
  List.sum_nonneg (List.forall_mem_map.2 fun _ _ => ind_nonneg _)

theorem not_stops_test (τ : Trial) (earlier : Finset U) (f : U → Y) : ¬Stops D earlier (test D τ earlier f) :=
  Tree.not_bad_stopBefore _ (not_stops_empty D earlier) _ f

/-! ## What the tests depend on -/

theorem tested_adaptive : ∀ τs, Adaptive (tested D τs)
  | [] => fun _ _ _ => rfl
  | τ :: τs => (tested_adaptive τs).andThen (next := test D τ) (tested_adaptive τs) fun _ => Tree.adaptive _ _

theorem passCount_determined : ∀ τs, DeterminedBy (tested D τs) (passCount D τs)
  | [], _, _, _ => rfl
  | τ :: τs, f, g, agree => by
    have earlier := fun x hx => agree x (mem_union_left _ hx)
    have now := (D τ.step).stopped_determined (stops_mono D (tested D τs f)) τ.entry f g fun x hx =>
      agree x (mem_union_right _ hx)
    simp only [passCount, passCount_determined τs f g earlier, tested_adaptive D τs f g earlier, now]

/-- The tests see the function only through the runs. -/
theorem passCount_congr {τs : List Trial} {f g : U → Y}
    (same : ∀ τ ∈ τs, ∀ i ≤ τ.entry, (D τ.step).first i g = (D τ.step).first i f) :
    passCount D τs g = passCount D τs f := by
  suffices tested D τs g = tested D τs f ∧ passCount D τs g = passCount D τs f from this.2
  induction τs with
  | nil => exact ⟨rfl, rfl⟩
  | cons τ τs ih =>
    rw [List.forall_mem_cons] at same
    simp only [tested, passCount, test, ih same.2, Tree.stopBefore_congr _ same.1, same.1 _ le_rfl, and_self]

/-! ## On a uniform function, few trials pass -/

theorem hitChance_tested (f : U → Y) : ∀ τs, hitChance D (tested D τs f) ≤ τs.length / (P : ℝ) ^ 37
  | [] => by simp [tested, hitChance, Meets]
  | τ :: τs => by
    have union (A B : Finset U) : hitChance D (A ∪ B) ≤ hitChance D A + hitChance D B := by
      simp only [hitChance, ← Law.ex_add]
      exact Law.ex_mono _ fun s => Law.pr_le_add _ fun g h => not_and_or.1 (mt disjoint_union_right.2 h)
    rw [List.length_cons, Nat.cast_succ, add_div]
    exact (union _ _).trans (add_le_add (hitChance_tested f τs) (not_lt.1 (not_or.1 (not_stops_test D τ _ f)).2))

variable {D}

/-- In a good round, a trial passes with probability at most `1 / P ^ 26`, given the answers to the earlier tests. -/
theorem pr_stops_le (good : meetChance D ≤ 1 / (P : ℝ) ^ 74) {V : Finset U}
    (hard : hitChance D V ≤ (k - 1) / (P : ℝ) ^ 37) {l : ℕ} (short : l ≤ L) (f : U → Y) :
    𝐄 s : Fin t, Pr[g : U → Y | Stops D V ((D s).first l (V.piecewise f g))] ≤ 1 / (P : ℝ) ^ 26 := by
  have P0 := P_pos
  -- Until it meets `V`, the run does not see the answers on `V`.
  have resample (s : Fin t) (g : U → Y) (h : Stops D V ((D s).first l (V.piecewise f g))) :
      Stops D V ((D s).first L g) := by
    refine stops_mono D V ((D s).first_mono short g) ?_
    by_cases misses : Disjoint ((D s).first l g) V
    · rwa [(D s).adaptive l g _ fun x hx => V.piecewise_eq_of_notMem f g (disjoint_left.1 misses hx)] at h
    · exact .inl misses
  calc 𝐄 s : Fin t, Pr[g : U → Y | Stops D V ((D s).first l (V.piecewise f g))]
      ≤ hitChance D V + meetChance D / (1 / (P : ℝ) ^ 37) := by
        rw [hitChance, meetChance, ← Law.ex_div_const, ← Law.ex_add]
        refine Law.ex_mono _ fun s => (Law.pr_le_add _ (resample s)).trans (add_le_add le_rfl ?_)
        exact Law.pr_gt_le _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (by positivity)
    _ ≤ (k - 1) / (P : ℝ) ^ 37 + 1 / (P : ℝ) ^ 74 / (1 / (P : ℝ) ^ 37) := by gcongr
    _ = 1 / (P : ℝ) ^ 26 := by rw [cast_k]; field_simp; ring

/-- The logarithm of `P ^ (26 K) / 2 ^ |ω|`, for `K` trials that pass and `|ω|` nonzero entries. -/
def score (passes entries : ℝ) : ℝ := 26 * log P * passes - log 2 * entries

theorem exp_score_add (a b a' b' : ℝ) : exp (score (a + a') (b' + b)) = exp (score a b) * exp (score a' b') := by
  rw [← exp_add, score, score, score]; ring_nf

/-- A trial whose entry is drawn from a fixed law, without a look at the function. -/
def blindTrial (prior : Law ℕ) : Law Trial := (unif (Fin t)).bind fun s => prior.map (Trial.mk s)

/-- A list of `j` such trials. The law of an entry may depend on the earlier trials. -/
abbrev blindTrials (prior : List Trial → Law ℕ) (j : ℕ) : Law (List Trial) := process (fun τs => blindTrial (prior τs)) j

/-- One test multiplies `P ^ (26 K) / 2 ^ |ω|` by at most 1 in expectation. -/
theorem test_sound (good : meetChance D ≤ 1 / (P : ℝ) ^ 74) {V : Finset U}
    (hard : hitChance D V ≤ (k - 1) / (P : ℝ) ^ 37) {l : ℕ} (short : l ≤ L) (f : U → Y) :
    𝐄 s : Fin t, 𝐄 g : U → Y, exp (score 𝟙[Stops D V ((D s).first l (V.piecewise f g))] 𝟙[l ≠ 0]) ≤ 1 := by
  obtain rfl | nonzero := eq_or_ne l 0
  · simp [score, not_stops_empty]
  have factor (p : Prop) : exp (score 𝟙[p] 𝟙[l ≠ 0]) ≤ (1 + (P : ℝ) ^ 26 * 𝟙[p]) / 2 := by
    have power : exp (26 * log P) = (P : ℝ) ^ 26 := by rw [← exp_log (pow_pos P_pos 26), log_pow]; norm_num
    rw [score, ind_pos nonzero, mul_one, exp_sub, exp_log two_pos]
    gcongr
    by_cases hp : p <;> simp [hp, power]
  refine (Law.ex_mono _ fun s => Law.ex_mono _ fun g => factor _).trans ?_
  simp only [Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_ind]
  have rare := (le_div_iff₀' (pow_pos P_pos 26)).1 (pr_stops_le good hard short f)
  linarith only [rare]

/-- **Soundness in one good round.** -/
theorem tests_sound (good : meetChance D ≤ 1 / (P : ℝ) ^ 74) {prior : List Trial → Law ℕ}
    (short : ∀ τs, ∀ l ∈ (prior τs).support, l ≤ L) :
    ∀ j ≤ k, 𝐄 τs ∼ blindTrials prior j, 𝐄 f : U → Y, exp (score (passCount D τs f) (entryCount τs)) ≤ 1
  | 0, _ => by simp [score, passCount, entryCount]
  | j + 1, le => by
    rw [ex_process_succ]
    refine le_trans (Law.ex_mono_support _ fun τs hτs => ?_) (tests_sound good short j (Nat.le_of_succ_le le))
    have hard (f : U → Y) : hitChance D (tested D τs f) ≤ (k - 1) / (P : ℝ) ^ 37 := by
      refine (hitChance_tested D f τs).trans (div_le_div_of_nonneg_right ?_ (pow_pos P_pos _).le)
      rw [length_of_mem_process hτs, le_sub_iff_add_le]
      exact_mod_cast le
    -- Condition on the answers to the earlier tests.
    rw [Law.ex_comm]
    simp only [passCount, entryCount, List.map_cons, List.sum_cons, exp_score_add, Law.ex_const_mul]
    refine (tested_adaptive D τs).ex_mul_le ((passCount_determined D τs).comp fun K => exp (score K _))
      (fun _ => (exp_pos _).le) fun f => ?_
    simp only [(tested_adaptive D τs).on_piecewise (Subset.refl _)]
    rw [Law.ex_comm]
    simp only [blindTrial, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    exact (prior τs).ex_le_const_support fun l hl => test_sound good (hard f) (short τs l hl) f

/-! ## Runs that share a host must meet -/

/-- The tests query disjoint sets, so few of them can run to the end and take `κL` points from one set `H`. -/
theorem tests_complete (D : Fin t → Tree U Y) (H : Finset U) (f : U → Y) : ∀ τs : List Trial,
    (τs.map fun τ => 𝟙[κL ≤ #(H ∩ (D τ.step).first τ.entry f)]).sum ≤ passCount D τs f + #(H ∩ tested D τs f) / κL
  | [] => by simp [passCount, tested]
  | τ :: τs => by
    have disjoint : Disjoint (H ∩ tested D τs f) (H ∩ test D τ (tested D τs f) f) :=
      (not_not.1 (not_or.1 (not_stops_test D τ _ f)).1).symm.mono inter_subset_right inter_subset_right
    have passes_or_takes : 𝟙[κL ≤ #(H ∩ (D τ.step).first τ.entry f)] ≤
        𝟙[Stops D (tested D τs f) ((D τ.step).first τ.entry f)] + #(H ∩ test D τ (tested D τs f) f) / κL := by
      have nonneg := div_nonneg (Nat.cast_nonneg #(H ∩ test D τ (tested D τs f) f)) κL_pos.le
      refine ind_le (add_nonneg (ind_nonneg _) nonneg) fun large => ?_
      by_cases stops : Stops D (tested D τs f) ((D τ.step).first τ.entry f)
      · rwa [ind_pos stops, le_add_iff_nonneg_right]
      · rwa [ind_neg stops, zero_add, test, Tree.stopBefore_eq _ stops, one_le_div κL_pos, Nat.cast_le]
    rw [List.map_cons, List.sum_cons, passCount, tested, inter_union_distrib_left, card_union_of_disjoint disjoint,
      Nat.cast_add, add_div]
    linarith only [passes_or_takes, tests_complete D H f τs]

end FunctionInversion
