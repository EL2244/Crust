import MaxCutOneWay.Background.Costs
import MerklePuzzles.Definitions.Problems
import Shared.Probability.Concentration.Hoeffding

/-!
# One good solver among many is enough

Suppose that we have several algorithms for Zero-Weight Clique, and know only that one of them is right. With each of
them we look for a clique, one vertex at a time, and then we check what we have found. So the wrong ones do no harm.
-/

noncomputable section
namespace MaxCutOneWay.CliquesFromCuts
open MerklePuzzles Filter

/-! ## From deciding to finding -/

section
variable {k n W : ℕ}

/-- Is there a clique of weight zero? -/
abbrev hasZeroClique (w : Weights k n W) : Bool := decide (∃ v, cliqueWeight w v = 0)

/-- The graph whose cliques are those of `w` that begin with the first `t` vertices of `v`. -/
def pin (w : Weights k n W) (t : ℕ) (v : Fin k → Fin n) : Weights k n W := fun p p' u u' =>
  w p p' (if p.val < t then v p else u) (if p'.val < t then v p' else u')

theorem cliqueWeight_pin (w : Weights k n W) (t : ℕ) (v u : Fin k → Fin n) :
    cliqueWeight (pin w t v) u = cliqueWeight w fun p => if p.val < t then v p else u p := rfl

/-- Choose the vertex `u` in the part `t`. -/
def setVertex (v : Fin k → Fin n) (t : ℕ) (u : Fin n) : Fin k → Fin n := fun p => if p.val = t then u else v p

/-- A clique keeps its weight when its next vertex is pinned too. -/
theorem cliqueWeight_pin_succ (w : Weights k n W) (t : Fin k) (v u : Fin k → Fin n) :
    cliqueWeight (pin w (t + 1) (setVertex v t (u t))) u = cliqueWeight (pin w t v) u := by
  rw [cliqueWeight_pin, cliqueWeight_pin]
  exact congrArg _ (funext fun p => by unfold setVertex; grind)

variable [NeZero n]

/-- In each of the first `t` parts, choose the first vertex with which, according to the test, a clique of weight zero
can still be completed. -/
def findClique (test : Weights k n W → Bool) (w : Weights k n W) : ℕ → Fin k → Fin n
  | 0 => fun _ => 0
  | t + 1 => setVertex (findClique test w t) t <|
      (first fun u => test (pin w (t + 1) (setVertex (findClique test w t) t u)) = true).getD 0

/-- If the test is right about all the pinned graphs, then the search finds a clique of weight zero. -/
theorem cliqueWeight_findClique {test : Weights k n W → Bool} {w : Weights k n W} (yes : ∃ v, cliqueWeight w v = 0)
    (right : ∀ t < k, ∀ v, test (pin w (t + 1) v) = hasZeroClique (pin w (t + 1) v)) :
    cliqueWeight w (findClique test w k) = 0 := by
  suffices ∀ t ≤ k, ∃ u, cliqueWeight (pin w t (findClique test w t)) u = 0 by
    obtain ⟨u, zero⟩ := this k le_rfl
    simpa only [cliqueWeight_pin, Fin.is_lt, ite_true] using zero
  intro t lt
  induction t with
  | zero => simpa only [cliqueWeight_pin, Nat.not_lt_zero, ite_false] using yes
  | succ t ih =>
    obtain ⟨u, zero⟩ := ih (by omega)
    have possible : test (pin w (t + 1) (setVertex (findClique test w t) t (u ⟨t, lt⟩))) = true :=
      (right t lt _).trans (decide_eq_true ⟨u, (cliqueWeight_pin_succ w ⟨t, lt⟩ _ u).trans zero⟩)
    rw [findClique]
    cases found : first fun u => test (pin w (t + 1) (setVertex (findClique test w t) t u)) = true with
    | none => exact (first_eq_none.1 found _ possible).elim
    | some vertex => exact of_decide_eq_true ((right t lt _).symm.trans (first_eq_some.1 found).1)

/-- Search with each of the tests, and say whether one of the cliques that they find has weight zero. -/
abbrev searchWithAll {m : ℕ} (tests : Fin m → Weights k n W → Bool) (w : Weights k n W) : Bool :=
  decide (∃ i, cliqueWeight w (findClique (tests i) w k) = 0)

/-- The answer is right unless the good test `i` errs on one of the `k n ^ k` pinned graphs. -/
theorem pr_searchWithAll_wrong {Ω : Type} {m : ℕ} {ε : ℝ} (μ : Law Ω) (tests : Ω → Fin m → Weights k n W → Bool)
    (i : Fin m) (reliable : ∀ w, (μ.pr fun coins => tests coins i w ≠ hasZeroClique w) ≤ ε) (w : Weights k n W) :
    (μ.pr fun coins => searchWithAll (tests coins) w ≠ hasZeroClique w) ≤ (k * n ^ k : ℕ) * ε := by
  have rare := μ.pr_exists_le_card_mul_const fun q : Fin k × (Fin k → Fin n) => reliable (pin w (q.1 + 1) q.2)
  refine le_trans (μ.pr_mono fun coins wrong => not_forall.1 fun right => wrong ?_) (rare.trans_eq (by simp))
  exact decide_eq_decide.2
    ⟨fun ⟨_, zero⟩ => ⟨_, zero⟩, fun yes => ⟨i, cliqueWeight_findClique yes fun t lt v => right (⟨t, lt⟩, v)⟩⟩

end

/-! ## Majority votes -/

variable [Scale] [Model] {X : ℕ → Type} [∀ N, Stored (X N)] {a ρ : ℝ} {good : Filter ℕ}

/-- A majority vote makes the error negligible, on every input on which one answer is likely. -/
theorem exists_majority {A : ∀ N, X N → Law Bool} (cost : Samples a A) : ∃ (B : ∀ N, X N → Law Bool) (ε : ℕ → ℝ),
    Samples a B ∧ Negligible ε ∧ ∀ N x b, 2 / 3 ≤ (A N x).pr (· = b) → (B N x).pr (· ≠ b) ≤ ε N := by
  have := cost.input
  have := cost.nonneg
  have copies : Fast a fun N (x : X N) (_ : Fin (repetitions N)) => x := .of_local
  have voting := (Samples.each copies cost).step fun N _ (votes : Fin (repetitions N) → Bool) =>
    decide (repetitions N < 2 * (Finset.univ.filter fun i => votes i = true).card)
  refine ⟨_, _, voting, .pow_repetitions (Real.exp_pos (-(1 / 18))) (Real.exp_lt_one_iff.2 (by norm_num)),
    fun N x b likely => ?_⟩
  have hoeffding := Law.hoeffding_majority (ε := 1 / 6) (fun _ : Fin (repetitions N) => A N x)
    (fun _ vote => vote = b) (fun _ => le_trans (by norm_num) likely) (by norm_num)
  rw [Law.pr_map]
  refine le_trans (Law.pr_mono _ fun votes wrong => ?_) (hoeffding.trans_eq ?_)
  · have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => votes i = true
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at total ⊢
    cases b <;> simp only [ne_eq, decide_eq_false_iff_not, decide_eq_true_eq] at wrong <;> omega
  · rw [← Real.exp_nat_mul, Fintype.card_fin]
    exact congrArg _ (by ring)

theorem computes_of_likely {A : ∀ N, X N → Law Bool} {f : ∀ N, X N → Bool} (cost : Samples a A)
    (likely : ∀ᶠ N in good, ∀ x, 2 / 3 ≤ (A N x).pr (· = f N x)) : Computes good a f :=
  let ⟨B, ε, cost, negligible, reliable⟩ := exists_majority cost
  ⟨B, ε, cost, negligible, likely.mono fun N likely x => reliable N x _ (likely x)⟩

/-! ## The cost of the search -/

variable {k : ℕ} {n W : ℕ → ℕ} [Param n]

theorem local_cliqueWeight : Local fun N (x : Weights k (n N) (W N) × (Fin k → Fin (n N))) => cliqueWeight x.1 x.2 := by
  have sum : Local fun _ (z : Fin k × Fin k → ℤ) => ∑ p, z p :=
    .int_difference (u := fun _ z => ∑ p, (z p).toNat) (v := fun _ z => ∑ p, (-z p).toNat) (by locality) (by locality)
      fun _ z => by simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, Int.toNat_sub_toNat_neg]
  have terms : Local fun N (x : Weights k (n N) (W N) × (Fin k → Fin (n N))) (p : Fin k × Fin k) =>
    if p.1 < p.2 then (x.1 p.1 p.2 (x.2 p.1) (x.2 p.2)).val else 0 := by locality
  exact (sum.comp terms).of_eq fun _ _ => Fintype.sum_prod_type _

variable [∀ N, NeZero (n N)] [vertices : Grows n ρ]

/-- The search makes `n` tests for each part. -/
theorem fast_findClique (test : ∀ N, X N → Weights k (n N) (W N) → Bool)
    (cost : Fast a fun N (p : X N × Weights k (n N) (W N)) => test N p.1 p.2) (t : ℕ) :
    Fast (ρ + a) fun N (p : X N × Weights k (n N) (W N)) => findClique (test N p.1) p.2 t := by
  have := cost.input
  have := cost.nonneg
  have := vertices.nonneg
  induction t with
  | zero => exact Fast.of_local (f := fun N (_ : X N × Weights k (n N) (W N)) (_ : Fin k) => (0 : Fin (n N)))
  | succ t ih =>
    have questions := ih.step (fun N p v (u : Fin (n N)) => (p.1, pin p.2 (t + 1) (setVertex v t u)))
      (by unfold pin setVertex; locality)
    have answers := (questions.each cost).step fun N _ yes (u : Fin (n N)) => yes u = true
    have vertex := ((Fast.firstTrue n).mono (b := ρ + a)).comp answers
    have chosen := (ih.pair vertex).step (fun _ _ p => setVertex p.1 t (p.2.getD 0)) (by unfold setVertex; locality)
    exact chosen

/-- Searching with `n` tests costs `n ^ 2` times as much as one test. -/
theorem computes_searchWithAll (tests : ∀ N, X N → Fin (n N) → Weights k (n N) (W N) → Bool) (sized : Sized X a)
    (cost : Fast a fun N (p : (X N × Fin (n N)) × Weights k (n N) (W N)) => tests N p.1.1 p.1.2 p.2)
    (graphs : 2 * ρ ≤ a) :
    Computes good (2 * ρ + a) fun N (p : Weights k (n N) (W N) × X N) => searchWithAll (tests N p.2) p.1 := by
  have := vertices.nonneg
  have := local_cliqueWeight (k := k) (n := n) (W := W)
  have searches : Fast (2 * ρ + a) fun N (p : Weights k (n N) (W N) × X N) (i : Fin (n N)) => ((p.2, i), p.1) :=
    .of_local
  have found := searches.each (fast_findClique (fun N (p : X N × Fin (n N)) => tests N p.1 p.2) cost k)
  have checked := found.step fun N p clique (i : Fin (n N)) => decide (cliqueWeight p.1 (clique i) = 0)
  exact computes_any checked.computes fun _ _ => by simp only [decide_eq_true_eq]

/-- **If one of `n` algorithms is right, then searching with all of them solves the problem,** at `n ^ 2` times their
cost. -/
theorem computes_of_some_solver {solver : ∀ N, Fin (n N) × Weights k (n N) (W N) → Law Bool} (cost : Samples a solver)
    (graphs : 2 * ρ ≤ a) (right : ∀ᶠ N in good, ∃ i, ∀ w, 2 / 3 ≤ (solver N (i, w)).pr (· = hasZeroClique w)) :
    Computes good (2 * ρ + a) fun N (w : Weights k (n N) (W N)) => hasZeroClique w := by
  have := vertices.nonneg
  -- After a majority vote, one string of coins can serve for all the tests.
  obtain ⟨majority, ε, voting, negligible, reliable⟩ := exists_majority cost
  obtain ⟨r, vote, δ, _, _, fast, negligible', close⟩ := voting.sampler
  have searching := computes_searchWithAll (good := good) (fun N coins i w => vote N ((i, w), coins)) (.coins r)
    (fast.call fun N (p : (BitString (r N) × Fin (n N)) × Weights k (n N) (W N)) => ((p.1.2, p.2), p.1.1)) graphs
  have few : Poly fun N => k * n N ^ k := Param.poly
  refine searching.of_random ((negligible.add negligible').mul few) (right.mono fun N ⟨i, right⟩ => ?_)
  refine pr_searchWithAll_wrong _ (fun coins i w => vote N ((i, w), coins)) i fun w => ?_
  exact ((close N (i, w)).symm.pr_le (· ≠ hasZeroClique w)).trans (add_le_add (reliable N _ _ (right w)) le_rfl)

end MaxCutOneWay.CliquesFromCuts
