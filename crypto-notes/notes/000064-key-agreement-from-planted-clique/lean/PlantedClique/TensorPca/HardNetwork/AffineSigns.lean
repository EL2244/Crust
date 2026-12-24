import CliqueToHypergraph.Tensor.Smoothing
import PlantedClique.TensorPca.Solvers

/-!
# Solvers that read the signs of affine forms

The solver of Lemma 14.10 adds Gaussian noise to its instance, and then looks only at the signs of the results. A
circuit can do as well. It has the best noise built in, so that these are the signs of fixed affine forms in the
instance. And rounding the instance seldom changes such a sign, because a Gaussian is seldom close to a given point.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph CliqueToHypergraph.Pca Complexity Finset Matrix MeasureTheory

variable {α I J : Type} [MeasurableSpace α] [Fintype I] {P n W Z : ℕ} {x : Fin n → ℝ} {σ : ℝ}

/-- The signs of the affine forms `⟨a j, T⟩ + b j`. -/
def affineSigns (a : J → I → ℝ) (b : J → ℝ) (T : I → ℝ) (j : J) : Bool := 0 ≤ a j ⬝ᵥ T + b j

@[fun_prop] theorem measurable_affineSigns (a : J → I → ℝ) {b : α → J → ℝ} {T : α → I → ℝ} (hb : Measurable b)
    (hT : Measurable T) : Measurable fun ω => affineSigns a (b ω) (T ω) := by
  unfold affineSigns; fun_prop

variable [Fintype J]

/-! ## Rounding the instance -/

/-- A small error seldom changes the sign of an affine form in Gaussians. -/
theorem pr_sign_changes_le (a : I → ℝ) (b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((gaussian I).pr fun G => ∃ e, l2Norm e ≤ δ ∧ ¬(0 ≤ a ⬝ᵥ G + b + a ⬝ᵥ e ↔ 0 ≤ a ⬝ᵥ G + b)) ≤ δ := by
  obtain rfl | nonzero := eq_or_ne a 0
  · simpa [Random.pr] using hδ
  have pos := l2Norm_pos.2 nonzero
  have interval (z : ℝ) : |l2Norm a * z + b| ≤ l2Norm a * δ ↔ -b / l2Norm a - δ ≤ z ∧ z ≤ -b / l2Norm a + δ := by
    rw [abs_le, sub_le_iff_le_add, ← sub_le_iff_le_add (a := z), div_le_iff₀ pos, le_div_iff₀ pos]
    grind
  calc _ ≤ (gaussian I).pr fun G => |a ⬝ᵥ G + b| ≤ l2Norm a * δ := Random.pr_mono _ fun G ⟨e, small, changes⟩ => by
        obtain ⟨_, _⟩ := abs_le.1 ((abs_dotProduct_le a e).trans (mul_le_mul_of_nonneg_left small pos.le))
        exact abs_le.2 (by grind)
    _ = stdNormal.real (Set.Icc (-b / l2Norm a - δ) (-b / l2Norm a + δ)) := by
        rw [Random.pr_eq, ex_gaussian_dotProduct a fun t => if |t + b| ≤ l2Norm a * δ then 1 else 0]
        simp only [interval]
        exact integral_ite_one measurableSet_Icc
    _ ≤ δ := by
        grw [stdNormal_real_Icc (by linarith), le_of_abs_le (abs_normalCDF_sub_le _ _), ← two_le_sqrt_two_pi]
        grind

/-- So a few affine forms nearly always have the same signs on the instance as on its digits. -/
theorem pr_affineSigns_differ_le (a : J → Tensor P n) (b : J → ℝ) (size : n ^ P ≤ W) (ratio : |σ| ≤ W) (large : 4 ≤ W)
    (hx : l2Norm x ≤ 1) :
    ((gaussian _).pr fun G => affineSigns a b (asRead W (spiked σ x G)) ≠ affineSigns a b (spiked σ x G))
      ≤ (2 + Fintype.card J) / W := by
  have split (j : J) (G : Tensor P n) : a j ⬝ᵥ spiked σ x G = a j ⬝ᵥ spiked σ x 0 + a j ⬝ᵥ G := by
    simp [spiked, dotProduct, mul_add, sum_add_distrib]
  have changes := ((gaussian _).pr_exists_le _).trans <| sum_le_sum fun j _ =>
    pr_sign_changes_le (a j) (a j ⬝ᵥ spiked σ x 0 + b j) (δ := 1 / W) (by positivity)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div] at changes
  -- If the signs differ, then the instance was misread, or else an error of at most `1 / W` changed one of them.
  grw [add_div, ← pr_misread_le size ratio large hx, ← changes, ← Random.pr_or_le]
  refine Random.pr_mono _ fun G differ => ?_
  obtain ⟨j, differ⟩ := Function.ne_iff.1 differ
  refine (lt_or_ge _ _).imp id fun accurate => ⟨j, _, accurate, fun same => differ (decide_eq_decide.2 ?_)⟩
  rw [dotProduct_sub] at same
  have := split j G
  grind

/-- Therefore it costs a solver little to take the signs from the digits. -/
theorem le_successOnDigits (a : J → Tensor P n) (b : J → ℝ) (out : (J → Bool) → Fin n → ℝ) (size : n ^ P ≤ W)
    (ratio : |σ| ≤ W) (large : 4 ≤ W) (hZ : Z ≤ W) :
    ((sphere (Fin n)).ex fun x => (gaussian _).pr fun G => WellAligned Z x (out (affineSigns a b (spiked σ x G))))
      ≤ successOnDigits σ (fun w : _ → Numeral W => out (affineSigns a b fun i => value (w i)))
        + (2 + Fintype.card J) / W := by
  have : Measurable out := .of_discrete
  refine ex_pr_le_add (F := fun x G => WellAligned W x (out (affineSigns a b (asRead W (spiked σ x G)))))
    (ae_sphere_le_one.mono fun x hx => ?_)
  grw [← pr_affineSigns_differ_le a b size ratio large hx, ← Random.pr_or_le]
  exact Random.pr_mono _ fun G good => (eq_or_ne _ _).imp (fun same => by rw [same]; exact good.mono hZ) id

/-! ## The circuit -/

/-- The secret `x` is drawn from `μ` and the noise `G` from `ν`. The solver draws real coins `ω` and a circuit `c`, and
succeeds if `E` holds. If its chance is above `t`, then so it is for some fixed `ω` and `c`. -/
private theorem exists_fixed_coins {β Ω Γ : Type} [MeasurableSpace β] [MeasurableSpace Ω] {μ : Random α} {ν : Random β}
    {coins : Random Ω} {C : Law Γ} (E : Ω → Γ → α → β → Prop) {t : ℝ}
    (measurable : ∀ c, Measurable fun p : (α × β) × Ω => E p.2 c p.1.1 p.1.2)
    (often : t < μ.ex fun x => ν.ex fun G => coins.ex fun ω => C.pr fun c => E ω c x G) :
    ∃ ω, ∃ c ∈ C.support, t < μ.ex fun x => ν.pr (E ω c x) := by
  classical
  let inputs := μ.toMeasure.prod ν.toMeasure
  let chance (p : α × β) (ω : Ω) : ℝ := C.pr fun c => E ω c p.1 p.2
  have each (c : Γ) := @IsTest.indicator _ _ _ (Classical.decPred _) (measurable c)
  have joint : Integrable chance.uncurry (inputs.prod coins) := (IsTest.ex C each).integrable
  -- By Fubini's theorem the real coins may be drawn first. We fix them, and then the circuit.
  obtain ⟨ω, good⟩ := exists_integral_le joint.integral_prod_right
  obtain ⟨c, mem, best⟩ := C.exists_mem_ex_le fun c => ∫ p, if E ω c p.1 p.2 then 1 else 0 ∂inputs
  have fix : Measurable fun p : α × β => (p, ω) := by fun_prop
  have event := ((measurable c).fun_comp fix).setOf
  refine ⟨ω, c, mem, ?_⟩
  calc t < ∫ p, ∫ ω, chance p ω ∂coins ∂inputs := often.trans_eq (integral_prod _ joint.integral_prod_left).symm
    _ = ∫ ω, ∫ p, chance p ω ∂inputs ∂coins := integral_integral_swap joint
    _ ≤ ∫ p, chance p ω ∂inputs := good
    _ = C.ex fun c => ∫ p, if E ω c p.1 p.2 then 1 else 0 ∂inputs := (ex_integral C _ fun c => (each c).comp fix).symm
    _ ≤ ∫ p, if E ω c p.1 p.2 then 1 else 0 ∂inputs := best
    _ = μ.ex fun x => ν.pr (E ω c x) := (integral_ite_one event).trans (measureReal_prod event)

/-- A circuit computes the signs exactly from the digits, and then the answer from the signs. -/
private theorem easyReal_affineSigns : ∃ K, ∀ (I J Y : Type) [Fintype I] [Fintype J] [Bits Y] (Z : ℕ) (a : J → I → ℝ)
    (b : J → ℝ) (c : (J → Bool) → Y) (out : Y → ℝ), 2 ≤ Z → Fintype.card I ≤ Z → LocalCirc c Z → EasyReal Z out →
      EasyReal (Z ^ K) fun w : I → Numeral (400 * Z) => out (c (affineSigns a b fun i => value (w i))) := by
  apply Exists.intro
  intro I J Y _ _ _ Z a b c out hZ size small answer
  unfold affineSigns dotProduct
  easy [answer.call, localCirc_call small, easyReal_value]

/-- **A solver may read the signs of affine forms** in the instance, whose constant terms `b ω` depend on real coins. It
passes these signs to a random circuit `guess`, and turns the result into an answer by the easy function `out`. -/
theorem pcaSolvable_of_affineSigns : ∃ K : ℕ, ∀ (P n Z : ℕ) (σ : ℝ) (J Y Ω : Type) [Fintype J] [Bits Y]
    [MeasurableSpace Ω] (coins : Random Ω) (a : J → Tensor P n) (b : Ω → J → ℝ) (guess : (J → Bool) → Law Y)
    (out : Y → Fin n → ℝ), 2 ≤ Z → n ≤ Z → n ^ P ≤ Z → Fintype.card J ≤ Z → |σ| ≤ Z → Measurable b →
    RandomCirc Z guess → (∀ i, EasyReal Z (out · i)) →
    (0.96 ≤ (sphere (Fin n)).ex fun x => (gaussian _).ex fun G => coins.ex fun ω =>
      (guess (affineSigns a (b ω) (spiked σ x G))).pr fun y => WellAligned Z x (out y)) →
    PcaSolvable P n σ (Z ^ K) := by
  obtain ⟨K, solvable⟩ := pcaSolvable_of_easy
  obtain ⟨K', small⟩ := easyReal_affineSigns
  apply Exists.intro
  rintro P n Z σ J Y Ω _ _ _ coins a b guess out hZ hn size few ratio hb ⟨C, circuits, guesses⟩ easy often
  simp only [guesses, Law.pr_map] at often
  -- Fix the coins.
  obtain ⟨ω, c, mem, good⟩ := exists_fixed_coins (t := 0.955)
    (fun ω (c : (J → Bool) → Y) x G => WellAligned Z x (out (c (affineSigns a (b ω) (spiked σ x G)))))
    (fun c => measurable_wellAligned _ (by fun_prop) (.fun_comp (g := fun z => out (c z)) .of_discrete (by fun_prop)))
    (lt_of_lt_of_le (by norm_num) often)
  -- Read `400 Z` places of the instance. This loses at most 0.005 of the chance.
  let answer (w : (Fin P → Fin n) → Numeral (400 * Z)) := out (c (affineSigns a (b ω) fun i => value (w i)))
  have loss : (2 + Fintype.card J : ℝ) / (400 * Z : ℕ) ≤ 1 / 200 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by norm_cast; omega)
  have succeeds : 0.95 ≤ successOnDigits σ answer := by
    linarith [le_successOnDigits (W := 400 * Z) (Z := Z) a (b ω) (fun z => out (c z)) (by omega)
      (ratio.trans (Nat.cast_le.2 (by omega))) (by omega) (by omega)]
  have computes (i : Fin n) : EasyReal (400 * Z + Z ^ K') (answer · i) :=
    (small _ J Y Z a _ c _ hZ (by simpa using size) (circuits c mem) (easy i)).mono (by omega)
  refine solvable P n _ _ σ answer (by omega) (by omega) (by omega) computes succeeds _ ?_
  show _ ≤ _
  poly_size

end PlantedClique.Pca.HardNetwork
