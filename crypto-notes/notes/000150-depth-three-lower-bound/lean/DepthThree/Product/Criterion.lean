import DepthThree.UnionBound
import DepthThree.WidthReduction
import Shared.LinearAlgebra.Numerical

/-!
# Nearly orthogonal subfunctions suffice (Section 12.1)

A fixed set cannot be correlated with more than a few nearly orthogonal functions. This takes the place of the moment
computation, and width reduction and the union bound apply unchanged.
-/

noncomputable section

namespace DepthThree

open Filter Finset Real

variable {A ι : Type} [Fintype A] [Fintype ι]

/-- **Step 1,** as in the proof of the Johnson bound. If each function is `ε`-orthogonal to all but a `δ` fraction of
the others, then at most a `δ/ε` fraction have a correlation above `√(2ε)` with a given set. -/
theorem pr_correlated_le {Ω : Type} (μ : Law Ω) {g : Ω → (ι → Bool) → ℝ} (hg : ∀ a x, |g a x| ≤ 1) {ε δ τ : ℝ}
    (hε : 0 < ε) (τ0 : 0 ≤ τ) (hτ : 2 * ε ≤ τ ^ 2)
    (orthogonal : ∀ a', (μ.pr fun a => ε < |(unif (ι → Bool)).ex fun x => g a x * g a' x|) ≤ δ)
    (W : (ι → Bool) → Prop) : (μ.pr fun a => τ < correlation (g a) W) ≤ δ / ε := by
  classical
  let ω (a : Ω) : ℝ :=
    if τ < correlation (g a) W then if 0 ≤ (unif (ι → Bool)).ex fun x => if W x then g a x else 0 then 1 else -1 else 0
  let Ψ (x : ι → Bool) := μ.ex fun a => ω a * g a x
  have size (a) : |ω a| = if τ < correlation (g a) W then 1 else 0 := by dsimp only [ω]; split_ifs <;> simp
  have density : (μ.ex fun a => |ω a|) = μ.pr fun a => τ < correlation (g a) W := by simp only [size, Law.pr_eq]
  have nonneg := μ.pr_nonneg fun a => τ < correlation (g a) W
  generalize (μ.pr fun a => τ < correlation (g a) W) = q at density nonneg ⊢
  have lower : q * τ ≤ (unif (ι → Bool)).ex fun x => if W x then Ψ x else 0 := by
    calc _ ≤ μ.ex fun a => ω a * (unif (ι → Bool)).ex fun x => if W x then g a x else 0 := by
          rw [← density, ← Law.ex_mul_const]
          refine μ.ex_mono fun a => ?_
          rw [size]
          dsimp only [ω]
          have eq := correlation_eq (g a) W
          split_ifs with high sign
          · linarith [abs_of_nonneg sign]
          · linarith [abs_of_neg (not_le.1 sign)]
          · simp
      _ = _ := by
          simp only [← Law.ex_const_mul, μ.ex_comm]
          exact Law.ex_congr _ fun x => by split_ifs <;> simp [Ψ]
  have row (a') : (μ.ex fun a => |ω a| * |(unif (ι → Bool)).ex fun x => g a x * g a' x|) ≤ q * ε + δ := by
    refine le_trans ?_ (add_le_add le_rfl (orthogonal a'))
    rw [← density, ← Law.ex_mul_const, Law.pr_eq, ← Law.ex_add]
    refine μ.ex_mono fun a => ?_
    have one := (unif (ι → Bool)).abs_ex_le_const fun x =>
      (abs_mul _ _).trans_le (mul_le_one₀ (hg a x) (abs_nonneg _) (hg a' x))
    rw [size]
    split_ifs <;> linarith
  have upper : ((unif (ι → Bool)).ex fun x => Ψ x ^ 2) ≤ q * (q * ε + δ) := by
    calc _ = μ.ex fun a' => ω a' * μ.ex fun a => ω a * (unif (ι → Bool)).ex fun x => g a x * g a' x := by
          simp only [← Law.ex_const_mul, μ.ex_comm (unif (ι → Bool))]
          refine Law.ex_congr _ fun x => ?_
          rw [sq, ← Law.ex_mul_const]
          exact μ.ex_congr fun a' => (Law.ex_const_mul _ _ _).symm.trans (μ.ex_congr fun a => by ring)
      _ ≤ μ.ex fun a' => |ω a'| * (q * ε + δ) := μ.ex_mono fun a' => (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
          mul_le_mul_of_nonneg_left ((μ.abs_ex_le _).trans (by simpa only [abs_mul] using row a')) (abs_nonneg _)
      _ = _ := by rw [Law.ex_mul_const, density]
  have cauchySchwarz : (q * τ) ^ 2 ≤ (unif (ι → Bool)).ex fun x => Ψ x ^ 2 :=
    (pow_le_pow_left₀ (mul_nonneg nonneg τ0) lower 2).trans <| (Law.ex_sq_le _ _).trans <|
      Law.ex_mono _ fun x => by split_ifs <;> simp [sq_nonneg]
  rw [le_div_iff₀ hε]
  rcases nonneg.eq_or_lt with rfl | pos
  · exact (zero_mul ε).trans_le ((μ.pr_nonneg _).trans (orthogonal μ.nonempty.some))
  · exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hτ (sq_nonneg q)]) pos

/-- **Definition 12.1.** On every subcube with the free variables `V`, each subfunction `g(a', ·)` is nearly orthogonal
to all but a tiny fraction of the others. -/
def NearlyOrthogonalOn [DecidableEq ι] (g : (A ⊕ ι → Bool) → ℝ) (ε γ : ℝ) (V : Finset ι) : Prop :=
  ∀ x a', ((unif (A → Bool)).pr fun a => (2 : ℝ) ^ (-ε * #V) <
    |(unif (ι → Bool)).ex fun y => g (Sum.elim a (V.piecewise y x)) * g (Sum.elim a' (V.piecewise y x))|) ≤
      (2 : ℝ) ^ (-(#V : ℝ) ^ (1 + γ))

/-- **Definition 12.2.** A random set of about `2d` variables almost certainly contains `d` on which the subfunctions
are nearly orthogonal. -/
structure NearOrthogonality [DecidableEq ι] (g : (A ⊕ ι → Bool) → ℝ) (d : ℕ) (ε γ : ℝ) : Prop where
  bounded : ∀ z, |g z| ≤ 1
  likely : ((randomSubset ι (2 * d / Fintype.card ι)).pr fun P => ¬∃ V ⊆ P, #V = d ∧ NearlyOrthogonalOn g ε γ V) ≤
    (2 : ℝ) ^ (-ε * d)

/-- For fixed `a`, a CNF in `a` and `x` is a CNF in `x`. -/
theorem cnfCorrelation_le_ex_left (k : ℕ) (g : (A ⊕ ι → Bool) → ℝ) :
    cnfCorrelation k g ≤ (unif (A → Bool)).ex fun a => cnfCorrelation k fun x => g (Sum.elim a x) := by
  refine cnfCorrelation_le_ex (φ := Sum.elim) ?_ (fun a => Sum.forall.2 ⟨fun i => .const (a i), .input⟩) g
  simp only [law, unif_fun]
  exact Law.pi_sumElim _

/-- **Theorem 12.3.** A function that satisfies the near-orthogonality condition has an exponentially small correlation
with the CNFs of width `c (m/d) log d`. -/
theorem criterion {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι] (g : (A ⊕ ι → Bool) → ℝ) (k : ℕ), 4 * d ≤ Fintype.card ι →
      NearOrthogonality g d ε γ → k * d ≤ c * Fintype.card ι * logb 2 d → cnfCorrelation k g ≤ (2 : ℝ) ^ (-c * d) := by
  obtain ⟨η, η0, η1, ηε, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η < ε ∧ η * logb 2 (4 * exp 1 / η) < ε / 3 :=
    have : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ < 1 ∧ (n : ℝ)⁻¹ < ε ∧
      (n : ℝ)⁻¹ * logb 2 (4 * exp 1 / (n : ℝ)⁻¹) < ε / 3 := by growth
    ⟨_, this.exists.choose_spec⟩
  obtain ⟨κ, κ0, hκ⟩ := exists_pos_mul_lt (half_pos hγ) (logb 2 (4 * exp 1 / η))
  obtain ⟨c, c0, cκ, cη⟩ : ∃ c, 0 < c ∧ c ≤ κ / 24 ∧ c ≤ η / 2 :=
    ⟨_, lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have large : ∀ᶠ d : ℕ in atTop, (0 : ℝ) < d ∧ 2 * (2 : ℝ) ^ (-ε * d) ≤ ((2 : ℝ) ^ (-(ε / 3) * d)) ^ 2 ∧
      (2 : ℝ) ^ (d : ℝ) ^ (1 + γ / 2) * ((2 : ℝ) ^ (-(d : ℝ) ^ (1 + γ)) / (2 : ℝ) ^ (-ε * d)) ≤ (2 : ℝ) ^ (-η * d) ∧
      (2 : ℝ) ^ (-ε * d) ≤ (2 : ℝ) ^ (-η * d) ∧ 8 * (2 : ℝ) ^ (-η * d) ≤ (2 : ℝ) ^ (-c * d) := by
    clear hη hκ
    growth
  refine ⟨c, c0, ?_⟩
  filter_upwards [large, union_bound η0 η1 κ0 ((mul_comm _ _).trans_lt hκ) hη]
    with d ⟨d0, threshold, failure, rare, total⟩ union A ι _ _ _ g k room near hk
  -- Steps 1 and 2: on a subcube that leaves a good set `V` free, narrow CNFs are uncorrelated with most subfunctions.
  have narrow (P : Finset ι) (good : ¬¬∃ V ⊆ P, #V = d ∧ NearlyOrthogonalOn g ε γ V) (x) :
      ((unif (A → Bool)).ex fun a => cnfCorrelation ⌊κ * logb 2 d⌋₊ fun y => g (Sum.elim a (P.piecewise y x))) ≤
        3 * (2 : ℝ) ^ (-η * d) := by
    obtain ⟨V, sub, rfl, orthogonal⟩ := not_not.1 good
    have inj : Function.Injective (Subtype.val : V → ι) := Subtype.val_injective
    refine (Law.ex_mono _ fun a => cnfCorrelation_le_ex_extend inj _).trans ?_
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun y => ?_
    let G (a : A → Bool) (z : V → Bool) := g (Sum.elim a (P.piecewise (Function.extend Subtype.val z y) x))
    have nested (z : ι → Bool) :
        P.piecewise (Function.extend Subtype.val (fun v : V => z v) y) x = V.piecewise z (P.piecewise y x) := by
      funext i
      by_cases h : i ∈ V
      · simp only [piecewise, ite_eq_left h, ite_eq_left (sub h), inj.extend_apply _ _ ⟨i, h⟩]
      · simp only [piecewise, ite_eq_right h, Function.extend_apply' _ _ _ fun ⟨(v : V), (eq : v.1 = i)⟩ => h (eq ▸ v.2)]
    have unlikely := union V _ (unif (A → Bool)) G _ (Fintype.card_coe V) (fun _ _ => near.bounded _) <|
      pr_correlated_le _ (δ := (2 : ℝ) ^ (-(#V : ℝ) ^ (1 + γ))) (fun _ _ => near.bounded _) (rpow_pos_of_pos two_pos _)
        (rpow_nonneg zero_le_two _) threshold fun a' => by
          simpa only [← ex_unif_comp (law_restrict inj), G, nested] using orthogonal (P.piecewise y x) a'
    exact (Law.ex_le_add_pr _ (c := 2 * (2 : ℝ) ^ (-η * #V)) (mul_nonneg zero_le_two (rpow_nonneg zero_le_two _))
      (fun a => cnfCorrelation_le_one (g := G a) fun _ => near.bounded _) fun _ => not_lt.1).trans (by linarith)
  -- Step 3: the random restriction.
  have room : (4 * d : ℝ) ≤ Fintype.card ι := by exact_mod_cast room
  have likely := near.likely
  generalize (Fintype.card ι : ℝ) = m at room hk likely
  have m0 : 0 < m := by linarith
  have half : 2 * d / m ≤ 1 / 2 := (div_le_iff₀ m0).2 (by linarith)
  have hj : 2 * exp 1 * k * (2 * d / m / (1 - 2 * d / m)) ≤ κ * logb 2 d := by
    have log0 := logb_two_natCast_nonneg d
    have kp : k * (2 * d / m) ≤ 2 * c * logb 2 d := by rw [← mul_div_assoc, div_le_iff₀ m0]; linarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul (by numerical : exp 1 ≤ 3) kp (by positivity) (by norm_num),
      mul_le_mul_of_nonneg_right cκ log0, mul_le_mul_of_nonneg_left half (mul_nonneg κ0.le log0)]
  exact (cnfCorrelation_le_ex_left k g).trans <| (cnfCorrelation_le_of_narrow (by positivity) (by linarith)
    (hj.trans (Nat.lt_floor_add_one _).le) _ (g := fun a x => g (Sum.elim a x)) (fun _ _ => near.bounded _)
    (by positivity) narrow).trans (by linarith)

end DepthThree
