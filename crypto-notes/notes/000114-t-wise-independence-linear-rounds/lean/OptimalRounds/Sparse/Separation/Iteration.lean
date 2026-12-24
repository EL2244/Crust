import OptimalRounds.General.NormToPointwise
import OptimalRounds.Sparse.Separation.GenericTuples

/-!
# Following most of the distribution, and meeting in the middle

A lower bound on `Pr[E x = y]` may ignore a few unlucky keys. So we follow a function that lies below the distribution
of the states and has nearly all of its mass. We do this forward from the inputs and backward from the outputs. Once
both functions are close to uniform, they meet with nearly the uniform probability.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open Real (exp)
open scoped RealInnerProductSpace

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t d h r r₀ : ℕ} {R : Perm (State Pos b)} {x y : Tuple Pos b t}
  {δ δ' μ L G : ℝ}

/-- `f` is at most `exp δ` times as long as the uniform distribution. So it misses at most `2 δ` nats of entropy. -/
def MissesAtMost (δ : ℝ) (f : TupleSpace (State Pos b) t) : Prop := ‖f‖ * √(Fintype.card (Tuple Pos b t)) ≤ exp δ

/-- A step of stage `h` lowers the missing entropy by `G`, until it is down to `L`. -/
def StepGains (R : Perm (State Pos b)) (t d h : ℕ) (L G : ℝ) : Prop :=
  ∀ (f : TupleSpace (State Pos b) t) (δ : ℝ), (∀ x, 0 ≤ f x) → ∑ x, f x ≤ 1 → MissesAtMost δ f →
    MissesAtMost (max L (δ - G)) (step R d h f)

/-- After `r₀` or more rounds, distinct inputs give generic outputs, except with probability `μ`. -/
def MostlyGeneric (R : Perm (State Pos b)) (t d r₀ : ℕ) (μ : ℝ) : Prop :=
  ∀ x : Tuple Pos b t, Injective x → ∀ r ≥ r₀, ((iterated R r).pr fun e => ¬Generic d (e ∘ x)) ≤ μ

/-- The distribution of the states `r` rounds after `x` misses at most `δ`, once a mass `r μ` is discarded. -/
def Reaches (R : Perm (State Pos b)) (x : Tuple Pos b t) (μ : ℝ) (r : ℕ) (δ : ℝ) : Prop :=
  ∃ f : TupleSpace (State Pos b) t,
    (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ cipherOp t R r (pointMass x) y) ∧ 1 - r * μ ≤ ∑ y, f y ∧ MissesAtMost δ f

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) n

theorem cipherOp_nonneg {f : TupleSpace (State Pos b) t} (nonneg : ∀ x, 0 ≤ f x) (y : Tuple Pos b t) :
    0 ≤ cipherOp t R r f y := by
  simpa using cipherOp_mono R r (f := 0) nonneg y

theorem sum_le_one_of_le {f : TupleSpace (State Pos b) t} (below : ∀ y, f y ≤ cipherOp t R r (pointMass x) y) :
    ∑ y, f y ≤ 1 :=
  (sum_le_sum fun y _ => below y).trans_eq (by rw [sum_cipherOp, sum_pointMass])

theorem Reaches.mono (h : Reaches R x μ r δ) (le : δ ≤ δ') : Reaches R x μ r δ' :=
  let ⟨f, nonneg, below, mass, misses⟩ := h
  ⟨f, nonneg, below, mass, le_trans misses (Real.exp_le_exp.2 le)⟩

/-- At the start, all of the entropy may be missing. -/
theorem reaches_start (hμ : 0 ≤ μ) : Reaches R x μ r (b * Fintype.card Pos * t : ℕ) := by
  refine ⟨_, cipherOp_nonneg fun y => ?_, fun _ => le_rfl, ?_, le_trans ?_ (two_pow_le_exp _)⟩
  · rw [pointMass_apply]
    split_ifs <;> norm_num
  · rw [sum_cipherOp, sum_pointMass]
    exact sub_le_self _ (by positivity)
  · have card : (Fintype.card (Tuple Pos b t) : ℝ) = 2 ^ (b * Fintype.card Pos * t) := by simp [pow_mul]
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) ((norm_cipherOp_le R r _).trans_eq (norm_pointMass x))).trans ?_
    rw [card, Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

/-- A step gains entropy, and discards only the mass of the tuples that are not generic. -/
theorem Reaches.next (reaches : Reaches R x μ r δ) (gains : StepGains R t d h L G) (generic : MostlyGeneric R t d r₀ μ)
    (hx : Injective x) (hμ : 0 ≤ μ) (late : r₀ ≤ r) : Reaches R x μ (r + (2 * h + 3)) (max L (δ - G)) := by
  classical
  obtain ⟨f, nonneg, below, mass, misses⟩ := reaches
  have nonneg' := cipherOp_nonneg (R := R) (r := h) nonneg
  have below' := cipherOp_mono R h below
  rw [← cipherOp_add] at below'
  have between (y) : 0 ≤ restrict (Generic d) (cipherOp t R h f) y ∧
      restrict (Generic d) (cipherOp t R h f) y ≤ cipherOp t R h f y := by
    by_cases hy : Generic d y <;> simp [restrict_apply, hy, nonneg']
  refine ⟨step R d h f, cipherOp_nonneg fun y => (between y).1, ?_, ?_,
    gains f δ nonneg (sum_le_one_of_le below) misses⟩
  · rw [show r + (2 * h + 3) = r + h + (h + 3) by omega, cipherOp_add R (r + h)]
    exact cipherOp_mono R (h + 3) fun y => (between y).2.trans (below' y)
  · have lost := generic x hx (r + h) (by omega)
    rw [← Law.pr_map _ (· ∘ x) fun y => ¬Generic d y, Law.pr_eq_sum, sum_filter] at lost
    simp only [← sends_eq_mass, sends_iterated] at lost
    have kept : ∑ y, cipherOp t R h f y ≤ ∑ y, restrict (Generic d) (cipherOp t R h f) y + μ := by
      refine le_trans ?_ (add_le_add le_rfl lost)
      rw [← sum_add_distrib]
      exact sum_le_sum fun y _ => by by_cases hy : Generic d y <;> simp [restrict_apply, hy, below']
    rw [sum_cipherOp] at kept
    rw [step, sum_cipherOp]
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hμ]

/-- **The two halves meet.** The rounds between them, of norm `c`, remove the entropy that is still missing. -/
theorem Reaches.meet {r' middle : ℕ} {c : ℝ} (forward : Reaches R x μ r δ) (backward : Reaches R⁻¹ y μ r' δ)
    (shrinks : ShrinksBias (iterated R middle) t c) (hc : 0 ≤ c) (hx : Injective x) (hy : Injective y) :
    (1 - ((r + r') * μ + c * exp δ ^ 2)) * p₀ (State Pos b) t ≤ sends (iterated R (r + middle + r')) x y := by
  obtain ⟨f, f_nonneg, f_below, f_mass, f_misses⟩ := forward
  obtain ⟨g, g_nonneg, g_below, g_mass, g_misses⟩ := backward
  have few := le_card_of_injective hx
  have f_distinct (z) (hz : ¬Injective z) : f z = 0 :=
    le_antisymm ((f_below z).trans_eq (cipherOp_distinct _ _ (pointMass_distinct hx) z hz)) (f_nonneg z)
  have g_distinct (z) (hz : ¬Injective z) : g z = 0 :=
    le_antisymm ((g_below z).trans_eq (cipherOp_distinct _ _ (pointMass_distinct hy) z hz)) (g_nonneg z)
  have below : ⟪g, cipherOp t R middle f⟫ ≤ sends (iterated R (r + middle + r')) x y := by
    rw [sends_iterated, ← inner_pointMass y, real_inner_comm _ (pointMass y), cipherOp_add, cipherOp_add,
      inner_cipherOp, inner_eq_sum, inner_eq_sum]
    exact sum_le_sum fun z _ => (mul_le_mul (g_below z) (cipherOp_mono R middle f_below z) (cipherOp_nonneg f_nonneg z)
      ((g_nonneg z).trans (g_below z))).trans_eq (mul_comm _ _)
  have split : ⟪g, cipherOp t R middle (bias f)⟫ =
      ⟪g, cipherOp t R middle f⟫ - (∑ z, f z) * ((∑ z, g z) * p₀ (State Pos b) t) := by
    rw [bias, map_sub, map_smul, cipherOp_uniformTuple, inner_sub_right, real_inner_smul_right,
      inner_uniformTuple g_distinct]
  have lengths : ‖g‖ * ‖f‖ ≤ exp δ ^ 2 * p₀ (State Pos b) t := by
    have both := mul_le_mul g_misses f_misses (by positivity) (Real.exp_pos δ).le
    rw [mul_mul_mul_comm, Real.mul_self_sqrt card_tuple_pos.le, ← le_div_iff₀ card_tuple_pos, ← sq, ← mul_one_div,
      Fintype.card_fun (α := Fin t), Fintype.card_fin, Nat.cast_pow] at both
    exact both.trans (mul_le_mul_of_nonneg_left (inv_pow_le_p₀ few) (sq_nonneg _))
  have error : |⟪g, cipherOp t R middle (bias f)⟫| ≤ ‖g‖ * (c * ‖f‖) :=
    (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
      (((shrinksBias_iterated_iff R middle).1 shrinks _ (bias_mem few f_distinct)).trans
        (mul_le_mul_of_nonneg_left (norm_bias_le few f_distinct) hc)) (norm_nonneg g)
  have masses : 1 - (r + r') * μ ≤ (∑ z, f z) * ∑ z, g z := by
    linarith [mul_nonneg (sub_nonneg.2 (sum_le_one_of_le f_below)) (sub_nonneg.2 (sum_le_one_of_le g_below))]
  linarith [(abs_le.1 error).1, mul_le_mul_of_nonneg_left lengths hc,
    mul_le_mul_of_nonneg_right masses (p₀_nonneg (V := State Pos b) (t := t))]

end OptimalRounds.Sparse
