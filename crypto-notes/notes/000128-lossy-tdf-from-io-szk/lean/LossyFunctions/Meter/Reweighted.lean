import LossyFunctions.Meter.Mixture
import LossyFunctions.Meter.Loops
import LossyFunctions.Meter.Thinning

/-!
# Giving every value a random weight

Each possible output `y` has a number of buses, whose times of arrival come from a pseudorandom function of `y`. The
wait for the first is the weight of `y`, and the sampler keeps `y` with that probability.

The point of the weights is `IsWeighting.move`: a value of any probability can be traded for one whose probability is a
round number, and the error is as small as that of a swap.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

/-- The weight that `j` buses with the times `ρ` give. -/
def weight {m : ℕ} (j : ℕ) (ρ : Fin m → Str m) : ℝ := wait j ρ / 2 ^ m

/-- **Definition 9.6.** The mean of the test `G` over the weighted versions of `μ`. The factor 1/4 leaves room for the
hybrids. -/
def weighted {Y : Type} {k m : ℕ} (G : (Y → ℝ) → ℝ) (buses : Y → ℕ) (f : Str k → Y → Fin m → Str m) (μ : Y → ℝ) : ℝ :=
  (unif (Str k)).ex fun key => G fun y => μ y * weight (buses y) (f key y) / 4

/-- The same, when the probability `p` is added at the value `a` after the weights are applied. -/
def weightedWith {Y : Type} [DecidableEq Y] {k m : ℕ} (G : (Y → ℝ) → ℝ) (buses : Y → ℕ) (f : Str k → Y → Fin m → Str m)
    (μ : Y → ℝ) (a : Y) (p : ℝ) : ℝ :=
  (unif (Str k)).ex fun key => G fun y => (μ y * weight (buses y) (f key y) + (if y = a then 1 else 0) * p) / 4

variable [Regime] [Attackers] {u w ℓ n m : Scale} {γ : Index → ℝ} {Y : Index → Type} [∀ i, Bits (Y i)]
  [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {G : ∀ i, (Y i → ℝ) → ℝ} {buses : ∀ i, Y i → ℕ} {k : Index → ℕ}
  {f : ∀ i, Str (k i) → Y i → Fin (m i) → Str (m i)} {μ ν : ∀ i, Y i → ℝ}

/-- The ingredients of the third layer. -/
structure IsWeighting (u ℓ n m : Scale) (γ : Index → ℝ) (G : ∀ i, (Y i → ℝ) → ℝ) (buses : ∀ i, Y i → ℕ)
    (f : ∀ i, Str (k i) → Y i → Fin (m i) → Str (m i)) : Prop where
  nm : n ≪ m
  test : IsSamplerTest u ℓ n m γ G
  buses_small : SmallNat m buses
  buses_le : ∀ i y, buses i y ≤ m i
  prf : IsPRF n m f

namespace IsWeighting
variable [∀ i, Data (Y i)] (W : IsWeighting u ℓ n m γ G buses f)
include W

/-- A sampler can apply the weights without knowing any probability. -/
theorem samples {K : Index → Type} [∀ i, Bits (K i)] {μ : ∀ i, K i → Y i → ℝ} (hμ : Samples m μ)
    (g : ∀ i, K i → Y i → Fin (m i) → Str (m i)) (hg : Small₂ m g) :
    Samples m fun i a y => μ i a y * weight (buses i y) (g i a y) :=
  hμ.thin (P := m) (fun i a y => wait (buses i y) (g i a y)) (by small [W.buses_small]) (by small)
    (.of_forall fun _ _ _ => wait_le _ _)

theorem sampled (hμ : Sampled m μ) (key : ∀ i, Str (k i)) :
    Sampled m fun i y => μ i y * weight (buses i y) (f i (key i) y) :=
  W.samples hμ (fun i _ => f i (key i)) (by small [W.prf.isSmall])

theorem estimable {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)] {μ : ∀ i, K i → Y i → ℝ} (hμ : Samples m μ) :
    Estimable m fun i a => weighted (G i) (buses i) (f i) (μ i a) :=
  have := hμ.short
  have := W.prf.isSmall
  Estimable.average (φ := fun i a key => G i fun y => μ i a y * weight (buses i y) (f i key y) / 4) (W.test.estimable
    (W.samples (hμ.comp (fun i (p : K i × Str (k i)) => p.1) (by small)) (fun i p => f i p.2) (by small)).div_four)

theorem mixture [HasGenerator] (uw : u ≪ w) (wn : w ≤ n) (hμ : Sampled m μ) (hν : Sampled m ν) :
    (fun i => weighted (G i) (buses i) (f i) fun y => μ i y + ν i y / (2 ^ w i) ^ 2) ~[u]
      fun i => weighted (G i) (buses i) (f i) (μ i) :=
  .ex _ fun key => (W.test.mixture uw wn W.nm (W.sampled hμ key) (W.sampled hν key)).congr
    (fun i => congrArg _ (funext fun y => by ring)) fun _ => rfl

/-- The weighted sampler, with any given probability added at the value `a`. -/
theorem sampled_add (hμ : Sampled m μ) (key : ∀ i, Str (k i)) (a : ∀ i, Y i) {R x : Index → ℕ} (hR : Poly m R)
    (le : ∀* i, x i ≤ 2 ^ R i * 2 ^ m i) :
    Sampled m fun i y =>
      (μ i y * weight (buses i y) (f i (key i) y) + (if y = a i then 1 else 0) * (x i / 2 ^ (R i + m i))) / 4 :=
  Samples.add_div_four (W.sampled hμ key)
    (Samples.scale (P := fun i => R i + m i) (Samples.point hμ.short.right a) x (by small)
    (by simpa only [pow_add] using le))

/-- The test does not notice if the buses of one value `b` are drawn afresh. -/
theorem fresh_buses (hμ : Sampled m μ) (b : ∀ i, Y i) {R N : Index → ℕ} (hR : Poly m R)
    (h : ∀* i, μ i (b i) = 0 ∧ N i ≤ 2 ^ R i) :
    (fun i => weighted (G i) (buses i) (f i) (update (μ i) (b i) (N i / 2 ^ R i))) ~[n]
      fun i => (unif (Str (k i))).ex fun key => (unif (Fin (m i) → Str (m i))).ex fun ρ =>
        G i fun y => update (μ i) (b i) (N i / 2 ^ R i) y * weight (buses i y) (update (f i key) (b i) ρ y) / 4 := by
  have alone := Samples.scale (Samples.point hμ.short.right b) N hR (h.mono fun _ h => h.2)
  refine W.prf.resample (fun i g => G i fun y => update (μ i) (b i) (N i / 2 ^ R i) y * weight (buses i y) (g y) / 4)
    (fun g hg => W.test.estimable ?_) b
  have both := (W.samples (hμ.keyed hg.dom.left) g hg).add_div_four (W.samples (Samples.keyed alone hg.dom.left) g hg)
  exact both.congr' (h.mono fun i h _ y => by by_cases e : y = b i <;> simp [e, h.1])

/-- As far as the test can tell, a value `b` has a truly random weight and any unused name `a`. -/
theorem one_value (hμ : Sampled m μ) (a b : ∀ i, Y i) {R N : Index → ℕ} (hR : Poly m R)
    (h : ∀* i, μ i (a i) = 0 ∧ μ i (b i) = 0 ∧ N i ≤ 2 ^ R i) :
    (fun i => weighted (G i) (buses i) (f i) (update (μ i) (b i) (N i / 2 ^ R i))) ~[n]
      fun i => (firstBus (2 ^ m i) (buses i (b i))).ex fun x =>
        weightedWith (G i) (buses i) (f i) (μ i) (a i) ((N i * x : ℕ) / 2 ^ (R i + m i)) := by
  have order (i) (φ : ℕ → Str (k i) → ℝ) : ((firstBus (2 ^ m i) (buses i (b i))).ex fun x => (unif _).ex (φ x)) =
      (unif _).ex fun key => (unif (Fin (m i) → Str (m i))).ex fun ρ => φ (wait (buses i (b i)) ρ) key := by
    rw [← ex_wait (W.buses_le i (b i))]
    exact Law.ex_comm ..
  simp only [weightedWith, order]
  refine (W.fresh_buses hμ b hR (h.mono fun _ h => h.2)).trans (.ex _ fun key => .ex _ fun ρ => ?_)
  have renamed := W.test.swap (W.sampled_add hμ key a (x := fun i => N i * wait (buses i (b i)) (ρ i)) hR
    (h.mono fun _ h => Nat.mul_le_mul h.2.2 (wait_le _ _))) a b
  refine .trans (.of_eventuallyEq (h.mono fun i h => congrArg (G i) (funext fun y => ?_))) renamed
  by_cases eb : y = b i
  · simp [eb, h.1, weight, pow_add, div_mul_div_comm]
  by_cases ea : y = a i
  · subst ea
    simp [eb, Ne.symm eb, h.1, h.2.1]
  · simp [Equiv.swap_apply_of_ne_of_ne ea eb, ea, eb]

/-- **One step of the sort** (Lemma 9.8). A value with `N` preimages is traded for an unused label with `a` preimages
and `j` buses. Here `a` is any number between `N / 4` and `N`, and only the distribution of `j` depends on the exact
value of `N`. -/
theorem move (hμ : Sampled m μ) (y : ∀ i, Y i) (label : ∀ i, ℕ → Y i) {R N a : Index → ℕ} (hR : Poly n R)
    (hy : ∀* i, buses i (y i) = m i ∧ μ i (y i) = 0)
    (hlabel : ∀* i, ∀ j ≤ m i, buses i (label i j) = j ∧ μ i (label i j) = 0)
    (hN : ∀* i, N i ≤ 2 ^ R i) (ha : ∀* i, a i ≤ N i ∧ N i ≤ 4 * a i) :
    (fun i => weighted (G i) (buses i) (f i) (update (μ i) (y i) (N i / 2 ^ R i))) ~[n]
      fun i => (binomial (m i) (a i / N i)).ex fun j =>
        weighted (G i) (buses i) (f i) (update (μ i) (label i j) (a i / 2 ^ R i)) := by
  have hR' := hR.mono W.nm.le
  obtain ⟨B, hB, bound⟩ := W.test.bounded
  -- The reading, as a function of the weighted probability of the one value.
  let h (i) (x : ℕ) := weightedWith (G i) (buses i) (f i) (μ i) (y i) (x / 2 ^ (R i + m i))
  have slowly (x x' : Index → ℕ) (hx : ∀* i, x i ≤ x' i ∧ x' i ≤ x i + N i ∧ x' i ≤ N i * 2 ^ m i) :
      (fun i => h i (x i)) ~[n] fun i => h i (x' i) := by
    have le : ∀* i, x' i ≤ 2 ^ R i * 2 ^ m i := (hx.and hN).mono fun _ h => h.1.2.2.trans (Nat.mul_le_mul_right _ h.2)
    refine .ex _ fun key => W.test.slowly (Samples.point hμ.short.right y)
      (W.sampled_add hμ key y hR' ((hx.and le).mono fun _ h => h.1.1.trans h.2)) (W.sampled_add hμ key y hR' le)
      (.of_le_inv_two_pow W.nm (.const 1) ((hx.and hN).mono fun i h => ?_))
    have gap : (x' i : ℝ) ≤ x i + 2 ^ R i := by exact_mod_cast (by omega : x' i ≤ x i + 2 ^ R i)
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 h.1.1)) (by positivity)),
      pow_add, ← div_div, Nat.cast_one]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
  calc _ ~[n] fun i => (firstBus (2 ^ m i) (m i)).ex fun x => h i (N i * x) :=
      (W.one_value hμ y y hR' ((hy.and hN).mono fun _ h => ⟨h.1.2, h.1.2, h.2⟩)).trans
        (.of_eventuallyEq (hy.mono fun i hy => by rw [hy.1]))
    _ ~[n] fun i => (binomial (m i) (a i / N i)).ex fun j => (firstBus (2 ^ m i) j).ex fun x => h i (a i * x) :=
      thinning W.nm h hB (bound.mono fun _ bound _ => Law.abs_ex_le_const _ fun _ => bound _) ha slowly
    _ ~[n] _ := .ex_support _ fun j hj => by
      have hl := hlabel.mono fun i h => h (j i) (le_of_mem_support_binomial (hj i))
      refine ((W.one_value hμ y (fun i => label i (j i)) hR' ?_).trans
        (.of_eventuallyEq (hl.mono fun i hl => by rw [hl.1]))).symm
      filter_upwards [hy, hl, hN, ha] with i hy hl hN ha
      exact ⟨hy.2, hl.2, ha.1.trans hN⟩

end IsWeighting

end LossyFunctions.Meter
