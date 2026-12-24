import PlantedClique.TensorPca.OneRun.Weight
import PlantedClique.TensorPca.OneRun.Parity
import PlantedClique.TensorPca.OneRun.Tilt

/-!
# How to find a correlation with Alice's sign

Correctness (Section 14.7) and security (Section 14.8) both ask how well some function `f` of the outcomes of a run is
correlated with Alice's sign `a`. They answer in the same way, and the folder `OneRun` has what they share.

Fix Bob's signal. At each node he reads only one part of Alice's first message. We call this part, together with the two
directions and all later messages, the *core* of the node. In a *null run*, her first message is pure noise. Her signal
changes the law of the cores only slightly, by a likelihood ratio that we call the *weight*. So the mean of `f` over a
real run is a weighted mean over a null run.

Now approximate what is averaged there by a polynomial in Alice's strength. Multiplying by `a` and averaging over her
signs and her filter leaves a single term, which is linear at every node. This is `aliceCorrelation_near` below, and
`runMean_near` averages the result over Bob's signal. The files are best read in this order.

| File | What it shows |
|-|-|
| `Sizes` | The sizes and strengths, as powers of `n`. |
| `NullRun` | The law of a core in a null run, which depends on neither signal. |
| `RealRun` | In a real run the cores have a weight, and the rest of Alice's message has a spike. |
| `Weight` | The weight is nearly a polynomial in Alice's strength (Lemma 14.12). |
| `Parity` | Of such a polynomial, parity and the filter leave one term, with the factor `ω`. |
| `Tilt` | Bob's reply passes on what he has read, with the factor `θ` (Lemma 14.8(d)). |

The paper's `m`, `M ^ (1/4)` and `√M` are `side k n`, `threshold (side k n)` and `sqrtM k n`. Its `ω` and `θ` are
`aliceGain k n` and `bobGain k n`. In the code the letter `ω` is a random sample, usually of the cores, and `σ` lists
the signs at the nodes. The paper ignores exceptional events. We bound all errors on average, and `μ.MeanLE f B` says
that `E |f| ≤ B`.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Matrix MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {k n : ℕ} (H : Network k) {f : Outcomes k n → ℝ} {ε : ℝ}

/-! ## Fixing Bob's signal -/

/-- The correlation of `f` with Alice's sign, given Bob's signal `ψ`. -/
def aliceCorrelation (ψ : Tensors k n) (f : Outcomes k n → ℝ) : ℝ :=
  filteredMean n fun r σ => (signal H (side k n)).ex fun φ =>
    (Random.pi fun u => conversation n (turnCount k) (bobStrength k n / 3) ((r * sgn (σ u)) • φ u) (ψ u)).ex f

@[fun_prop] theorem measurable_aliceCorrelation {ψ : Ω → Tensors k n} (hψ : Measurable ψ) (hf : Measurable f) :
    Measurable fun ω => aliceCorrelation H (ψ ω) f := by
  unfold aliceCorrelation filteredMean oddMean; fun_prop

/-- The mean of a function of Bob's sign and his signal. -/
def bobMean (Φ : ℝ → Tensors k n → ℝ) : ℝ :=
  (unif (Fin k → Bool)).ex fun σ => (signal H _).ex fun ψ => Φ (∏ u, sgn (σ u)) fun u => sgn (σ u) • ψ u

theorem bobMean_const (c : ℝ) : (bobMean H fun _ (_ : Tensors k n) => c) = c := by
  simp only [bobMean, Random.ex_const, Law.ex_const]

theorem bobMean_const_mul (c : ℝ) (Φ : ℝ → Tensors k n → ℝ) : (bobMean H fun b ψ => c * Φ b ψ) = c * bobMean H Φ := by
  simp only [bobMean, Random.ex_const_mul, Law.ex_const_mul]

/-- Bob can draw his sign and his signal before anything else happens. The factor `g b` will be `b` for correctness, and
1 for security. -/
theorem runMean_eq (hf : Measurable f) (bounded : ∀ o, |f o| ≤ 1) (g : ℝ → ℝ) :
    (runMean H n fun o a b => g b * (a * f o)) = bobMean H fun b ψ => g b * aliceCorrelation H ψ f := by
  have signs_first : (runMean H n fun o a b => g b * (a * f o))
      = (unif _).ex fun σ' => g (∏ u, sgn (σ' u)) * filteredMean n fun r σ => (exchange H n r σ σ').ex f := by
    refine ((Law.ex_congr _ fun _ => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)).trans ?_
    simp only [Random.ex_const_mul, mul_assoc (sgn _), Law.ex_const_mul, filteredMean, oddMean]
  have signal_first (σ') : (filteredMean n fun r σ => (exchange H n r σ σ').ex f)
      = (signal H _).ex fun ψ => aliceCorrelation H (fun u => sgn (σ' u) • ψ u) f := by
    simp only [aliceCorrelation]
    rw [← filteredMean_ex fun r σ => .of_bounded (by fun_prop) fun _ =>
      Random.abs_ex_le_const _ fun _ => Random.abs_ex_le_const _ bounded]
    refine congrArg _ (funext₂ fun r σ => ?_)
    rw [exchange, Random.bind_comm _ _, Random.ex_bind_of_bounded _ bounded]
    exact Random.ex_congr _ fun ψ => Random.ex_bind_of_bounded _ bounded
  simp only [signs_first, signal_first, bobMean, Random.ex_const_mul]

/-- So an estimate that holds for each of Bob's signals can be averaged to one for the whole run. -/
theorem runMean_near [NeZero n] (hf : Measurable f) (bounded : ∀ o, |f o| ≤ 1) (g : ℝ → ℝ) {Φ : ℝ → Tensors k n → ℝ}
    (near : ∀ b ψ, IsSignal H b ψ → |g b * aliceCorrelation H ψ f - Φ b ψ| ≤ ε)
    (hΦ : ∀ b, Measurable (Φ b) := by fun_prop) : |(runMean H n fun o a b => g b * (a * f o)) - bobMean H Φ| ≤ ε := by
  rw [runMean_eq H hf bounded]
  refine Law.abs_ex_sub_le_const _ fun σ => Random.MeanLE.abs_ex_sub_le ?_
  have := hΦ (∏ u, sgn (σ u))
  exact .map (.of_bounded ((ae_edges H).mono fun y unit => near _ _ ⟨σ, y, unit, rfl, rfl⟩))

/-! ## Passing to a null run -/

/-- Alice's spikes `± √M c φᵀ` at all nodes, made from her directions and her signal in the null run `p`. -/
abbrev aliceSpikes (σ : Fin k → Bool) (p : Cores k n × Tensors k n) := spikes σ (sqrtM k n) (fun u => (p.1 u).c) p.2

/-- The weight of the null run `p`, times the mean of `f` over the part of Alice's first messages that Bob does not
read. This is the paper's `W Φ`. -/
def weighted (ψ : Tensors k n) (f : Outcomes k n → ℝ) (r : ℝ) (σ : Fin k → Bool) (p : Cores k n × Tensors k n) : ℝ :=
  runWeight ψ r σ p * (gaussian _).ex fun G => f (outcomes p.1 ψ (r • aliceSpikes σ p + G))

variable {H} [NeZero n] {b : ℝ} {ψ : Tensors k n} (hf : Measurable f) (bounded : ∀ o, |f o| ≤ 1)
include hf bounded

theorem integrable_weighted (r : ℝ) (σ : Fin k → Bool) : Integrable (weighted ψ f r σ) (nullRun H n).toMeasure :=
  (meanLE_runWeight ψ r σ).integrable.mul_bounded (by fun_prop) fun _ => Random.abs_ex_le_const _ fun _ => bounded _

variable [NeZero k] (bob : IsSignal H b ψ)
include bob

/-- The correlation with Alice's sign, as a mean over a null run. -/
theorem aliceCorrelation_eq :
    aliceCorrelation H ψ f = (nullRun H n).ex fun p => filteredMean n (weighted ψ f · · p) := by
  rw [← filteredMean_ex (integrable_weighted hf bounded)]
  refine congrArg (filteredMean n) (funext₂ fun r σ => ?_)
  rw [nullRun, Random.ex_prod_symm (integrable_weighted hf bounded r σ)]
  refine Random.ex_congr _ fun φ => ?_
  rw [ex_conversations (g := overlaps σ φ ψ) bob.unit φ r σ (fun u => by rw [sqrt_rows]; rfl) hf bounded, sqrt_rows]
  rfl

/-- To find this correlation, approximate `weighted` by some polynomial `P` in Alice's strength, and average the one
term that parity and the filter leave of `P`. -/
theorem aliceCorrelation_near {P : ℝ → (Fin k → Bool) → Cores k n × Tensors k n → ℝ}
    {term : Cores k n × Tensors k n → ℝ}
    (close : ∀ r, Weak n r → ∀ σ, (nullRun H n).MeanLE (fun p => weighted ψ f r σ p - P r σ p) ε)
    (left : ∀ p, filteredMean n (P · · p) = aliceGain k n * term p) :
    Integrable term (nullRun H n).toMeasure ∧ |aliceCorrelation H ψ f - aliceGain k n * (nullRun H n).ex term| ≤ ε := by
  have small : (nullRun H n).MeanLE (fun p => filteredMean n (weighted ψ f · · p) - aliceGain k n * term p) ε := by
    simpa only [filteredMean_sub, left] using meanLE_filteredMean close
  constructor
  · have whole := integrable_filteredMean (n := n) (integrable_weighted (H := H) (ψ := ψ) hf bounded)
    exact ((whole.sub small.integrable).const_mul (aliceGain k n)⁻¹).congr_fun (by simp [(aliceGain_pos k n).ne'])
  · rw [aliceCorrelation_eq hf bounded bob, ← Random.ex_const_mul]
    exact small.abs_ex_sub_le

end PlantedClique.Pca
