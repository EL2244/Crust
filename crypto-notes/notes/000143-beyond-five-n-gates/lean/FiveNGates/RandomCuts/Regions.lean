import Bisection.Transfer.Trade
import FiveNGates.Background.FiniteLaw
import FiveNGates.Background.Finner
import Shared.Probability.Concentration.SubGaussian

/-!
# Random regions, and why the luck evens out

Each vertex of a graph draws a uniform variable, and these variables decide which vertices each party holds. If every
variable affects few vertices, then a sum of local terms is about as concentrated as if the terms were independent.
-/

noncomputable section

namespace FiveNGates

open Finset MeasureTheory Real
open Bisection (uniform uniforms)

/-- Two random sets of vertices, made from one uniform variable at each vertex. Each variable affects at most `k`
vertices. -/
structure RandomRegions (V : Type) [Fintype V] (k : ℝ) where
  /-- The region of each party, given the variables. -/
  region : (V → ℝ) → Bool → Set V
  measurable : ∀ ς v, Measurable fun U => v ∈ region U ς
  /-- The variables that decide about a vertex. -/
  reads : V → Set V
  dependsOn : ∀ ς v, DependsOn (fun U => v ∈ region U ς) (reads v)
  few : ∀ w, ∑ v, ind (w ∈ reads v) ≤ k

namespace RandomRegions

variable {V E J : Type} [Fintype V] [Fintype J] {k : ℝ} (X : RandomRegions V k)

theorem measurable_region : Measurable X.region := Measurable.of_eval fun ς => measurable_set_iff.2 (X.measurable ς)

/-- The distribution of the two regions. -/
def law : Law (Bool → Set V) := lawOf (uniforms V) X.measurable_region

theorem pr_law (A : (Bool → Set V) → Prop) : X.law.pr A = (uniforms V).real {U | A (X.region U)} := pr_lawOf ..

theorem of_mem_support {A : (Bool → Set V) → Prop} (h : ∀ U, A (X.region U)) : ∀ R ∈ X.law.support, A R :=
  fun _ hR => (exists_of_mem_support_lawOf _ _ hR).elim fun U eq => eq ▸ h U

/-- A sum of bounded terms is concentrated, if at most `d` of them look at each vertex. This is Finner's inequality
together with Hoeffding's lemma. -/
theorem subGaussian (ς : Bool) (Y : J → Set V → ℝ) (looks : J → V → Prop) {d c : ℝ} (hk : 0 < k) (hd : 0 < d)
    (local' : ∀ j R R', (∀ v, looks j v → (v ∈ R' ↔ v ∈ R)) → Y j R' = Y j R) (few : ∀ v, ∑ j, ind (looks j v) ≤ d)
    (bounded : ∀ j R, |Y j R| ≤ c) : X.law.SubGaussian (fun R => ∑ j, Y j (R ς)) (d * k * Fintype.card J * c ^ 2) := by
  intro l
  classical
  let Z (j : J) (R : Bool → Set V) := l * (Y j (R ς) - X.law.ex fun R => Y j (R ς))
  have read (w : V) : ∑ j, ind (∃ v, looks j v ∧ w ∈ X.reads v) ≤ d * k := calc
    _ ≤ ∑ j, ∑ v, ind (looks j v ∧ w ∈ X.reads v) := sum_le_sum fun j _ => ind_exists_le _
    _ = ∑ v, (∑ j, ind (looks j v)) * ind (w ∈ X.reads v) := by rw [sum_comm]; simp only [ind_and, sum_mul]
    _ ≤ ∑ v, d * ind (w ∈ X.reads v) := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (few v) (ind_nonneg _)
    _ ≤ d * k := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (X.few w) hd.le
  have hoeffding (j) : (X.law.ex fun R => exp (d * k * Z j R)) ≤ exp (d * k * (d * k * c ^ 2 * l ^ 2 / 2)) := by
    simp only [Z, ← mul_assoc]
    exact (Law.subGaussian_of_abs_le (fun R _ => bounded j (R ς)) _).trans_eq (congrArg exp (by ring))
  have moment (φ : (Bool → Set V) → ℝ) :
      .ofReal (X.law.ex fun R => exp (φ R)) = ∫⁻ U, .ofReal (exp (φ (X.region U))) ∂uniforms V :=
    ofReal_ex_lawOf _ _ fun _ => exp_nonneg _
  have dependsOn (j) : DependsOn (fun U => Z j (X.region U)) {w | ∃ v, looks j v ∧ w ∈ X.reads v} :=
    fun U U' agree => congrArg (fun y => l * (y - _)) <| local' j _ _ fun v hv =>
      iff_of_eq (X.dependsOn ς v fun w hw => agree w ⟨v, hv, hw⟩)
  calc
    _ = X.law.ex fun R => exp (∑ j, Z j R) := by simp only [Z, ← mul_sum, sum_sub_distrib, Law.ex_sum]
    _ ≤ exp (∑ _j : J, d * k * c ^ 2 * l ^ 2 / 2) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (exp_nonneg _), moment]
      exact lintegral_exp_sum_le uniform (fun j => .comp (g := Z j) .of_discrete X.measurable_region) dependsOn
        (mul_pos hd hk) (fun w => by simpa [sum_ind] using read w)
        fun j => (moment _).symm.trans_le (ENNReal.ofReal_le_ofReal (hoeffding j))
    _ = _ := congrArg exp (by rw [sum_const, card_univ, nsmul_eq_mul]; ring)

/-- The probability that party `ς` holds `v`. -/
def holds (ς : Bool) (v : V) : ℝ := X.law.pr fun R => v ∈ R ς

/-- The probability that party `ς` would have to send a wire from `u` to `v`. -/
def sends (ς : Bool) (u v : V) : ℝ := X.law.pr fun R => u ∈ R ς ∧ v ∉ R ς

/-- The regions are disjoint. Each party holds each vertex with probability at least `1/2 - θ`, and sends on each edge
of `G` with probability at most `ν / 2`. -/
structure IsCut (G : Multigraph V E) (ν θ : ℝ) : Prop where
  disjoint : ∀ R ∈ X.law.support, ∀ v, ∃ ς, v ∉ R ς
  le_holds : ∀ ς v, 1 / 2 - θ ≤ X.holds ς v
  sends_le : ∀ ς e, X.sends ς (G.tail e) (G.head e) ≤ ν / 2

end RandomRegions

/-- Every cubic multigraph has a random cut with cut probability at most `ν` and bias at most `θ`, in which each
variable affects at most `k` vertices. -/
def HasRandomCuts (ν θ k : ℝ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
    ∃ X : RandomRegions V k, X.IsCut G ν θ

end FiveNGates
