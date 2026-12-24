import PlantedClique.TensorPca.Signals
import PlantedClique.TensorPca.Tests
import PlantedClique.TensorPca.HardNetwork.Gaussians

/-!
# Eve's tests, and the networks that are hard for them

The paper proves security against robust tests, which hardly notice a tiny change in the first two messages. We use the
class `RealTest` instead. It is closed under affine substitutions exactly, so no rounding errors appear in this folder.

The hard network is used twice. Both times Eve sees whole matrices of noise, and the contraction is taken of one
combination of the rows of each. That is still hard, because the other combinations are independent noise, which a test
can supply by itself.
-/

noncomputable section

namespace PlantedClique.Pca

open Finset Matrix MeasureTheory

variable {k m n C : ℕ}

/-- A test that sees all messages of a run and the parties' last numbers. As a function of the first two messages it has
the size `m ^ C`, and it may depend on the rest in any measurable way. -/
structure RunTest (C : ℕ) (f : Outcomes k n → ℝ) : Prop where
  measurable : Measurable f
  efficient : ∀ (Us : Fin k → Bases n (turnCount k)) (α β : Fin k → ℝ),
    RealTest (side k n) C fun p : (Fin k → Matrix _ _ ℝ) × (Fin k → Matrix _ _ ℝ) =>
      f fun u => ⟨p.1 u, p.2 u, Us u, α u, β u⟩

theorem RunTest.bounded {f : Outcomes k n → ℝ} (h : RunTest C f) (o : Outcomes k n) : |f o| ≤ 1 :=
  (h.efficient (fun u => (o u).bases) (fun u => (o u).α) fun u => (o u).β).bounded (fun u => (o u).Y, fun u => (o u).X)

/-- What Lemma 14.10 gives: no test of size `m ^ C` has a correlation above `1 / m` with the contraction. -/
def HardForTests (H : Network k) (m C : ℕ) : Prop :=
  ∀ F : (Fin k × Triple m → ℝ) → ℝ, RealTest m C F → |(gaussian _).ex fun z => F z * H.contraction z| ≤ 1 / m

/-! ## One combination of the rows -/

variable {I J : Type} [Fintype I] {e : Fin k → I → ℝ}

/-- The combination `eᵀ G` of the rows, at every node. -/
def along (e : Fin k → I → ℝ) (G : Fin k × I × J → ℝ) (q : Fin k × J) : ℝ := ∑ i, e q.1 i * G (q.1, i, q.2)

@[fun_prop] theorem measurable_along (e : Fin k → I → ℝ) : Measurable (along (J := J) e) := by unfold along; fun_prop

/-- The matrices `G`, with `z` in place of that combination. -/
private def withAlong (e : Fin k → I → ℝ) (z : Fin k × J → ℝ) (G : Fin k × I × J → ℝ) : Fin k × I × J → ℝ :=
  G + fun q => e q.1 q.2.1 * (z - along e G) (q.1, q.2.2)

@[fun_prop] private theorem measurable_withAlong {Ω : Type} [MeasurableSpace Ω] {z : Ω → Fin k × J → ℝ}
    {G : Ω → Fin k × I × J → ℝ} (hz : Measurable z) (hG : Measurable G) :
    Measurable fun a => withAlong e (z a) (G a) := by
  unfold withAlong; fun_prop

section

variable (unit : ∀ u, l2Norm (e u) = 1)
include unit

private theorem along_withAlong (z : Fin k × J → ℝ) (G : Fin k × I × J → ℝ) : along e (withAlong e z G) = z := by
  have length (u) : ∑ i, e u i * e u i = 1 := dotProduct_self_of_unit (unit u)
  funext q
  simp [withAlong, along, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, length]

variable [Fintype J]

/-- In Gaussian matrices, the combination can be drawn first and the rest afterwards. -/
private theorem gaussian_eq_withAlong :
    gaussian (Fin k × I × J) = (gaussian _).bind fun z => (gaussian _).map fun G => withAlong e z G := by
  refine (gaussian_replace (read := along e) (write := fun z q => e q.1 q.2.1 * z (q.1, q.2.2)) (fun G z => ?_)
    fun z => by simpa [withAlong, along] using along_withAlong unit z 0).symm
  simp only [dotProduct, along, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun u _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

/-- In particular it is standard Gaussian. -/
theorem gaussian_map_along : (gaussian (Fin k × I × J)).map (along e) = gaussian (Fin k × J) := by
  rw [gaussian_eq_withAlong unit]
  flatten
  simp only [along_withAlong unit, Random.bind_const, Random.bind_pure]

end

/-- The contraction of the combinations is hard even for a test that sees the whole matrices. -/
protected theorem HardForTests.along {H : Network k} (hard : HardForTests H m C) {F : (Fin k × I × Triple m → ℝ) → ℝ}
    (test : RealTest m C F) (unit : ∀ u, l2Norm (e u) = 1) :
    |(gaussian _).ex fun G => F G * H.contraction (along e G)| ≤ 1 / m := by
  have hF := test.measurable
  -- Given the combinations `z`, draw the rest of the matrices and apply `F`. This is a test of `z`.
  have simulate : RealTest m C fun z => (gaussian _).ex fun G => F (withAlong e z G) := by
    simp only [withAlong, Pi.sub_apply]
    exact .mix _ fun G => test.comp
  -- It has the same correlation with the contraction as `F`.
  have integrable : Integrable (fun G => F G * H.contraction (along e G)) (gaussian _).toMeasure := by
    simp only [mul_comm (F _), contraction_eq_sum, along]
    exact .mul_bounded (by integrable_by_growth) hF test.bounded
  rw [gaussian_eq_withAlong unit] at integrable ⊢
  rw [Random.ex_bind _ integrable]
  simp (disch := fun_prop) only [Random.ex_map, along_withAlong unit, Random.ex_mul_const]
  exact hard _ simulate

end PlantedClique.Pca
