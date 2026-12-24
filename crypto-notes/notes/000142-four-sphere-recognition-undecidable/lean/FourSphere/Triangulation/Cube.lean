import FourSphere.Triangulation.Sphere

/-!
# The surface of a cube is the standard 2-sphere

Seen along a diagonal, the cube is a double pyramid over a hexagon. Straightening two corners of the hexagon makes it an
octahedron, which is a tetrahedron with two opposite edges bisected.
-/
noncomputable section

namespace FourSphere.Cube

open Set

/-- The norm in the plane whose unit circle is a hexagon. -/
def hexagon (p q : ℝ) : ℝ := max (max p q) 0 - min (min p q) 0

def doublePyramid : Set (ℝ × ℝ × ℝ) := {a | hexagon a.1 a.2.1 + |a.2.2| = 2}

def octahedron : Set (ℝ × ℝ × ℝ) := {a | |a.1| + |a.2.1| + |a.2.2| = 1}

/-- The projection along the diagonal, together with a height. -/
def toPyramid (x : R 3) : ℝ × ℝ × ℝ :=
  (x 0 - x 2, x 1 - x 2, 2 * x 2 + max (max (x 0 - x 2) (x 1 - x 2)) 0 + min (min (x 0 - x 2) (x 1 - x 2)) 0)

/-- The middle one of the numbers `p`, `q` and 0. -/
def middle (p q : ℝ) : ℝ := max (min p q) (min (max p q) 0)

def toOctahedron (a : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((a.1 + a.2.1) / 4, (a.1 - a.2.1) / 4 + middle a.1 (-a.2.1) / 2, a.2.2 / 2)

def toTetrahedron (a : ℝ × ℝ × ℝ) : R 4 :=
  ![max a.1 0 + max a.2.2 0 / 2, max (-a.1) 0 + max a.2.2 0 / 2,
    max a.2.1 0 + max (-a.2.2) 0 / 2, max (-a.2.1) 0 + max (-a.2.2) 0 / 2]

theorem norm_eq (x : R 3) : ‖x‖ = max (max (max (x 0) (x 1)) (x 2)) (-min (min (x 0) (x 1)) (x 2)) := by
  have : ‖x‖ = max (max |x 0| |x 1|) |x 2| :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun | 0 | 1 | 2 => by simp)
      (max_le (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)) (norm_le_pi_norm x 2))
  simp only [this, abs_eq_max_neg, ← max_neg_neg]
  ac_rfl

theorem bijOn_toPyramid : BijOn toPyramid {x | ‖x‖ = 1} doublePyramid := by
  have mem (x) : toPyramid x ∈ doublePyramid ↔ ‖x‖ = 1 := by
    have : hexagon (toPyramid x).1 (toPyramid x).2.1 + |(toPyramid x).2.2| = 2 * ‖x‖ := by
      have high : max (max (x 0 - x 2) (x 1 - x 2)) 0 = max (max (x 0) (x 1)) (x 2) - x 2 := by grind
      have low : min (min (x 0 - x 2) (x 1 - x 2)) 0 = min (min (x 0) (x 1)) (x 2) - x 2 := by clear high; grind
      simp only [toPyramid, hexagon, norm_eq, high, low]
      clear high low
      generalize max (max (x 0) (x 1)) (x 2) = M, min (min (x 0) (x 1)) (x 2) = m
      grind
    rw [doublePyramid, mem_ofPred_eq, this]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  refine ⟨fun x => (mem x).2, fun x _ y _ eq => ?_, fun ⟨p, q, h⟩ ha => ?_⟩
  · simp only [toPyramid, Prod.mk.injEq] at eq
    obtain ⟨e₀, e₁, e₂⟩ := eq
    rw [e₀, e₁] at e₂
    exact funext fun | 0 | 1 | 2 => by linarith
  · obtain ⟨z, hz⟩ : ∃ z, 2 * z + max (max p q) 0 + min (min p q) 0 = h :=
      ⟨(h - max (max p q) 0 - min (min p q) 0) / 2, by ring⟩
    have eq : toPyramid ![p + z, q + z, z] = (p, q, h) := by simp [toPyramid, ← hz]
    exact ⟨_, (mem _).1 (eq ▸ ha), eq⟩

theorem bijOn_toOctahedron : BijOn toOctahedron doublePyramid octahedron := by
  have mem (a) : toOctahedron a ∈ octahedron ↔ a ∈ doublePyramid := by
    have : hexagon a.1 a.2.1 = 2 * (|(toOctahedron a).1| + |(toOctahedron a).2.1|) := by
      simp only [toOctahedron, hexagon, middle]; grind (splits := 40)
    have : |a.2.2| = 2 * |(toOctahedron a).2.2| := by simp only [toOctahedron]; grind
    rw [doublePyramid, octahedron, mem_ofPred_eq, mem_ofPred_eq]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  refine ⟨fun a => (mem a).2, fun ⟨p, q, h⟩ _ ⟨p', q', h'⟩ _ eq => ?_, fun ⟨a, b, c⟩ ha => ?_⟩
  · simp only [toOctahedron, Prod.mk.injEq] at eq ⊢
    obtain ⟨e₀, e₁, e₂⟩ := eq
    have : p = p' := by clear * - e₀ e₁; unfold middle at e₁; grind (splits := 40)
    exact ⟨this, by linarith, by linarith⟩
  · obtain ⟨m, hm⟩ : ∃ m, middle (2 * (a + b) - m) (-(2 * (a - b) + m)) = m :=
      ⟨middle (a + b) (b - a), by clear * -; unfold middle; grind (splits := 40)⟩
    have eq : toOctahedron (2 * (a + b) - m, 2 * (a - b) + m, 2 * c) = (a, b, c) := by
      simp only [toOctahedron, hm, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    exact ⟨_, (mem _).1 (eq ▸ ha), eq⟩

theorem bijOn_toTetrahedron : BijOn toTetrahedron octahedron (sphereModel 2) := by
  have abs (t : ℝ) : |t| = max t 0 + max (-t) 0 := by grind
  have mem (a b c d : ℝ) : ![a, b, c, d] ∈ sphereModel 2 ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∧ a + (b + (c + d)) = 1 ∧ (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) := by
    simp [sphereModel, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ]
  refine ⟨fun ⟨a, b, c⟩ h => (mem ..).2 ?_, fun ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ eq => ?_, fun x hx => ?_⟩
  · have h : |a| + |b| + |c| = 1 := h
    refine ⟨⟨by positivity, by positivity, by positivity, by positivity⟩, by linarith [abs a, abs b, abs c], ?_⟩
    rcases le_total c 0 with hc | hc
    · rcases le_total a 0 with ha | ha <;> simp [ha, hc]
    · rcases le_total b 0 with hb | hb <;> simp [hb, hc]
  · simp only [toTetrahedron, funext_iff, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at eq
    obtain ⟨e₀, e₁, e₂, e₃, -⟩ := eq
    have parts (t : ℝ) : max t 0 - max (-t) 0 = t := by clear * -; grind
    obtain rfl : a = a' := by linarith [parts a, parts a']
    obtain rfl : b = b' := by linarith [parts b, parts b']
    rw [show c = c' by linarith [parts c, parts c']]
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, x = ![a, b, c, d] := ⟨x 0, x 1, x 2, x 3, funext fun | 0 | 1 | 2 | 3 => rfl⟩
    rw [mem] at hx
    have part (s t : ℝ) : max (s - t) 0 = s - min s t ∧ max (-(s - t)) 0 = t - min s t := by clear * -; grind
    have zero : min (2 * min a b) (2 * min c d) = 0 := by clear * - hx; grind
    refine ⟨(a - b, c - d, 2 * min a b - 2 * min c d), ?_, ?_⟩
    · simp only [octahedron, mem_ofPred_eq, abs, part, zero]; linarith [hx.2.1]
    · simp only [toTetrahedron, part, zero]; simp

theorem continuous_toTetrahedron : Continuous toTetrahedron :=
  continuous_pi fun | 0 | 1 | 2 | 3 => by simp [toTetrahedron]; fun_prop

theorem isCompact : IsCompact {x : R 3 | ‖x‖ = 1} := by simpa [Metric.sphere] using isCompact_sphere (0 : R 3) 1

/-- The unit sphere of `R 3` is PL homeomorphic to the boundary of a tetrahedron. -/
theorem isPLEquiv : IsPLEquiv (toTetrahedron ∘ toOctahedron ∘ toPyramid) {x | ‖x‖ = 1} (sphereModel 2) :=
  .of_bijOn (by semilinear) (by semilinear) isCompact
    (continuous_toTetrahedron.comp
      (.comp (by unfold toOctahedron middle; fun_prop) (by unfold toPyramid; fun_prop))).continuousOn
    (bijOn_toTetrahedron.comp (bijOn_toOctahedron.comp bijOn_toPyramid))

end FourSphere.Cube
