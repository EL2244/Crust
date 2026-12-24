import BraidConjugacy.Circle.Crossings

/-!
# The first crossing

Follow a simple loop `r` until it first meets a family of disjoint simple loops, and go back to the base point along the
loop that was met. The result is simple and misses the family. The lifts of the family that cross `r` are nested, and
the first crossing is the outermost of them.
-/

noncomputable section

namespace BraidConjugacy

/-- The chord from `a` to `b` has the chord from `c` to `d` under it. -/
def Encloses {α : Type*} [LinearOrder α] (a b c d : α) : Prop := Set.uIcc c d ⊆ Set.uIcc a b

/-- The two further properties of the group of a surface that we use: it has no torsion, and two loops have finitely
many crossings. -/
class SurfaceGroup (G : Type*) [Group G] [LinearOrder G] : Prop extends CircularGroup G, IsMulTorsionFree G where
  finite_crossings (r s : G) : (crossings r s).Finite

section
variable {α : Type*} [LinearOrder α] {a b c d e f : α}

theorem encloses_iff : Encloses a b c d ↔ a ≤ c ∧ c ≤ b ∧ a ≤ d ∧ d ≤ b ∨ b ≤ c ∧ c ≤ a ∧ b ≤ d ∧ d ≤ a := by
  rw [Encloses, Set.uIcc_subset_uIcc_iff_mem, Set.mem_uIcc, Set.mem_uIcc]
  grind

theorem Encloses.refl : Encloses a b a b := Set.Subset.rfl

theorem Encloses.left (h : Encloses a b c d) : c ∈ Set.uIcc a b := h Set.left_mem_uIcc

theorem Encloses.right (h : Encloses a b c d) : d ∈ Set.uIcc a b := h Set.right_mem_uIcc

theorem Encloses.trans (h : Encloses a b c d) (h' : Encloses c d e f) : Encloses a b e f := Set.Subset.trans h' h

end

variable {G : Type*} [Group G] [LinearOrder G] {r s t u v : G}

section
variable [CircularGroup G]

/-- Disjoint chords that cross `r` are nested. -/
theorem encloses_total (h : Apart s t) (hu : u ∈ crossings r s) (hv : v ∈ crossings r t) :
    Encloses u (u * s) v (v * t) ∨ Encloses v (v * t) u (u * s) := by
  have := h.not_cross u v
  rw [mem_crossings] at hu hv
  simp only [Cross, cyc_def, encloses_iff] at this ⊢
  grind (splits := 40)

/-- A chord that encloses a crossing of `r` crosses `r` too. -/
theorem mem_crossings_of_encloses {r' : G} (hu : u ∈ crossings r' s) (hv : v ∈ crossings r t)
    (h : Encloses u (u * s) v (v * t)) : u ∈ crossings r s := by
  rw [mem_crossings] at hu hv ⊢
  rw [encloses_iff] at h
  grind (splits := 40)

/-- A chord that crosses two loops crosses every loop between them. -/
theorem mem_crossings_of_between {r₀ r₁ : G} (h₀ : u ∈ crossings r₀ s) (h₁ : u ∈ crossings r₁ s)
    (h : r ∈ Set.uIcc r₀ r₁) : u ∈ crossings r s := by
  rw [mem_crossings] at h₀ h₁ ⊢
  rw [Set.mem_uIcc] at h
  grind (splits := 40)

/-- The loop of the first crossing misses the family. -/
theorem apart_of_first (h : Apart s t) (hu : u ∈ crossings r s)
    (first : ∀ v ∈ crossings r t, Encloses u (u * s) v (v * t)) : Apart u t := by
  intro v hv
  have h₁ := h.not_cross u v
  have h₂ := first v
  clear first
  rw [mem_crossings] at hu hv h₂
  simp only [Cross, cyc_def, encloses_iff] at h₁ h₂
  grind (splits := 60)

/-- If the loop of a crossing misses `s`, then any crossing with itself would be a crossing of `r` with itself. -/
theorem crossings_self_subset (hu : u ∈ crossings r s) (h : Apart u s) : crossings u u ⊆ crossings r r := by
  have key {w : G} (hw : u < r ∧ 1 < w * u ∧ w * u < u ∧ u < w ∨ r < u ∧ 1 < w ∧ w < u ∧ u < w * u) :
      w ∈ crossings r r := by
    have h₁ := cross_of_mem_crossings w hu
    have h₂ := h (w * u)
    have h₃ := h.not_cross w u
    have h₄ := CircularGroup.one_le (w * u * s)
    have h₅ := CircularGroup.one_le (w * r)
    rw [mem_crossings] at hu h₂ ⊢
    simp only [Cross, cyc_def] at h₁ h₃
    grind (splits := 80)
  have left {w : G} (hw : FromLeft u u w) : w ∈ crossings r r := by
    rcases mem_crossings.1 hu with hu | hu
    · exact inv_mem_crossings.1 (key (.inl ⟨hu.2.1, fromLeft_iff.1 hw⟩))
    · exact key (.inr ⟨hu.2.2, hw.1, hw.2, hw.3⟩)
  exact fun w hw => (mem_crossings_iff_fromLeft.1 hw).elim left fun hw => inv_mem_crossings.1 (left hw)

theorem simple_of_apart (hr : Simple r) (hu : u ∈ crossings r s) (h : Apart u s) : Simple u :=
  fun w hw => hr w (crossings_self_subset hu h hw)

/-- `u` is the first crossing of `r` with `s`. -/
structure IsFirst (r s u : G) : Prop where
  mem : u ∈ crossings r s
  encloses : ∀ v ∈ crossings r s, Encloses u (u * s) v (v * s)

theorem IsFirst.apart (h : IsFirst r s u) (hs : Simple s) : Apart u s := apart_of_first hs h.mem h.encloses

/-- **The first crossing is a closest return.** -/
theorem IsFirst.mem_returns (h : IsFirst r s u) (hr : Simple r) (hs : Simple s) : u ∈ returns r s :=
  ⟨h.mem, simple_of_apart hr h.mem (h.apart hs)⟩

/-- One can also go back along the other part of `s`. -/
theorem IsFirst.inv (h : IsFirst r s u) : IsFirst r s⁻¹ (u * s) := by
  refine ⟨mul_mem_crossings_inv.2 h.mem, fun v hv => ?_⟩
  have := h.encloses (v * s⁻¹) (by simpa using mul_mem_crossings_inv.2 hv)
  rw [inv_mul_cancel_right] at this
  rwa [mul_inv_cancel_right, Encloses, Set.uIcc_comm v, Set.uIcc_comm _ u]

end

variable [SurfaceGroup G]

/-- If `r` crosses a finite family of disjoint loops, then there is a first crossing. -/
theorem exists_first {A : Set G} (hA : A.Finite) (apart : ∀ s ∈ A, ∀ t ∈ A, Apart s t) (hs : s ∈ A)
    (hu : u ∈ crossings r s) :
    ∃ s ∈ A, ∃ u ∈ crossings r s, ∀ t ∈ A, ∀ v ∈ crossings r t, Encloses u (u * s) v (v * t) := by
  let X : Set (G × G) := {p | p.1 ∈ A ∧ p.2 ∈ crossings r p.1}
  have hX : X.Finite := (hA.prod (hA.biUnion fun t _ => SurfaceGroup.finite_crossings r t)).subset
    fun p hp => ⟨hp.1, Set.mem_biUnion hp.1 hp.2⟩
  obtain ⟨p, hp, outermost⟩ := hX.exists_maximalFor (fun p => Set.uIcc p.2 (p.2 * p.1)) X ⟨(s, u), hs, hu⟩
  exact ⟨p.1, hp.1, p.2, hp.2, fun t ht v hv =>
    (encloses_total (apart _ hp.1 t ht) hp.2 hv).elim id (outermost (j := (t, v)) ⟨ht, hv⟩)⟩

theorem exists_isFirst (hs : Simple s) (hu : u ∈ crossings r s) : ∃ u, IsFirst r s u := by
  obtain ⟨_, rfl, u, hu, h⟩ := exists_first (Set.finite_singleton s) (by rintro _ rfl _ rfl; exact hs) rfl hu
  exact ⟨u, hu, h _ rfl⟩

/-- Replacing `s` by the loop of a crossing lowers the number of crossings with `r`. -/
theorem ncard_crossings_inv_lt (hr : Simple r) (hu : u ∈ crossings r s) :
    (crossings r u⁻¹).ncard < (crossings r s).ncard :=
  Set.ncard_lt_ncard ⟨crossings_inv_subset hr hu, fun h => notMem_crossings_inv (h hu)⟩
    (SurfaceGroup.finite_crossings r s)

end BraidConjugacy
