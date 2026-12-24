import FourSphere.Tubes.Basic

/-!
# Slides

A *slide* of an open set `U` of `ℝ⁴` is a product of PL homeomorphisms, each of which moves only a compact part of a PL
ball in `U`. This is Hudson and Zeeman's "isotopy by moves", and it takes the place of ambient isotopy here.
-/
namespace FourSphere

open Set Metric Equiv

variable {U U' : Set (R 4)} {g h k : Perm (R 4)}

namespace IsMove

theorem exists_compact (hh : IsMove U h) : ∃ C, IsCompact C ∧ C ⊆ U ∧ IsMove C h :=
  let ⟨C, compact, sub, fix⟩ := hh.support
  ⟨C, compact, sub, { hh with support := ⟨C, compact, Subset.rfl, fix⟩ }⟩

theorem univ (hh : IsMove U h) : IsMove univ h := hh.mono (subset_univ U)

theorem inter (hh : IsMove U h) (hh' : IsMove U' h) : IsMove (U ∩ U') h :=
  let ⟨C, compact, sub, fix⟩ := hh.support
  let ⟨C', compact', sub', fix'⟩ := hh'.support
  { hh with
    support := ⟨C ∩ C', compact.inter_right compact'.isClosed, inter_subset_inter sub sub',
      fun x hx => (not_and_or.1 hx).elim (fix x) (fix' x)⟩ }

theorem conj (hh : IsMove U h) (hg : IsMove Set.univ g) (maps : MapsTo g U U') : IsMove U' (g * h * g⁻¹) := by
  obtain ⟨C, compact, sub, fix⟩ := hh.support
  refine { (hg.mul hh.univ).mul hg.inv with support := ⟨g '' C, compact.image hg.continuous, ?_, fun x hx => ?_⟩ }
  · rintro _ ⟨x, hx, rfl⟩
    exact maps (sub hx)
  · simp [fix (g.symm x) fun mem => hx ⟨_, mem, by simp⟩]

/-- A move of `U` brings no other point to a point outside `U`. -/
theorem eq_of_apply_notMem (hh : IsMove U h) {x : R 4} (hx : h x ∉ U) : h x = x := hh.apply_eq (mt hh.mem_iff.2 hx)

end IsMove

namespace Sliding

/-- The products of PL homeomorphisms that are supported in PL balls in `U`. -/
inductive IsSlide (U : Set (R 4)) : Perm (R 4) → Prop
  | one : IsSlide U 1
  | ball {g k : Perm (R 4)} {c : R 4} {r : ℝ} :
    IsMove univ g → IsMove (ball c r) k → MapsTo g (ball c r) U → IsSlide U (g * k * g⁻¹)
  | mul {h k : Perm (R 4)} : IsSlide U h → IsSlide U k → IsSlide U (h * k)

namespace IsSlide

theorem of_ball {c : R 4} {r : ℝ} (hk : IsMove (Metric.ball c r) k) (sub : Metric.ball c r ⊆ U) : IsSlide U k := by
  simpa using ball (g := 1) .one hk sub

theorem isMove (hh : IsSlide U h) : IsMove U h := by
  induction hh with
  | one => exact .one
  | ball hg hk maps => exact hk.conj hg maps
  | mul _ _ hh hk => exact hh.mul hk

theorem inv (hh : IsSlide U h) : IsSlide U h⁻¹ := by
  induction hh with
  | one => exact one
  | ball hg hk maps => simpa [mul_assoc] using ball hg hk.inv maps
  | mul _ _ hh hk => exact hk.mul hh

theorem pow (hh : IsSlide U h) : ∀ n : ℕ, IsSlide U (h ^ n)
  | 0 => by rw [pow_zero]; exact one
  | n + 1 => by rw [pow_succ]; exact (hh.pow n).mul hh

theorem conj (hh : IsSlide U h) (hg : IsMove univ g) (maps : MapsTo g U U') : IsSlide U' (g * h * g⁻¹) := by
  induction hh with
  | one => simpa using one
  | ball hg' hk maps' => simpa [mul_assoc] using ball (hg.mul hg') hk (maps.comp maps')
  | mul _ _ hh hk => simpa [mul_assoc] using hh.mul hk

theorem mono (hh : IsSlide U h) (sub : U ⊆ U') : IsSlide U' h := by simpa using hh.conj (g := 1) .one sub

end IsSlide

end Sliding

end FourSphere
