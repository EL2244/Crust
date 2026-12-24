import TestableCodes.Central.LowerCentral
import TestableCodes.TannerCode.Group

/-!
# The lower central series of the group (Lemma 3.2)

The term `Gₗ` consists of the elements of `G` that agree with the identity below the height `l`. Their parts of height
`l` add in a product, and a commutator takes their Lie bracket. Only Appendix B needs this file.
-/

noncomputable section

namespace TestableCodes.Central
open Tanner Tanner.Twists.Periodic
open scoped commutatorElement

variable {F : Type} [Field F] {ν i j l n : ℕ} {g h : G F ν}

/-- The **part of height `n`** of `g`. Its value at the row `a` is the entry `(a, a + n)` of `g - 1`. -/
def part (n : ℕ) (g : G F ν) (a : ZMod 3) : F := (mat g - 1).entry a n

theorem mem_series_iff_vanishesBelow : g ∈ series (G F ν) l ↔ (mat g - 1).VanishesBelow l := by
  obtain _ | n := l
  · exact iff_of_true (mem_series_of_le (mem_series_one g)) (vanishesBelow_zero _)
  have term (g : Twists.group F (3 * ν)) :
      g ∈ Subgroup.lowerCentralSeries ⊤ n ↔ g.1 ∈ (Twists.group F (3 * ν)).lowerCentralSeries n := by
    rw [← (Twists.group F (3 * ν)).top_subtype_lowerCentralSeries]
    exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).symm
  exact (term g).trans (Twists.mem_centralTerm_iff.trans (and_iff_left (Twists.det_mat g)))

/-- **Lemma 3.2: the lower central series.** -/
theorem mem_series_iff : g ∈ series (G F ν) l ↔ ∀ a, ∀ n < l, part n g a = 0 := mem_series_iff_vanishesBelow

theorem eq_one_of_mem_series (hg : g ∈ series (G F ν) (3 * ν + 1)) : g = 1 :=
  mat_injective ((sub_eq_zero.1 ((mem_series_iff_vanishesBelow.1 hg).eq_zero (by omega))).trans (map_one mat).symm)

/-- **Lemma 3.2: products** add the leading parts. -/
theorem part_mul (hg : g ∈ series (G F ν) l) (le : n ≤ l) (h : G F ν) (a : ZMod 3) :
    part n (g * h) a = part n g a + part n h a := by
  have expand : mat g * mat h - 1 = (mat g - 1) + (mat h - 1) + (mat g - 1) * (mat h - 1) := by noncomm_ring
  have higher := (mem_series_iff_vanishesBelow.1 hg).mul (mem_series_iff_vanishesBelow.1 (mem_series_one h))
  simp only [part, map_mul, expand, entry_add, higher a n (by omega), add_zero]

/-- **Lemma 3.2: commutators** take the Lie bracket of the leading parts. -/
theorem part_commutator (hg : g ∈ series (G F ν) i) (hh : h ∈ series (G F ν) j) (a : ZMod 3)
    (heights : 1 ≤ i ∧ 1 ≤ j ∧ i + j = n ∧ n ≤ 3 * ν := by omega) :
    part n ⁅g, h⁆ a = part i g a * part j h (a + i) - part j h a * part i g (a + j) := by
  obtain ⟨hi, hj, rfl, le⟩ := heights
  have leading {l : ℕ} {g : G F ν} (hg : g ∈ series (G F ν) l) : Twists.HasLeadingPart g.1 l (part l g) :=
    ⟨mem_series_iff_vanishesBelow.1 hg, fun _ => rfl⟩
  exact ((leading hg).commutator (leading hh) hi hj le).entry_eq a

/-- Two elements that agree below the height `l` differ by an element of `Gₗ`. -/
theorem inv_mul_mem_series (same : ∀ a, ∀ n < l, part n h a = part n g a) : g⁻¹ * h ∈ series (G F ν) l := by
  have close : (mat h - 1 - (mat g - 1)).VanishesBelow l := fun a n hn => entry_sub.trans (sub_eq_zero.2 (same a n hn))
  have moved := (mat g⁻¹).vanishesBelow_zero.mul close
  rwa [sub_sub_sub_cancel_right, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one, zero_add,
    ← mem_series_iff_vanishesBelow] at moved

/-- In characteristic two, squaring doubles the degree. -/
theorem sq_mem_series [CharP F 2] (hg : g ∈ series (G F ν) l) : g ^ 2 ∈ series (G F ν) (l + l) := by
  rw [mem_series_iff_vanishesBelow] at hg ⊢
  have expand : mat g * mat g - 1 = (mat g - 1) + (mat g - 1) + (mat g - 1) * (mat g - 1) := by noncomm_ring
  intro a n hn
  rw [sq, map_mul, expand, entry_add, entry_add, CharTwo.add_self_eq_zero, hg.mul hg a n hn, add_zero]

end TestableCodes.Central
