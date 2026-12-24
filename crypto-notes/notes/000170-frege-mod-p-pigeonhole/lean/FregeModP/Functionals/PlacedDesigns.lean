import FregeModP.Functionals.Designs
import FregeModP.Functionals.Survivors
/-! # Placing a design on given rows and columns of the board -/
noncomputable section
namespace FregeModP
open Finset Function
variable {p m n a b D : ℕ} {R : Finset (Fin m)} {C : Finset (Fin n)}

/-- The vertices of the sub-board with the rows `R` and the columns `C`. -/
abbrev subBoard (R : Finset (Fin m)) (C : Finset (Fin n)) : Set (Vertex m n) := R.disjSum C

namespace Design
open Classical

/-- A way to put the vertices of a design on the board, with rows on rows and columns on columns. -/
structure Placement (d : Design p a b D) (m n : ℕ) where
  place : d.V → Vertex m n
  injective : Injective place
  side : ∀ v, (place v).isLeft = d.isRow v

theorem exists_placement (d : Design p a b D) (hR : #R = a) (hC : #C = b) :
    ∃ φ : d.Placement m n, Set.range φ.place = subBoard R C := by
  have rows : {v // d.isRow v = true} ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_subtype, d.rows]; simp [hR])
  have columns : {v // ¬d.isRow v = true} ≃ C :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype]; simp [d.columns, hC])
  let both : d.V ≃ R ⊕ C := (Equiv.sumCompl (d.isRow · = true)).symm.trans (rows.sumCongr columns)
  refine ⟨⟨Sum.map Subtype.val Subtype.val ∘ both,
    (Subtype.val_injective.sumMap Subtype.val_injective).comp both.injective, fun v => ?_⟩, ?_⟩
  · obtain ⟨v | v, rfl⟩ := (Equiv.sumCompl (d.isRow · = true)).surjective v <;>
      simp only [both, comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] <;> simp [v.2]
  · rw [both.surjective.range_comp]
    ext (i | j) <;> simp

namespace Placement
variable {d : Design p a b D} (φ : d.Placement m n)

/-- The matching number `x` of the design, on the board. -/
def matching (x : d.X) : Matching m n :=
  ⟨univ.filter fun e : Cell m n => ∃ v, φ.place v = .inl e.1 ∧ φ.place (d.partner x v) = .inr e.2, by
    simp only [IsMatching, mem_filter, mem_univ, true_and]
    rintro e ⟨v, row, column⟩ e' ⟨v', row', column'⟩
    rw [← Sum.inl_injective.eq_iff, ← row, ← row', ← Sum.inr_injective.eq_iff (a := e.2), ← column, ← column',
      φ.injective.eq_iff, φ.injective.eq_iff, (d.involutive x).injective.eq_iff]⟩

theorem mem_matching {x : d.X} {e : Cell m n} :
    e ∈ (φ.matching x).1 ↔ ∃ v, φ.place v = .inl e.1 ∧ φ.place (d.partner x v) = .inr e.2 := by
  simp only [matching, mem_filter, mem_univ, true_and]

theorem coveredBy_matching (x : d.X) : coveredBy (φ.matching x).1 = φ.place '' {v | d.partner x v ≠ v} := by
  ext u
  constructor
  · rintro ⟨e, he, incident⟩
    obtain ⟨v, row, column⟩ := φ.mem_matching.1 he
    have ne : d.partner x v ≠ v := fun eq => by simp [eq, row] at column
    obtain i | j := u
    · exact ⟨v, ne, by rw [row, mem_cellsAt_inl.1 incident]⟩
    · exact ⟨d.partner x v, (d.involutive x).injective.ne ne, by rw [column, mem_cellsAt_inr.1 incident]⟩
  · rintro ⟨v, ne, rfl⟩
    have opposite := mt (d.opposite x v) ne
    rw [← φ.side, ← φ.side] at opposite
    rcases hv : φ.place v with i | j <;> rcases hw : φ.place (d.partner x v) with i' | j'
    · simp [hv, hw] at opposite
    · exact ⟨(i, j'), φ.mem_matching.2 ⟨v, hv, hw⟩, by simp⟩
    · exact ⟨(i', j), φ.mem_matching.2 ⟨_, hw, by rw [d.involutive x v, hv]⟩, by simp⟩
    · simp [hv, hw] at opposite

/-- Each test on the board is zero on all matchings of the design, or is one of the design's own tests. -/
theorem tests {σ : Finset (Cell m n)} (size : #σ < D) (v : d.V) :
    ∑ x, monomial p σ (φ.matching x) * unmatched p (φ.place v) (φ.matching x) = 0 := by
  by_cases occurs : ∃ x, σ ⊆ (φ.matching x).1
  case neg => exact sum_eq_zero fun x _ => by simp [not_exists.1 occurs x]
  obtain ⟨x₀, sub⟩ := occurs
  have pair (e : σ) : ∃ κ, ∀ x, Partners (d.partner x) κ ↔ e.1 ∈ (φ.matching x).1 := by
    obtain ⟨w, row, column⟩ := φ.mem_matching.1 (sub e.2)
    refine ⟨s(w, d.partner x₀ w), fun x => ?_⟩
    simp [partners_iff (d.involutive x), mem_matching, ← row, ← column, φ.injective.eq_iff]
  choose κ hκ using pair
  have few : #(insert s(v, v) (univ.image κ)) ≤ D :=
    (card_insert_le ..).trans (card_image_le.trans_lt (by simpa using size))
  rw [← d.tests v _ few (mem_insert_self ..)]
  refine sum_congr rfl fun x _ => ?_
  simp only [unmatched_eq_indicator, monomial, indicator_apply, prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr! 1
  rw [coveredBy_matching, φ.injective.mem_set_image, and_comm, forall_mem_insert, forall_mem_image,
    partners_iff (d.involutive x)]
  simp [hκ, subset_iff]

end Placement

/-- **A design is a survivor without marks**, on any sub-board of its size. -/
theorem survives (d : Design p a b D) (hR : #R = a) (hC : #C = b) : Survives p (subBoard R C) ∅ D := by
  obtain ⟨φ, range⟩ := d.exists_placement hR hC
  rw [← range]
  refine ⟨∑ x, LinearMap.proj (φ.matching x), fun f g agree => ?_, by simp [d.mass], by simp, by simp [Lighter], ?_⟩
  · simp [fun x => agree (φ.matching x) (φ.coveredBy_matching x ▸ Set.image_subset_range ..)]
  · rintro σ size _ ⟨v, rfl⟩
    simpa using φ.tests (σ := σ) (by simpa using size) v

end Design
end FregeModP
