import QuantumSponge.Simulator
import Shared.Quantum.Compressed.Cells
import Shared.Quantum.Permutation.Databases

/-! # The simulator can erase its search

Answering a query changes only a cell that the search ignores, so a second search gives the same result. This is why the
simulator is unitary. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker
variable {Φ Z M Ω X G A : Type}

namespace Iteration
variable {C : Iteration M Ω X G} {z : Ω ⊕ X} {f f' : List M → X} {g g' : List M → Option G} {p p' : List M} {s : X}
  {paths : Set (List M)} {e e' : List M × M}

theorem Near.asymm (h : Near z p p') : ¬Near z p' p := by
  obtain ⟨m, h⟩ := h
  rintro ⟨m', h'⟩
  split_ifs at h h' <;> simpa [h] using congrArg List.length h'

theorem Finds.unique (h : C.Finds z g p) (h' : C.Finds z g p') : p = p' := by
  unfold Finds at h h'
  split_ifs at h h'
  · rw [h, h']
  · rcases h.2 p' h'.1 with same | near
    exacts [same.symm, (h'.2 p h.1).resolve_right near.asymm]

theorem Finds.holds (h : C.Finds z g p) : p = [] ∨ g p = some (C.sought z) := by
  unfold Finds at h
  split_ifs at h
  exacts [.inl h, .inr h.1]

theorem search_eq_some : C.search z g = some p ↔ C.Finds z g p := by
  unfold search
  split_ifs with ex
  · exact ⟨fun h => Option.some.inj h ▸ ex.choose_spec, fun h => congrArg some (ex.choose_spec.unique h)⟩
  · simpa using not_exists.1 ex p

theorem Finds.congr (h : C.Finds z g p) (same : ∀ p', ¬Near z p p' → g' p' = g p') : C.Finds z g' p := by
  unfold Finds at h ⊢
  split_ifs at h ⊢
  · exact h
  · refine ⟨(same p fun near => near.asymm near).trans h.1, fun p' hp' => ?_⟩
    by_cases near : Near z p p'
    exacts [.inr near, h.2 p' (same p' near ▸ hp')]

theorem Follows.unique (h : C.Follows paths z p s e) (h' : C.Follows paths z p s e') : e = e' := by
  cases z with
  | inl x => exact Prod.ext (h.1.trans h'.1.symm) (C.input_injective s (h.2.1.trans h'.2.1.symm))
  | inr w =>
    obtain ⟨parent, block⟩ := List.append_inj' (h.1.trans h'.1.symm) rfl
    exact Prod.ext parent (List.head_eq_of_cons_eq block)

theorem Follows.near (h : C.Follows paths z p s e) : Near z p (source z e) := by
  cases z <;> exact ⟨e.2, by simp [source, h.1]⟩

theorem edgeAt_eq_some : C.edgeAt paths z p s = some e ↔ C.Follows paths z p s e := by
  unfold edgeAt
  split_ifs with ex
  · exact ⟨fun h => Option.some.inj h ▸ ex.choose_spec, fun h => congrArg some (ex.choose_spec.unique h)⟩
  · simpa using not_exists.1 ex e

theorem route_eq_some :
    C.route paths z f g = some e ↔ ∃ p, C.Finds z g p ∧ C.Follows paths z p (C.stateAt p (f p) (C.sought z)) e := by
  simp only [route, Option.bind_eq_some_iff, search_eq_some, edgeAt_eq_some]

/-- The route does not depend on the cell from which the answer comes. -/
theorem route_of_eq_off_source (h : C.route paths z f g = some e) (same : ∀ p', p' ≠ source z e → g' p' = g p') :
    C.route paths z f g' = some e := by
  obtain ⟨p, finds, follows⟩ := route_eq_some.1 h
  exact route_eq_some.2 ⟨p, finds.congr fun p' far => same p' fun eq => far (eq ▸ follows.near), follows⟩

/-- The route depends only on the path that is found and on its state. -/
theorem route_congr (found : C.search z g = C.search z g')
    (state : ∀ p, g p = some (C.sought z) → g' p = some (C.sought z) →
      C.stateAt p (f p) (C.sought z) = C.stateAt p (f' p) (C.sought z)) : C.route paths z f g = C.route paths z f' g' := by
  rw [route, route, ← found]
  cases h : C.search z g with
  | none => rfl
  | some p =>
    refine congrArg (C.edgeAt paths z p) ?_
    by_cases root : p = []
    · simp only [stateAt, ite_eq_left root]
    · exact state p ((search_eq_some.1 h).holds.resolve_left root) ((search_eq_some.1 (found.symm.trans h)).holds.resolve_left root)

end Iteration

theorem IsReflection.kronecker {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] {U : Op K} {V : Op K'}
    (hU : IsReflection U) (hV : IsReflection V) : IsReflection (U ⊗ₖ V) :=
  ⟨by rw [conjTranspose_kronecker, hU.hermitian, hV.hermitian], by rw [← mul_kronecker_mul, hU.mul_self, hV.mul_self, one_kronecker_one]⟩

namespace Setting
variable (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Fintype G] [DecidableEq G] [Inhabited G]

theorem extend_eq_of_openCell {p : List M} {g' g : S.paths → Option G} (h : S.openCell p g' g ≠ 0) (p' : List M) (ne : p' ≠ p) :
    S.extend none g' p' = S.extend none g p' := by
  unfold extend
  split_ifs with hp'
  · unfold openCell at h
    split_ifs at h with hp
    · exact (by_contra fun no => h (ite_eq_right no) : ∀ q, q ≠ ⟨p, hp⟩ → g' q = g q) _ fun e => ne (congrArg Subtype.val e)
    · rw [(by_contra fun no => h (one_apply_ne no) : g' = g)]
  · rfl

theorem keepsKey (z : Z) (f : S.paths → X) : KeepsKey (S.routeOf z f) (S.unpackOn z) := by
  intro μ' μ h
  cases route : S.routeOf z f μ with
  | none =>
    rw [route] at h
    have same : μ'.1 = μ.1 := by_contra fun no => left_ne_zero_of_mul h (one_apply_ne no)
    rwa [routeOf, same]
  | some e =>
    rw [route] at h
    exact Iteration.route_of_eq_off_source route (S.extend_eq_of_openCell (left_ne_zero_of_mul h))

theorem isReflection_unpackOn (z : Z) : ∀ r, IsReflection (S.unpackOn z r)
  | none => isReflection_one.kronecker ⟨S.prim.conjTranspose_compress z, S.prim.compress_mul_self z⟩
  | some e => by
    refine IsReflection.kronecker ?_ isReflection_one
    unfold openCell
    split_ifs
    · exact ⟨by rw [conjTranspose_onCell, conjTranspose_compression], by rw [onCell_mul, compression_mul_self, onCell_one]⟩
    · exact isReflection_one

theorem isReflection_unpack [Zero A] (shown : X → A) (f : S.paths → X) (z : Z) : IsReflection (S.reading shown f z).unpack :=
  (S.keepsKey z f).isReflection (S.isReflection_unpackOn z)

end Setting

end QuantumSponge
