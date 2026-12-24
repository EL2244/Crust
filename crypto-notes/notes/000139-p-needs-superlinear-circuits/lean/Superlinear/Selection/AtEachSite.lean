import Superlinear.SignedSelection
import Superlinear.Sums.ArraySums

/-! # The sign of a selection is a small array count (Lemma A.2(a), at every site)

The graph is the same at every site, and a selection is an array `C` with eight bits for each left vertex of each site.
A right vertex has at most 64 edges, so it takes a bounded number of gates to test that no two of them collide. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G J : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] {n : ℕ}
  (target : J → Fin 8 → Fin n) (offset : J → Fin 8 → G)

/-- The edges into a right vertex. -/
def incoming (r : Fin n) : Finset (J × Fin 8) := univ.filter fun e => target e.1 e.2 = r

/-- No two left vertices select edges into the same right vertex of site 0. The edge `e` comes from the site
`-offset e`. -/
def MatchingHere (C : G → J → Word 8) : Prop :=
  ∀ r, ∀ e ∈ incoming target r, ∀ e' ∈ incoming target r,
    C (-offset e.1 e.2) e.1 e.2 = 1 ∧ C (-offset e'.1 e'.2) e'.1 e'.2 = 1 →
      e.1 = e'.1 ∧ offset e.1 e.2 = offset e'.1 e'.2

/-- A selection is a matching if it looks like one from every site. -/
theorem matching_iff (C : G → J → Word 8) :
    IsMatching (lift target offset) (fun v => C v.2 v.1) ↔ ∀ a, MatchingHere target offset fun b => C (b + a) := by
  simp only [MatchingHere, incoming, mem_filter, mem_univ, true_and]
  constructor
  · intro h a r e he e' he' selected
    simpa using h (e.1, -offset e.1 e.2 + a) e.2 (e'.1, -offset e'.1 e'.2 + a) e'.2 selected.1 selected.2
      (Prod.ext (he.trans he'.symm) (by simp only [lift]; abel))
  · rintro h ⟨j, a⟩ i ⟨j', a'⟩ i' selected selected' same
    obtain ⟨vertex, site⟩ : target j i = target j' i' ∧ a + offset j i = a' + offset j' i' := Prod.mk.inj same
    obtain ⟨first, second⟩ : j = j' ∧ offset j i = offset j' i' := h (a + offset j i) _ (j, i) vertex (j', i') rfl
      ⟨by rwa [add_comm a, neg_add_cancel_left], by rwa [site, add_comm a', neg_add_cancel_left]⟩
    exact Prod.ext first (add_right_cancel (second ▸ site))

variable {target} (degree : ∀ r, (incoming target r).card ≤ 64)
include degree

/-- A right vertex takes three gates for each pair of its edges, and `64 * (64 * 3 + 1) + 1 = 12353` in all. -/
theorem matchingHere_circ : HasCirc (MatchingHere target offset) (n * 12353) := by
  refine (Circ.all (s := 12352) fun r => ?_).mono (by simp)
  gates
  linarith [degree r, Nat.mul_le_mul (degree r) (degree r)]

/-- Suppose that `s` gates tell whether a left vertex is `marked`. Then the sign of a selection for the set of marked
vertices is an array count, with a bounded number of further gates for each vertex. -/
theorem isArrayCount_selectionSign {Δ : Type} [Bits Δ] (A : Translations G Δ) {marked : J → Δ → Prop} {s : ℕ}
    (circuit : ∀ j, HasCirc (marked j) s) : IsArrayCount (A.withArray (J → Word 8))
      (fun x => selectionSign (lift target offset) (fun v => marked v.1 (A.act v.2 x.1)) fun v => x.2 v.2 v.1)
      (n * 12353 + Fintype.card J * (s + 100) + 3) := by
  -- The selection is a matching, with edges at exactly the marked vertices.
  have valid := IsArrayCount.test (A.withArray (J → Word 8)) (s := n * 12353 + Fintype.card J * (s + 18 + 1) + 1)
    (P := fun x => MatchingHere target offset x.2 ∧ ∀ j, marked j x.1 ↔ x.2 0 j ≠ 0)
    (Circ.and ((matchingHere_circ offset degree).comp_proj IsProj.id.snd) (Circ.all (s := s + 18) fun j => by gates))
  -- Every left vertex contributes a sign.
  have signs := IsArrayCount.values (A.withArray (J → Word 8)) (σ := fun x j => (1, selectionParity (x.2 0 j)))
    (HasCirc.pi_const (s := 79) fun j => by unfold selectionParity; gates)
  refine ((valid.mul signs).congr fun x => ?_).mono (le_of_eq (by ring))
  simp only [selectionSign, matching_iff, prod_act, arrays_act, zero_add, signedValue_one, forall_and, Prod.forall]
  rw [Fintype.prod_prod_type, prod_comm, forall_comm (α := J)]

end Superlinear
