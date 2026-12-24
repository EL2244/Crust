import EKEX.Definitions.Commitments
import EKEX.Cost.Echelon
import Shared.Algebra.Codes.Dual

/-! # Moves carry openings along

The parties apply moves to commitments, without knowing an opening. Here we check that the result is the commitment to the
moved opening, on a code that depends only on the old code. -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {p : ℕ} [Modulus p] {I J K : Type}

instance pairCoordinates (g : ℕ) : Coordinates (Fin g × Bool) where
  card := g * 2
  equiv := ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

section push
variable [Fintype I] [Fintype J] [Fintype K] {L : (I → ZMod p) →ₗ[ZMod p] J → ZMod p} {C : Code p I}

/-- The code after a move whose linear part is `L`. -/
def push (L : (I → ZMod p) →ₗ[ZMod p] J → ZMod p) (C : Code p I) : Code p J := LinearCode.dual (Submodule.map L C.dual)

/-- It is the preimage of the code under the transpose of `L`. -/
theorem mem_push {c : J → ZMod p} {c' : I → ZMod p} (transpose : ∀ x, L x ⬝ᵥ c = x ⬝ᵥ c') : c ∈ push L C ↔ c' ∈ C := by
  rw [LinearCode.mem_iff_forall_dual (C := C)]
  exact ⟨fun h x hx => transpose x ▸ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact (transpose x).trans (h x hx)⟩

theorem push_push (M : (J → ZMod p) →ₗ[ZMod p] K → ZMod p) : push M (push L C) = push (M ∘ₗ L) C := by
  rw [push, push, push, LinearCode.dual_dual, Submodule.map_comp]

@[simp] theorem push_id : push LinearMap.id C = C := by rw [push, Submodule.map_id, LinearCode.dual_dual]

end push

variable [Coordinates I] [Coordinates J] {C : Code p I} {y z : I → ZMod p}

theorem commit_eq_iff : commit C y = commit C z ↔ y - z ∈ C.dual := by
  simp only [commit, Commitment.mk.injEq, true_and, echelon_mulVec_eq_iff]

theorem mem_coset : y ∈ (commit C z).coset ↔ y - z ∈ C.dual := commit_eq_iff

theorem ofCoset_eq {A : Set (I → ZMod p)} (h : ∀ y, y ∈ A ↔ y - z ∈ C.dual) : Commitment.ofCoset A = commit C z := by
  have mem : z ∈ A := (h z).2 (by simp)
  have span : vectorSpan (ZMod p) A = C.dual := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => Submodule.subset_span ⟨x + z, (h _).2 (by simpa), z, mem, by simp⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa using C.dual.sub_mem ((h a).1 ha) ((h b).1 hb)
  rw [Commitment.ofCoset, span, LinearCode.dual_dual, commit_eq_iff, ← h]
  exact Classical.epsilon_spec (p := (· ∈ A)) ⟨z, mem⟩

theorem map_commit {f : (I → ZMod p) → J → ZMod p} (L : (I → ZMod p) →ₗ[ZMod p] J → ZMod p) (affine : ∀ x, f x = L x + f 0) :
    (commit C z).map f = commit (push L C) (f z) := by
  have sub (x) : f x - f z = L (x - z) := by rw [affine x, affine z, map_sub, add_sub_add_right_eq_sub]
  refine ofCoset_eq fun y => ?_
  rw [push, LinearCode.dual_dual]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_coset.1 hx, (sub x).symm⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x + z, mem_coset.2 (by simpa using hx), sub_left_inj.1 ((sub _).trans (by rw [add_sub_cancel_right, e]))⟩

theorem mem_dual_restrict {C : Code p (J ⊕ I)} : y ∈ (C.restrict Sum.inr).dual ↔ Sum.elim (0 : J → ZMod p) y ∈ C.dual := by
  have dot (c : J ⊕ I → ZMod p) : c ⬝ᵥ Sum.elim (0 : J → ZMod p) y = c ∘ Sum.inr ⬝ᵥ y := by simp [dotProduct, Fintype.sum_sum_type]
  exact ⟨fun h c hc => (dot c).trans (h _ ⟨c, hc, rfl⟩), by rintro h _ ⟨c, hc, rfl⟩; exact (dot c).symm.trans (h c hc)⟩

theorem delete_commit (C : Code p (J ⊕ I)) (t : J → ZMod p) :
    (commit C (Sum.elim t z)).delete t = commit (C.restrict Sum.inr) z :=
  ofCoset_eq fun y => by rw [Set.mem_ofPred_eq, mem_coset, mem_dual_restrict, ← Sum.elim_sub_sub, sub_self]

/-- The echelon basis extends entries `α` on the first coordinates to the codeword that vanishes on the later pivots. -/
theorem echelon_extends {L : Code p (J ⊕ I)} {α : J → ZMod p} (mem : Sum.elim α y ∈ L)
    (reduced : ∀ c j, Sum.elim (0 : J → ZMod p) c ∈ L → LeadsAt c j → y j = 0) : (α ᵥ* of fun i j => echelon L (.inl i) (.inr j)) = y := by
  have : representative L (Sum.elim α 0) = Sum.elim (0 : J → ZMod p) (-y) := by
    refine representative_eq_iff.2 ⟨?_, ?_⟩
    · rw [show Sum.elim (0 : J → ZMod p) (-y) - Sum.elim α 0 = -Sum.elim α y by ext (_ | _) <;> simp]
      exact L.neg_mem mem
    · rintro (j | j) pivot
      · rfl
      obtain ⟨c, hc, ne, zero⟩ := echelon_pivot_iff.1 pivot
      have same : Sum.elim (0 : J → ZMod p) (c ∘ Sum.inr) = c := by
        ext (i | i)
        exacts [(zero (.inl i) (position_inl_lt_inr i j)).symm, rfl]
      exact neg_eq_zero.2 (reduced _ j (same.symm ▸ hc) ⟨ne, fun i lt => zero (.inr i) (by simpa using lt)⟩)
  ext j
  simpa [representative, vecMul, dotProduct, Fintype.sum_sum_type] using congrFun this (.inr j)

end EKEX.Run
