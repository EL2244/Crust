import MinRankToLPN.Factors.Rules
import Shared.LinearAlgebra.Subspaces

/-!
# Thin spaces

Our pads have remainders that lie, along their last mode, in a thin space. Most of such a space vanishes on a large subspace of
*binary* vectors, from which the secret will be taken. What is left has a tiny dimension over the field.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {X ι K : Type} [Fintype X] [Fintype ι] {n n' v w w' : ℕ}

/-- The subspace `V` is cut out by at most `n` linear conditions. -/
def CodimLE (V : Submodule F2 (X → F2)) (n : ℕ) : Prop := card X ≤ finrank F2 V + n

theorem CodimLE.le_finrank_inf {V W : Submodule F2 (X → F2)} (h : CodimLE W n) (large : v + n ≤ finrank F2 V) :
    v ≤ finrank F2 (V ⊓ W : Submodule F2 (X → F2)) := by
  have := Submodule.finrank_add_finrank_le_finrank_inf_add V W
  rw [finrank_fintype_fun_eq_card] at this
  unfold CodimLE at h
  omega

theorem CodimLE.inf {V W : Submodule F2 (X → F2)} (h : CodimLE V n) (h' : CodimLE W n') : CodimLE (V ⊓ W) (n + n') := by
  have := Submodule.finrank_add_finrank_le_finrank_inf_add V W
  rw [finrank_fintype_fun_eq_card] at this
  unfold CodimLE at *
  omega

theorem codimLE_perp {J : Submodule F2 (X → F2)} (h : finrank F2 J ≤ n) : CodimLE J.perp n := by
  have := Submodule.finrank_add_finrank_perp J
  unfold CodimLE
  omega

/-- The common zeros of a list of linear forms. -/
theorem exists_zeros (U : X → ι → F2) : ∃ V, CodimLE V (card ι) ∧ ∀ x ∈ V, codeword U x = 0 :=
  ⟨_, codimLE_perp (finrank_range_le_card (R := F2) fun k i => U i k), fun x hx => funext fun k => by
    rw [codeword_at, codeword_eq_dotProduct]
    exact Submodule.mem_perp_span.1 hx _ ⟨k, rfl⟩⟩

variable [Field K] [Algebra F2 K]

variable (K) in
/-- The linear forms over `K` that vanish on the binary subspace `V`. -/
def vanishingOn (V : Submodule F2 (X → F2)) : Submodule K (X → K) where
  carrier := {f | ∀ y ∈ V, codeword f y = 0}
  zero_mem' y _ := codeword_zero_left y
  add_mem' hf hg y hy := by rw [codeword_add_left, hf y hy, hg y hy, add_zero]
  smul_mem' c f hf y hy := (map_codeword (.mulLeft c) f y).symm.trans (by rw [hf y hy, map_zero])

theorem vanishingOn_anti {V W : Submodule F2 (X → F2)} (h : V ≤ W) : vanishingOn K W ≤ vanishingOn K V :=
  fun _ hf y hy => hf y (h hy)

/-- On some binary subspace of codimension `n`, the forms in `N` span at most `w` dimensions. -/
def IsThin (N : Submodule K (X → K)) (n w : ℕ) : Prop :=
  ∃ (V : Submodule F2 (X → F2)) (J : Submodule K (X → K)), CodimLE V n ∧ finrank K J ≤ w ∧ N ≤ vanishingOn K V ⊔ J

namespace IsThin
variable {N N' : Submodule K (X → K)}

theorem mono (h : IsThin N n w) (hn : n ≤ n') (hw : w ≤ w') : IsThin N n' w' :=
  let ⟨V, J, hV, hJ, le⟩ := h
  ⟨V, J, le_trans hV (by omega), hJ.trans hw, le⟩

theorem of_codimLE {V : Submodule F2 (X → F2)} (h : CodimLE V n) : IsThin (vanishingOn K V) n 0 :=
  ⟨V, ⊥, h, by simp, le_sup_left⟩

theorem of_finrank (h : finrank K N ≤ w) : IsThin N 0 w := ⟨_, N, codimLE_perp (J := ⊥) (by simp), h, le_sup_right⟩

theorem sup (h : IsThin N n w) (h' : IsThin N' n' w') : IsThin (N ⊔ N') (n + n') (w + w') := by
  obtain ⟨V, J, hV, hJ, le⟩ := h
  obtain ⟨V', J', hV', hJ', le'⟩ := h'
  exact ⟨V ⊓ V', J ⊔ J', hV.inf hV', (Submodule.finrank_add_le_finrank_add_finrank J J').trans (by omega),
    sup_le (le.trans (sup_le_sup (vanishingOn_anti inf_le_left) le_sup_left))
      (le'.trans (sup_le_sup (vanishingOn_anti inf_le_right) le_sup_right))⟩

theorem finset_sup {ι : Type} {N : ι → Submodule K (X → K)} (h : ∀ i, IsThin (N i) n w) (s : Finset ι) :
    IsThin (s.sup N) (s.card * n) (s.card * w) := by
  induction s using Finset.cons_induction with
  | empty => exact (of_finrank (N := ⊥) (w := 0) (by simp)).mono (Nat.zero_le _) (Nat.zero_le _)
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.card_cons]
    exact ((h i).sup ih).mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)

end IsThin

end MinRankToLPN.Factors
