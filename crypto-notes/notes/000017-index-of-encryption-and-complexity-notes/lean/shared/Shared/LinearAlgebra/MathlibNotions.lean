import Shared.LinearAlgebra.Tensors

/-! # Tensor rank in Mathlib's terms -/

open Finset
namespace Shared

open Holor in
/-- The rank agrees with Mathlib's CP rank of an array whose indices are lists of numbers. -/
theorem tensorRank_eq_cprank {R : Type} [CommRing R] {l m n : ℕ} (x : Holor R [l, m, n]) :
    tensorRank (fun (i : Fin l) (j : Fin m) (k : Fin n) => x ⟨[i, j, k], by simp⟩) = x.cprank := by
  classical
  refine le_antisymm (tensorRank_le_iff.2 ?_) ?_
  · have h : CPRankMax x.cprank x := Nat.find_spec (p := (CPRankMax · x)) _
    generalize x.cprank = r at h
    induction r generalizing x with
    | zero => cases h; exact ⟨0, 0, 0, fun _ _ _ => rfl⟩
    | succ r ih =>
      obtain _ | ⟨_, y, z, hy, hz⟩ := h
      obtain _ | ⟨u, _, _ | ⟨v, _, _ | ⟨w, e, -⟩⟩⟩ := hy
      obtain ⟨a, b, c, h⟩ := ih z hz
      refine ⟨Fin.cons (fun i => u ⟨[i], by simp⟩) a, Fin.cons (fun j => v ⟨[j], by simp⟩) b,
        Fin.cons (fun k => w ⟨[k], by simp⟩ * e ⟨[], .nil⟩) c, fun i j k => ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← h, _root_.mul_assoc]
      rfl
  · obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank fun (i : Fin l) (j : Fin m) (k : Fin n) => x ⟨[i, j, k], by simp⟩
    let vec {d : ℕ} (v : Fin d → R) : Holor R [d] := fun t => if h : t.1.headI < d then v ⟨_, h⟩ else 0
    let y s : Holor R [l, m, n] := (vec (a s)).mul ((vec (b s)).mul ((vec (c s)).mul (ds₂ := []) fun _ => 1))
    have e : ∑ s, y s = x := by
      funext ⟨t, ht⟩
      obtain _ | ⟨hi, _ | ⟨hj, _ | ⟨hk, ⟨⟩⟩⟩⟩ := ht
      refine (Finset.sum_apply _ _ _).trans ((sum_congr rfl fun s _ => ?_).trans (h ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩).symm)
      rw [_root_.mul_assoc]
      exact congrArg₂ (· * ·) (dite_eq_left hi) (congrArg₂ (· * ·) (dite_eq_left hj) ((mul_one _).trans (dite_eq_left hk)))
    have := cprankMax_sum univ y fun s _ => cprankMax_1 (.cons _ _ (.cons _ _ (.cons _ _ (.nil _))))
    rw [e, card_univ, Fintype.card_fin, mul_one] at this
    exact Nat.find_min' _ this

end Shared
