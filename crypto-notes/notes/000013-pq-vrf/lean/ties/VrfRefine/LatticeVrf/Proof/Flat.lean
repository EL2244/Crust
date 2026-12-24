import VrfRefine.LatticeVrf.Proof.Abs
/-! # Vectors read coefficient by coefficient -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
variable {ty : IScalarTy}
theorem vec_co (n) (l : List (Elt ty)) (i : Fin n) (u : Fin 256) : vec n l i u = co l (256 * i + u) := by
  have := u.isLt
  simp only [vec, poly, co, Digest.Poly.of_apply]
  rw [show (256 * i.val + u.val) / 256 = i.val by omega, show (256 * i.val + u.val) % 256 = u.val by omega]
theorem vec_eq_of {n} {l : List (Elt ty)} {f : ℕ → ℤ} {k} (h : ∀ j < 256 * n, co l j = f (k + j)) : vec n l = Vec.of n f k := by
  funext i; ext u; have := u.isLt; have := i.isLt
  rw [vec_co, h _ (by omega)]; simp only [Vec.of, Digest.Poly.of_apply, add_assoc]
theorem within_iff {lo hi} {l : List (Elt ty)} : Within lo hi l ↔ ∀ j < 256 * l.length, lo ≤ co l j ∧ co l j ≤ hi := by
  refine ⟨fun h j hj => h (j / 256) (by omega) (j % 256) (by omega), fun h i hi n hn => ?_⟩
  have := h (256 * i + n) (by omega)
  simp only [co] at this
  rwa [show (256 * i + n) / 256 = i by omega, show (256 * i + n) % 256 = n by omega] at this
/-- Writing coefficient k. -/
theorem co_set (l : List (Elt ty)) (k : ℕ) (hk : k < 256 * l.length) (i n : Usize) (hi : i.val = k / 256) (hn : n.val = k % 256)
    (x : IScalar ty) (j : ℕ) : co (l.set i.val (l[i.val]!.set n x)) j = if j = k then x.val else co l j := by
  have h1 : i.val < l.length := by omega
  have h2 : n.val < l[i.val].val.length := by have : l[i.val].val.length = 256 := l[i.val].property; omega
  simp only [co]
  by_cases e : j / 256 = i.val
  · by_cases e' : j % 256 = n.val
    · rw [if_pos (by omega), e, e']; simp [h1, List.getElem?_set_self h2]
    · rw [if_neg (by omega), e]; simp [h1, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e')]
  · rw [if_neg (by omega)]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
end VrfRefine.LatticeVrf
