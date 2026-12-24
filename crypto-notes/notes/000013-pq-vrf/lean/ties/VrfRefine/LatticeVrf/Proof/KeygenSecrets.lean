import VrfRefine.LatticeVrf.Proof.KeysBase
import Vrf.Lattice.Proof.Gaps.Attempt
/-! # The secrets of a seed -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem blocks_flat {ty} (r n) (l : List (Elt ty)) (a : Fin r) (i : Fin n) (u : Fin 256) :
    blocks r n l a i u = co l (256 * (n * a + i) + u) := vec_co (n * a + i + 1) l (Fin.last _) u
theorem blocks_piece {ty r n m} {l : List (Elt ty)} {f : ℕ → ℤ} {k k'} (h : ∀ j < 256 * m, co l j = f (k' + j)) (e : m = r * n)
    (e' : k' = k) : blocks r n l = Blocks.of r n f k := by
  funext a i; ext u
  have : n * a.val + i.val < r * n := by have := a.isLt; have := i.isLt; nlinarith
  rw [blocks_flat, h _ (by have := u.isLt; omega), Blocks.of_apply, e']; congr 1; ring
theorem vec_piece {ty n m} {l : List (Elt ty)} {f : ℕ → ℤ} {k k'} (h : ∀ j < 256 * m, co l j = f (k' + j)) (e : m = n)
    (e' : k' = k) : vec n l = Vec.of n f k := by subst e e'; exact vec_eq_of h
theorem elements_copy (s : Slice Poly) :
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize core.clone.CloneI32) s ⦃ v => v.val = s.val ⦄ :=
  WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun x _ => clone_elt (inst := core.clone.CloneI32) (fun _ => rfl) x) fun _ e => by rw [e]; rfl
/-- n elements with the coefficients f k, f (k + 1), .. -/
def Piece (f : ℕ → ℤ) (n k : ℕ) (l : List Poly) : Prop := Tern n l ∧ ∀ j < 256 * n, co l j = f (k + j)
theorem Piece.slice {f m l} (h : Piece f m 0 l) {a b n : ℕ} (e : b = a + n) (hb : b ≤ m) : Piece f n (256 * a) (l.slice a b) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hl : (l.slice a b).length = n := by simp [List.slice]; omega
  have c (j) (hj : j < 256 * n) : co (l.slice a b) j = co l (256 * a + j) := by
    rw [co, co, List.getElem!_slice _ _ _ _ (by omega), show (256 * a + j) / 256 = a + j / 256 by omega,
      show (256 * a + j) % 256 = j % 256 by omega]
  refine ⟨⟨hl, within_iff.2 fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [c j (by omega)]; exact within_iff.1 h2 _ (by omega)
  · rw [c j hj, h3 _ (by omega), zero_add]
/-- The elements taken before s_i and before e_(i + 1). -/
def beforeS (i : ℕ) : ℕ := [0, 0, 4, 13, 22, 31, 40, 76][i]!
def beforeE (i : ℕ) : ℕ := [76, 100, 136, 172, 208, 244, 316, 324][i]!
theorem new_loop0_spec {f w} (T : alloc.vec.Vec Poly) (h : Piece f 324 0 T.val) (s) (ls : s.val.length = 1) (h0 : Piece w 3 0 s.val[0]!.val) :
    keys.Secrets.new_loop0 ⟨1#usize, 7#usize⟩ s T 0#usize ⦃ s n => n.val = 76 ∧ s.val.length = 7 ∧
      ∀ j < 7, Piece (if j = 0 then w else f) (colsOf j) (256 * beforeS j) s.val[j]!.val ⦄ := by
  unfold keys.Secrets.new_loop0
  refine span_loop stepsSize _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec Poly) × Usize) => x.2.val = beforeS i ∧ x.1.val.length = i ∧
    ∀ j < i, Piece (if j = 0 then w else f) (colsOf j) (256 * beforeS j) x.1.val[j]!.val) _ _ _ _
    ⟨rfl, ls, fun j hj => by obtain rfl : j = 0 := by simpa using hj
                             exact h0⟩ ?_ ?_
  · rintro i it it' ⟨s, n⟩ hi' hi en ⟨hn, ls, hs⟩
    have hi : i.val < 7 := hi
    have hi' : 1 ≤ i.val := hi'
    dsimp only at hn ls hs
    have : beforeS (i.val + 1) = beforeS i.val + colsOf i.val ∧ beforeS (i.val + 1) ≤ 76 :=
      (by decide : ∀ i < 7, 1 ≤ i → beforeS (i + 1) = beforeS i + colsOf i ∧ beforeS (i + 1) ≤ 76) _ hi hi'
    have := h.1.1
    unfold keys.Secrets.new_loop0.body
    simp only [en, bind_tc_ok]
    step with ranks_spec as ⟨r, hr⟩
    step as ⟨m, hm⟩
    step as ⟨x, hx⟩
    step with elements_copy as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    step with ranks_spec as ⟨r', hr'⟩
    step as ⟨m', hm'⟩
    refine .inl ⟨_, rfl, by dsimp only; omega, by simp [hs', ls], hs' ▸ forall_push
      (P := fun j (v : alloc.vec.Vec Poly) => Piece (if j = 0 then w else f) (colsOf j) (256 * beforeS j) v.val) ls hs ?_⟩
    rw [if_neg (by omega), hv, hx, ← hn]
    exact h.slice (by omega) (by omega)
  · rintro it it' ⟨s, n⟩ en h
    unfold keys.Secrets.new_loop0.body
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem new_loop1_spec {f} (T : alloc.vec.Vec Poly) (h : Piece f 324 0 T.val) (n : Usize) (hn : n.val = 76) :
    keys.Secrets.new_loop1 ⟨0#usize, 7#usize⟩ T n (alloc.vec.Vec.new _) ⦃ e => e.val.length = 7 ∧
      ∀ j < 7, Piece f (rowsOf j) (256 * beforeE j) e.val[j]!.val ⦄ := by
  unfold keys.Secrets.new_loop1
  refine index_loop _ (fun i (x : Usize × alloc.vec.Vec (alloc.vec.Vec Poly)) => x.1.val = beforeE i ∧ x.2.val.length = i ∧
    ∀ j < i, Piece f (rowsOf j) (256 * beforeE j) x.2.val[j]!.val) _ _ _ _ (by simp) ⟨hn, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨n, s⟩ hi en ⟨hn, ls, hs⟩
    have hi : i.val < 7 := hi
    dsimp only at hn ls hs
    have : beforeE (i.val + 1) = beforeE i.val + rowsOf i.val ∧ beforeE (i.val + 1) ≤ 324 :=
      (by decide : ∀ i < 7, beforeE (i + 1) = beforeE i + rowsOf i ∧ beforeE (i + 1) ≤ 324) _ hi
    have := h.1.1
    unfold keys.Secrets.new_loop1.body
    simp only [en, bind_tc_ok]
    step with shapes_spec as ⟨r, hr⟩
    step as ⟨m, hm⟩
    step as ⟨x, hx⟩
    step with elements_copy as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    step with shapes_spec as ⟨r', hr'⟩
    step as ⟨m', hm'⟩
    refine ⟨_, rfl, by dsimp only; omega, by simp [hs', ls], hs' ▸ forall_push
      (P := fun j (v : alloc.vec.Vec Poly) => Piece f (rowsOf j) (256 * beforeE j) v.val) ls hs ?_⟩
    rw [hv, hx, ← hn]
    exact h.slice (by omega) (by omega)
  · rintro it it' ⟨n, s⟩ en h
    unfold keys.Secrets.new_loop1.body
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h.2⟩
variable [X : Ext] {g : Oracle} (V : Views X g)
include V in
theorem secrets_new_spec (seed : Word) : keys.Secrets.new seed ⦃ s => IsSecrets s (keyOf g (fixed 32 seed.val)).S ⦄ := by
  unfold keys.Secrets.new
  simp only [hash.xof, hash.SECRETS, params.FIRST_SECRET_WEIGHT, ring.DEGREE, sample.PLACE_BYTES, keys.TERNARY_ELEMENTS]
  step as ⟨x, hx⟩
  step with V.xof _ _ as ⟨s, hs⟩
  rw [hx, Array.val_to_slice, ← ofFn_fixed 32 _ seed.property] at hs
  step with ranks_spec as ⟨r, hr⟩
  obtain rfl : r = 3#usize := UScalar.eq_of_val_eq hr
  step with fixed_weight_spec V s _ hs as ⟨v, s', hs', tv, hv⟩
  step as ⟨l, hl⟩
  step with ranks_spec as ⟨r, hr⟩
  have hr : r.val = 3 := hr
  step as ⟨i, hi⟩
  step as ⟨used, hu⟩
  have hu : used.val = 18432 := by omega
  step with ternary_spec V s' _ 324#usize used (hu ▸ hs') (by simp) (by omega) as ⟨T, _, tT, hT⟩
  rw [show used.val = cat1.afterWeight from hu] at hT
  have hT : Piece _ 324 0 T.val := ⟨tT, fun j hj => (hT j hj).trans (by rw [zero_add])⟩
  step with new_loop0_spec T hT l (by simp [hl]) ⟨by simpa [hl] using tv, fun j hj => by
    rw [hl]; exact (hv j hj).trans (by rw [zero_add])⟩ as ⟨S, n, hn, lS, hS⟩
  step with new_loop1_spec T hT n hn as ⟨E, lE, hE⟩
  have h1 (j) (hj : j + 1 < 7) := if_neg j.succ_ne_zero ▸ (hS _ hj).2
  have c : ∀ i < 7, [24, 36, 36, 36, 36, 72, 8][i]! = rowsOf i := by decide
  refine ⟨lS, lE, fun i hi => (hS i hi).1, fun i hi => c i hi ▸ (hE i hi).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Gaps.inner_draw (P := cat1) (by decide) _⟩ <;> dsimp only [keyOf, Secrets.draw]
  exacts [vec_piece (hS 0 (by omega)).2 rfl rfl, vec_piece (h1 0 (by omega)) rfl rfl, vec_piece (h1 1 (by omega)) rfl rfl,
    vec_piece (h1 2 (by omega)) rfl rfl, vec_piece (h1 3 (by omega)) rfl rfl, vec_piece (h1 4 (by omega)) rfl rfl,
    vec_piece (h1 5 (by omega)) rfl rfl, blocks_piece (hE 0 (by omega)).2 rfl rfl, blocks_piece (hE 1 (by omega)).2 rfl rfl,
    blocks_piece (hE 2 (by omega)).2 rfl rfl, blocks_piece (hE 3 (by omega)).2 rfl rfl, blocks_piece (hE 4 (by omega)).2 rfl rfl,
    blocks_piece (hE 5 (by omega)).2 rfl rfl, blocks_piece (hE 6 (by omega)).2 rfl rfl]
end VrfRefine.LatticeVrf
