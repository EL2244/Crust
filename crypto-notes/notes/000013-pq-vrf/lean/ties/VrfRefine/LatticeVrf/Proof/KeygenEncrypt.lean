import VrfRefine.LatticeVrf.Proof.KeysBase
import VrfRefine.LatticeVrf.Proof.Parts
import Vrf.Lattice.Proof.Bytes.Coef
/-! # The layers that key generation computes -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem scale_loop_spec (f : Poly) (hf : In (-1) 1 f) (c : I32) (h0 : 0 ≤ c.val) (h1 : c.val ≤ 2 ^ 25) :
    keys.Secrets.message_loop ⟨0#usize, 256#usize⟩ f c ⦃ m => poly m = coef (c.val * ·) (poly f) ∧ In (-2 ^ 25) (2 ^ 25) m ⦄ := by
  unfold keys.Secrets.message_loop
  refine WP.spec_mono (fill_loop _ (fun j (x : I32) => x.val = c.val * f.val[j]!.val) _ _ _ (by simp) le_rfl ?_ ?_) fun m ⟨h, _⟩ =>
    ⟨Digest.Poly.ext fun u => h u (Nat.zero_le _) u.isLt, fun n hn => ?_⟩
  · intro i it it' x _ hi en _ h
    have hi : i.val < 256 := hi
    unfold keys.Secrets.message_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [← getElem!_pos, h _ (.inr le_rfl)] at ha
    have := hf _ hi
    rw [← ha] at this
    have : -2 ^ 25 ≤ a.val * c.val ∧ a.val * c.val ≤ 2 ^ 25 := by constructor <;> nlinarith
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    exact ⟨b, by rw [hb, ha, mul_comm], by rw [hy]⟩
  · intro it it' x en
    unfold keys.Secrets.message_loop.body
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · have := hf n hn
    rw [h n (Nat.zero_le _) hn]; constructor <;> nlinarith
/-- Block d of the message of layer i + 1, on an element f of its secret. -/
def msgOf (i d : ℕ) (f : R) : R :=
  if i < 2 then coef (2 ^ ([15, 20][i]! - (d + 1) * [2, 4][i]!) * ·) f
  else if i < 6 then coef (2 ^ 25 * ·) (part [1, 4, 16, 64][i - 2]! [4, 4, 4, 2][i - 2]! d f) else 0
theorem message_spec (s : keys.Secrets) (i row : Usize) (hi : i.val < 7) (hr : row.val < rowsOf i.val) (ls : s.s.val.length = 7)
    (ts : ∀ j < 7, Tern (colsOf j) s.s.val[j]!.val) : s.message i row ⦃ m =>
      poly m = msgOf i.val (row.val / colsOf (i.val + 1)) (poly s.s.val[i.val + 1]!.val[row.val % colsOf (i.val + 1)]!) ∧
        In (-2 ^ 25) (2 ^ 25) m ⦄ := by
  have z (n) (hn : n < 256) : (Array.repeat 256#usize 0#i32).val[n]! = 0#i32 := by
    rw [Array.repeat_val, List.getElem!_replicate _ (by simpa using hn)]
  unfold keys.Secrets.message
  simp only [ring.DEGREE, params.SCALE_BITS]
  split
  swap
  · refine (WP.spec_ok _).2 ⟨?_, fun n hn => by rw [z n hn]; decide⟩
    rw [msgOf, if_neg (by scalar_tac), if_neg (by scalar_tac)]
    exact Digest.Poly.ext fun u => by rw [poly, Digest.Poly.of_apply, z u u.isLt]; rfl
  have hi : i.val < 6 := by scalar_tac
  step as ⟨j, hj⟩
  step with ranks_spec as ⟨n, hn⟩
  have := (sizes j.val (by omega)).2.1
  step as ⟨d, hd⟩
  step as ⟨j', hj'⟩
  step as ⟨v, hv⟩
  step as ⟨k, hk⟩
  obtain ⟨lv, bv⟩ := ts j'.val (by omega)
  rw [← getElem!_pos] at hv
  rw [← hv] at lv bv
  have : k.val < v.val.length := by rw [hk, lv, hj', hn, hj]; exact Nat.mod_lt _ (hj ▸ this)
  step as ⟨f, hf⟩
  rw [← getElem!_pos] at hf
  have bf := hf ▸ bv _ this
  rw [← hj, ← hn, ← hd, ← hk, hj, ← hj', ← hv, ← hf]
  rw [hn, hj] at hd
  refine WP.spec_bind (Pₘ := fun (x : Poly × U32) => In (-1) 1 x.1 ∧ x.2.val ≤ 25 ∧
    msgOf i.val d.val (poly f) = coef (2 ^ x.2.val * ·) (poly x.1)) ?_ ?_
  · split
    · have hi : i.val < 2 := by scalar_tac
      have : ∀ i < 2, let L := params.STRETCH_LAYERS.val[i]!; L.modulus_bits.val = [15, 20][i]! ∧ L.base_bits.val = [2, 4][i]! ∧
          L.modulus_bits.val ≤ 25 ∧ ∀ r < rowsOf i, r / colsOf (i + 1) < 6 ∧ (r / colsOf (i + 1) + 1) * L.base_bits.val ≤ L.modulus_bits.val := by
        unfold params.STRETCH_LAYERS; decide +kernel
      step as ⟨L, hL⟩
      obtain ⟨h1, h2, h3, h4⟩ := this _ hi
      obtain ⟨h4, h5⟩ := h4 _ hr
      rw [← getElem!_pos] at hL
      rw [← hL] at h1 h2 h3 h5
      rw [← hd] at h4 h5
      step with UScalar.cast_inBounds_spec as ⟨a, ha⟩
      step as ⟨b, hb⟩
      rw [← ha, ← hb] at h5
      step as ⟨c, hc⟩
      step as ⟨e, he⟩
      exact ⟨bf, by omega, by rw [msgOf, if_pos hi, he, hc, hb, ha, h1, h2]⟩
    · have hi' : ¬ i.val < 2 := by scalar_tac
      have : ∀ i < 4, let L := params.FAN_LAYERS.val[i]!; L.stride.val = [1, 4, 16, 64][i]! ∧ L.radix.val = [4, 4, 4, 2][i]! ∧
          Fans L ∧ ∀ r < rowsOf (i + 2), r / colsOf (i + 2 + 1) < L.radix.val := by
        unfold params.FAN_LAYERS Fans; decide +kernel
      step as ⟨a, ha⟩
      step as ⟨L, hL⟩
      obtain ⟨h1, h2, h3, h4⟩ := this a.val (by omega)
      rw [show a.val + 2 = i.val by omega] at h4
      have h4 := h4 _ hr
      rw [← getElem!_pos] at hL
      rw [← hL] at h1 h2 h3 h4
      rw [← hd] at h4
      step with copy_part_spec L h3 f _ d 0#usize h4 (by simp; omega) as ⟨m, hm⟩
      have e (u : Fin 256) : m.val[u.val]!.val = part L.stride.val L.radix.val d.val (poly f) u := by
        rw [hm _ u.isLt, part_apply, z _ u.isLt]
        split_ifs with c
        · have : u.val + d.val * L.stride.val < 256 := by
            have := u.isLt
            simp only [Fans, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h3
            rcases h3 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e'] at c h4 ⊢ <;> omega
          rw [at'_of_lt _ this, zero_mul, Nat.sub_zero]; rfl
        · rfl
      refine ⟨fun n hn => ?_, by simp, ?_⟩
      · rw [e ⟨n, hn⟩, part_apply]
        split_ifs
        · exact at'_prop (p := fun x => -1 ≤ x ∧ x ≤ 1) (by decide) (fun u => bf u u.isLt) _
        · decide
      · rw [msgOf, if_neg hi', if_pos hi, ← ha, ← h1, ← h2]
        exact congrArg _ (Digest.Poly.ext fun u => (e u).symm)
  rintro ⟨m, sh⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  step as ⟨c, hc⟩
  have hc : c.val = 2 ^ sh.val := by
    rw [hc, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
    exact (by decide +kernel : ∀ k : ℕ, k ≤ 25 → ((1 : ℤ) <<< k).bmod (2 ^ 32) = 2 ^ k) _ h2
  rw [h3, ← hc]
  exact scale_loop_spec m h1 c (by rw [hc]; positivity) (by rw [hc]; exact pow_le_pow_right₀ (by norm_num) h2)

theorem row_spec (E : alloc.vec.Vec (alloc.vec.Vec Poly)) (i row : Usize) (hi : i.val < 7) (lE : E.val.length = 7)
    (hE : Tern (rowsOf i.val) E.val[i.val]!.val) (hr : row.val < rowsOf i.val) (m : Poly) (hm : In (-2 ^ 25) (2 ^ 25) m)
    (t : alloc.vec.Vec Res) (lt : t.val.length = rowsOf i.val) (S : ℕ → ℤ)
    (hS : ∀ n < 256, co t.val (256 * row.val + n) = S n % qq ∧ (i.val < 2 → |S n| ≤ 2 ^ 40)) :
    keys.Secrets.encrypt_loop0_loop0 ⟨0#usize, 256#usize⟩ E i t row m ⦃ r => r.val.length = rowsOf i.val ∧ ∀ k, co r.val k =
      if k / 256 = row.val then (m.val[k % 256]!.val + co E.val[i.val]!.val k - S (k % 256)) % modOf i.val else co t.val k ⦄ := by
  unfold keys.Secrets.encrypt_loop0_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec Res) => r.val.length = rowsOf i.val ∧ ∀ k, co r.val k = if k / 256 = row.val ∧ k % 256 < n
    then (m.val[k % 256]!.val + co E.val[i.val]!.val k - S (k % 256)) % modOf i.val else co t.val k) _ _ _ _ (Nat.zero_le _)
    ⟨lt, fun k => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro n it it' r hn en ⟨lr, h⟩
    have hn : n.val < 256 := hn
    have e1 : (256 * row.val + n.val) / 256 = row.val := by omega
    have e2 : (256 * row.val + n.val) % 256 = n.val := by omega
    unfold keys.Secrets.encrypt_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    rw [← getElem!_pos] at ha hv
    rw [← hv] at hE h ⊢
    have := hE.1
    step as ⟨x, hx⟩
    step as ⟨b, hb⟩
    have hb : b.val = co v.val (256 * row.val + n.val) := by rw [co, e1, e2, hb, hx, ← getElem!_pos, ← getElem!_pos]
    have := hb ▸ within_iff.1 hE.2 (256 * row.val + n.val) (by omega)
    have := ha ▸ hm _ hn
    step as ⟨c, hc⟩
    step with IScalar.cast_inBounds_spec as ⟨c', hc'⟩
    step as ⟨y, hy⟩
    step as ⟨p, hp⟩
    obtain ⟨s1, s2⟩ := hS _ hn
    have hp : p.val = S n.val % qq := by
      rw [← s1, ← (h (256 * row.val + n.val)).trans (if_neg (by omega)), co, e1, e2, hp, hy, ← getElem!_pos, ← getElem!_pos]
    unfold qq at hp
    step with centre_spec p (by omega) (by unfold qq; omega) as ⟨z, hz⟩
    unfold qq at hz
    have : -140737152811008 ≤ z.val ∧ z.val ≤ 140737152811008 := by split_ifs at hz <;> omega
    step as ⟨u, hu⟩
    refine WP.spec_bind (Pₘ := fun (w : I64) => w.val = (a.val + b.val - S n.val) % modOf i.val) ?_ fun w hw => ?_
    · split
      · have hi' : i.val < 2 := by scalar_tac
        have := abs_le.1 (s2 hi')
        obtain ⟨k, hk, ek⟩ := (by decide +kernel : ∀ i < 2, ∃ k < 64, (modOf i : ℤ) = 2 ^ k) _ hi'
        have := (sizes _ hi).2.2.2.2.1
        step with shapes_spec as ⟨sh, _, _, h3⟩
        unfold qq at this
        step as ⟨d, hd⟩
        rw [VrfRefine.LatticeVrf.Ntt.i64_and_low u d hk (by rw [hd, h3, ek]), ek, hu, hc', hc, show z.val = S n.val by split_ifs at hz <;> omega]
      · have : (modOf i.val : ℤ) = qq := (by decide +kernel : ∀ i < 7, ¬ i < 2 → (modOf i : ℤ) = qq) _ hi (by scalar_tac)
        refine WP.spec_mono (raise_spec u (by unfold qq; omega) (by unfold qq; omega)) fun w hw => ?_
        rw [hw, this]; unfold qq; split_ifs at hz <;> omega
    step as ⟨a', back, ha', hback⟩
    step as ⟨a'', ha''⟩
    refine ⟨_, rfl, by simpa [hback] using lr, fun k => ?_⟩
    simp only [hback, ha', ha'', alloc.vec.Vec.set_val_eq, ← getElem!_pos]
    rw [co_set _ (256 * row.val + n.val) (by omega) row n e1.symm e2.symm, h k]
    by_cases c : k = 256 * row.val + n.val
    · rw [if_pos c, if_pos (by omega), c, e2, hw, ha, hb]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' r en ⟨lr, h⟩
    unfold keys.Secrets.encrypt_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, lr, fun k => (h k).trans (if_congr (and_iff_left (Nat.mod_lt _ (by norm_num))) rfl rfl)⟩
/-- Row j of t_(i + 1). -/
def rowOf (s : keys.Secrets) (i : ℕ) (A : ℕ → ℕ → R) (j : ℕ) : R :=
  coef (· % modOf i) (msgOf i (j / colsOf (i + 1)) (poly s.s.val[i + 1]!.val[j % colsOf (i + 1)]!) + poly s.e.val[i]!.val[j]! -
    ∑ l ∈ Finset.range (colsOf i), A j l * poly s.s.val[i]!.val[l]!)
theorem encrypt_spec (s : keys.Secrets) (i : Usize) (hi : i.val < 7) (ls : s.s.val.length = 7) (le : s.e.val.length = 7)
    (ts : ∀ j < 7, Tern (colsOf j) s.s.val[j]!.val) (te : Tern (rowsOf i.val) s.e.val[i.val]!.val) {a A}
    (hA : IsMatrix a (rowsOf i.val) (colsOf i.val) A) (bA : ∀ j l u, |A j l u| ≤ modOf i.val) :
    s.encrypt i a ⦃ t => t.val.length = rowsOf i.val ∧ ∀ j < rowsOf i.val, poly t.val[j]! = rowOf s i.val A j ⦄ := by
  unfold keys.Secrets.encrypt keys.Secrets.encrypt_loop0
  step as ⟨v, hv⟩
  rw [← getElem!_pos] at hv
  obtain ⟨lv, bv⟩ := hv ▸ ts _ hi
  step with product_matrix_spec hA v.deref (by simpa using lv) as ⟨t, lt, _, ht⟩
  step with shapes_spec as ⟨sh, h1⟩
  rw [deref_val] at ht
  refine index_loop _ (fun n (r : alloc.vec.Vec Res) => r.val.length = rowsOf i.val ∧ ∀ k, co r.val k =
    if k / 256 < n then at' (rowOf s i.val A (k / 256)) (k % 256) else co t.val k) _ _ _ _ (Nat.zero_le _)
    ⟨lt, fun k => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro row it it' r hr en ⟨lr, h⟩
    rw [h1] at hr
    unfold keys.Secrets.encrypt_loop0.body
    simp only [en, bind_tc_ok, ring.DEGREE]
    step with message_spec s i row hi hr ls ts as ⟨m, em, bm⟩
    refine WP.spec_bind (row_spec s.e i row hi le te hr m bm r lr (at' (∑ l ∈ Finset.range (colsOf i.val), A row.val l * poly v.val[l]!))
      fun n hn => ⟨?_, fun hi' => ?_⟩) fun r' ⟨lr', h'⟩ => (WP.spec_ok _).2 ?_
    rotate_left 2
    · refine ⟨_, rfl, lr', fun k => ?_⟩
      have hk : k % 256 < 256 := Nat.mod_lt _ (by norm_num)
      rw [h' k, h k]
      by_cases c : k / 256 = row.val
      · rw [if_pos c, if_pos (by omega), c, rowOf, ← em, ← hv, at'_of_lt _ hk, at'_of_lt _ hk, co, c]; rfl
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · rw [h, if_neg (by omega), at'_of_lt _ hn, ← vec_co _ t.val ⟨_, hr⟩ ⟨n, hn⟩, vec, ht _ hr]; rfl
    · have b (l) (hl : l ∈ Finset.range (colsOf i.val)) : |(A row.val l * poly v.val[l]!) ⟨n, hn⟩| ≤ 256 * 2 ^ 20 := by
        refine (Digest.Poly.abs_mul_le _ _ 1 (fun u => abs_le.2 (bv l (lv ▸ Finset.mem_range.1 hl) u u.isLt)) _).trans ?_
        have q := (by decide +kernel : ∀ i < 2, (modOf i : ℤ) ≤ 2 ^ 20) _ hi'
        rw [mul_one]
        exact (Finset.sum_le_card_nsmul _ _ _ fun u _ => (bA _ _ u).trans q).trans (by simp)
      rw [at'_of_lt _ hn, Digest.Poly.sum_apply]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ b)).trans ?_
      have := (sizes _ hi).2.2.1
      rw [Finset.card_range, nsmul_eq_mul]; omega
  · rintro it it' r en ⟨lr, h⟩
    unfold keys.Secrets.encrypt_loop0.body
    simp only [en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, lr, fun j hj => Digest.Poly.ext fun u => ?_⟩
    have := u.isLt
    have e := h (256 * j + u)
    rw [h1, show (256 * j + u.val) / 256 = j by omega, show (256 * j + u.val) % 256 = u by omega, if_pos hj, at'_val] at e
    exact (vec_co _ r.val ⟨_, hj⟩ u).trans e
end VrfRefine.LatticeVrf
