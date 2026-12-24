import VrfRefine.Rotatable.Proof.List.Folds
/-! # The rounds of the inner product -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

def ones : ℕ → Bool → K := fun _ _ => 1
theorem rd_ones (f g p : ℕ → K) (k m d : ℕ) : rd ones 1 (fun _ => f) (fun _ => g) p k m d =
    ∑ i ∈ range (2 ^ m), cut d (pf k p f) i * cut d (pf k p g) i := by simp [rd, ws, wn, from', ones]
theorem tab_resize (l : List U128) {m : ℕ} (h : l.length ≤ 2 ^ m) {z : U128} (hz : fe z = 0) : Tab (l.resize (2 ^ m) z) m (fv l) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.resize, if_pos (by omega), List.take_of_length_le h, fv, append_at]
  split_ifs with c
  · rfl
  · rw [replicate_at (by omega), hz, fv_ge (by omega)]
theorem inner_rounds_spec [Ext] (l r : alloc.vec.Vec U128) (s) (lr : r.val.length = l.val.length) (ll : l.val.length ≤ 2 ^ 18) {n : ℕ}
    (hn : n = Nat.clog 2 l.val.length) (Inv : ℕ → List U128 → vole.channel.Sender → Prop) (h0 : Inv 0 [] s)
    (h : ∀ k m p s x y, k + 1 + m = n → p.length = k → Inv k p s → fe x = rd ones 1 (fun _ => fv l.val) (fun _ => fv r.val) (fv p) k m 0 →
      fe y = rd ones 1 (fun _ => fv l.val) (fun _ => fv r.val) (fv p) k m 2 →
      vole.channel.Sender.send_two s x y ⦃ t s' => Inv (k + 1) (p ++ [t]) s' ⦄) :
    list.prover.inner_product_rounds l r s ⦃ x s' => x.1.val.length = n ∧ Inv n x.1.val s' ∧
      fe x.2.1 = pf n (fv x.1.val) (fv l.val) 0 ∧ fe x.2.2 = pf n (fv x.1.val) (fv r.val) 0 ⦄ := by
  have m1 : l.val.length ≤ 2 ^ n := hn ▸ Nat.le_pow_clog (by omega) _
  have m2 : n ≤ 18 := hn ▸ (Nat.clog_le_iff_le_pow (by omega)).2 ll
  have := usize_big
  unfold list.prover.inner_product_rounds
  step as ⟨c, hc⟩
  replace hc : c.val = n := by rw [hc, hn]; simp
  step as ⟨i, hi⟩; step as ⟨z, hz⟩; step with alloc.vec.Vec.resize_spec as ⟨l1, hl⟩
  · rfl
  step as ⟨i', hi'⟩; step as ⟨z', hz'⟩; step with alloc.vec.Vec.resize_spec as ⟨r1, hr⟩
  · rfl
  rw [hi, hc] at hl; rw [hi', hc] at hr
  let P (k : ℕ) (z : alloc.vec.Vec U128 × alloc.vec.Vec U128 × vole.channel.Sender × alloc.vec.Vec U128) := z.2.2.2.val.length = k ∧
    Inv k z.2.2.2.val z.2.2.1 ∧ Tab z.1.val (n - k) (pf k (fv z.2.2.2.val) (fv l.val)) ∧ Tab z.2.1.val (n - k) (pf k (fv z.2.2.2.val) (fv r.val))
  refine spec_bind (index_loop _ P (P n) _ _ _ (by simp) ⟨rfl, h0, by simpa [hl] using tab_resize _ m1 hz,
    by simpa [hr] using tab_resize _ (lr ▸ m1) hz'⟩ ?_ ?_) fun ⟨a, b, s', p⟩ ⟨h1, h2, h3, h4⟩ => ?_
  · rintro k it it' ⟨a, b, s, p⟩ hk e ⟨h1, h2, h3, h4⟩
    obtain ⟨m, hm⟩ : ∃ m, k.val + 1 + m = n := ⟨n - k.val - 1, by omega⟩
    rw [show n - k.val = m + 1 by omega] at h3 h4
    dsimp only at h1 h2 h3 h4
    have la := h3.1; have := h4.1; have := a.property
    loop_body list.prover.inner_product_rounds_loop0.body e
    step as ⟨z0, e0⟩; step as ⟨z2, e2⟩; step as ⟨q, hq⟩
    have hq : q.val = 2 ^ m := by rw [hq, vec_len_val, la, pow_succ]; omega
    let f (d i : ℕ) := cut d (pf k (fv p.val) (fv l.val)) i * cut d (pf k (fv p.val) (fv r.val)) i
    let Q (j : ℕ) (y : U128 × U128) := fe y.1 = ∑ i ∈ range j, f 0 i ∧ fe y.2 = ∑ i ∈ range j, f 2 i
    refine spec_bind (index_loop _ Q (Q (2 ^ m)) _ _ _ (by simp) ⟨e0, e2⟩ ?_ ?_) fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
    · rintro j it it' ⟨x, y⟩ hj e ⟨hx, hy⟩
      loop_body list.prover.inner_product_rounds_loop0_loop0.body e
      step*
      refine ⟨_, rfl, ?_, ?_⟩ <;> rw [sum_range_succ] <;> (first | rw [← hx] | rw [← hy]) <;>
        simp only [f, cut, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, ← h3.2 _ (show 2 * j.val < _ by omega),
          ← h4.2 _ (show 2 * j.val < _ by omega), ← h3.2 _ (show 2 * j.val + 1 < _ by omega), ← h4.2 _ (show 2 * j.val + 1 < _ by omega)]
      all_goals simp only [fv, c01_post, c21_post, g_post, g1_post, g2_post, g3_post, a0_post, a1_post, b0_post, b1_post, i1_post, i2_post,
        i3_post, i4_post, i5_post, i6_post]
    · rintro it it' ⟨x, y⟩ e h
      loop_body list.prover.inner_product_rounds_loop0_loop0.body e
      exact ⟨_, rfl, hq ▸ h⟩
    refine spec_bind (h k m _ s x y hm h1 h2 (by rw [rd_ones]; exact hx) (by rw [rd_ones]; exact hy)) fun ⟨t, s'⟩ k1 =>
      spec_bind (tab_fold h3 t) fun a' ha => spec_bind (tab_fold h4 t) fun b' hb => ?_
    step as ⟨p', hp⟩
    refine ⟨_, rfl, by simp [hp, h1], hp ▸ k1, ?_⟩
    simp only [hp, fv_push, h1, show n - (k.val + 1) = m by omega]
    exact ⟨ha, hb⟩
  · rintro it it' ⟨a, b, s, p⟩ e h
    loop_body list.prover.inner_product_rounds_loop0.body e
    exact ⟨_, rfl, hc ▸ h⟩
  · rw [Nat.sub_self] at h3 h4
    have := h3.1; have := h4.1
    dsimp only at *
    step as ⟨x, hx⟩; step as ⟨y, hy⟩
    exact ⟨h1, h2, by rw [← h3.2 0 (by simp), hx]; rfl, by rw [← h4.2 0 (by simp), hy]; rfl⟩
end VrfRefine.Rotatable
