import VrfRefine.LatticeVrf.Proof.Tables
import VrfRefine.LatticeVrf.Proof.Ct
import VrfRefine.LatticeVrf.Proof.Runs
import Vrf.Lattice.Exec.Proof.Streams
/-! # States: the draw -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow Runs
variable [X : Ext] {g : Oracle} (V : Views X g)
theorem coin_spec (s f i) (h : V.At s f i) (hi : i + 16 ≤ 2 ^ 21) :
    prove.gauss.coin s ⦃ u s' => u.val = word f i 16 ∧ V.At s' f (i + 16) ⦄ := by
  unfold prove.gauss.coin hash.Stream.fill
  step as ⟨b, back, hb, hback⟩
  have lb : b.val.length = 16 := by rw [hb]; rfl
  step with V.fill s f i b h (lb ▸ hi) as ⟨s', y, hs, hy⟩
  rw [lb] at hs hy
  have ly : y.val.length = 16 := by rw [← bytes_length, hy, read, List.length_ofFn]
  simp only [lift, bind_tc_ok, spec_ok, uncurry']
  refine ⟨?_, hs⟩
  rw [u128_from_le, hback, Array.from_slice_val _ _ ly, hy, number, read, List.map_ofFn, word]
  congr 2; funext k; simp only [Function.comp]; split_ifs <;> rfl
theorem gauss_spec (t : Slice U128) {ν} (ht : IsTails t.val ν) (hl : t.val.length ≤ 497) (s f i) (h : V.At s f (16 * i))
    (hi : i < 2 ^ 17) : prove.gauss.sample t s ⦃ x s' =>
      x.val = gaussOf cat1 ν (coin cat1 f i) ∧ |x.val| ≤ t.val.length ∧ V.At s' f (16 * (i + 1)) ⦄ := by
  unfold prove.gauss.sample prove.gauss.sample_loop
  step with coin_spec V s f _ h (by omega) as ⟨u, s', hu, hs⟩
  refine spec_bind (index_loop _ (fun k (x : I64) => x.val = ((nats t.val).take k).countP (u.val / 2 < ·))
    (fun x : I64 => x.val = (nats t.val).countP (u.val / 2 < ·)) _ _ _ (by simp) (by simp) ?_ ?_) fun n hn => ?_
  · intro k it it' x hk en hx
    have hk : k.val < t.val.length := by simpa using hk
    have : ((nats t.val).take k).countP (u.val / 2 < ·) ≤ k.val := List.countP_le_length.trans (List.length_take_le ..)
    simp only [prove.gauss.sample_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have ea : a.val = u.val / 2 := by rw [ha]; rfl
    have ed : d.val = if u.val / 2 < b.val then 1 else 0 := by
      rw [hd, hc, ← ea]
      exact Scalar.top_of_sub (k := 127) rfl (by scalar_tac) (ht.1 _ (hb ▸ List.getElem_mem _))
    step as ⟨e, he⟩
    have ee : e.val = d.val := by
      rw [he, UScalar.hcast_val_eq, ed]; split_ifs <;> rfl
    have : d.val ≤ 1 := by split_ifs at ed <;> omega
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa), List.countP_append, hy, hx, ee, ed, hb]
    simp [nats, List.countP_cons]
  · intro it it' x en hx
    simp only [prove.gauss.sample_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩
  · have : (nats t.val).countP (u.val / 2 < ·) ≤ t.val.length := List.countP_le_length.trans (nats_length _).le
    step as ⟨a, ha⟩
    have ea : a.val % 2 = u.val % 2 := by rw [ha, UScalar.cast_val_eq]; exact Nat.mod_mod_of_dvd _ (by decide)
    step as ⟨c, hc⟩
    step as ⟨m, hm⟩
    step with select_spec c m n hc as ⟨r, hr⟩
    step as ⟨x, hx⟩
    have er : r.val = Exec.gauss (nats t.val) u.val := by
      rw [hr, Exec.gauss, Exec.sign, ← hn]; split_ifs <;> omega
    have br : |r.val| ≤ t.val.length := by rw [hr, abs_le]; split_ifs <;> omega
    have ex : x.val = r.val := by
      rw [abs_le] at br; rw [hx, IScalar.cast_val_eq, show 2 ^ min _ _ = 2 ^ 32 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
    exact ⟨by rw [ex, er, Exec.gauss_eq ht.2, hu]; rfl, ex ▸ br, hs⟩
omit X in
theorem tails_slice {N} {a : Array U128 N} {s : Slice U128} {ν} (e : s = a.to_slice) (h : IsTails a.val ν) :
    IsTails s.val ν ∧ s.val.length = N.val := by
  rw [e, to_slice_val]; exact ⟨h, a.property⟩
theorem draw_masks_spec (layer : params.StretchLayer) (n r : ℕ) (lam : ℕ) (hn : layer.number.val < 7)
    (e1 : params.RANKS.val[layer.number.val]!.val = n) (e2 : layer.digits.val + 1 = r) (e3 : layer.mask_factor.val = lam)
    (b : n ≤ 9 ∧ r ≤ 7 ∧ lam ≤ 10) (s f i) (h : V.At s f (16 * i)) (hi : i ≤ 2 ^ 16) : prove.state.draw_masks layer s ⦃ m s' =>
      m.val.length = n * r ∧ Within (-(497 + lam * 497)) (497 + lam * 497) m.val ∧ V.At s' f (16 * (i + 2 * (256 * (n * r)))) ∧
      blocks r n m.val = .of r n fun k => gaussOf cat1 cat1.var (coin cat1 f (i + 2 * k)) +
        lam * gaussOf cat1 cat1.var (coin cat1 f (i + 2 * k + 1)) ⦄ := by
  have G := degree_val
  have := usize_big
  have : n * r ≤ 9 * 7 := Nat.mul_le_mul b.1 b.2.1
  unfold prove.state.draw_masks prove.state.draw_masks_loop
  step as ⟨a, ha⟩
  have ea : a.val = n := by rw [← e1, ha, getElem!_pos]
  step as ⟨c, hc⟩
  have ec : c.val = layer.digits.val := by scalar_tac
  step as ⟨d, hd⟩
  have ed : a.val * d.val = n * r := by rw [ea, hd, ec, e2]
  step as ⟨k, hk⟩
  step with zeros_spec as ⟨v, hv⟩
  step as ⟨N, hN⟩
  refine coef_loop _ (n * r) (fun k s => V.At s f (16 * (i + 2 * k))) (fun k x => x = gaussOf cat1 cat1.var (coin cat1 f (i + 2 * k)) +
    lam * gaussOf cat1 cat1.var (coin cat1 f (i + 2 * k + 1)) ∧ |x| ≤ 497 + lam * 497) _ _ (by scalar_tac) _ _ (by omega) h ?_ ?_
  · intro k it it' s v hk en hs lv
    simp only [prove.state.draw_masks_loop.body, en, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := tails_slice ht z_tails
    step with gauss_spec V t t1 t2.le s f _ hs (by omega) as ⟨x, s1, ex, bx, h1⟩
    step as ⟨t', ht'⟩
    obtain ⟨t3, t4⟩ := tails_slice ht' z_tails
    step with gauss_spec V t' t3 t4.le s1 f _ h1 (by omega) as ⟨y, s2, ey, by', h2⟩
    rw [t2] at bx; rw [t4] at by'
    have bp : |layer.mask_factor.val * y.val| ≤ lam * 497 := by
      rw [abs_mul, e3, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left by' (by omega)
    have bx : |x.val| ≤ 497 := bx
    rw [abs_le] at bx bp
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨i', hi'⟩
    step as ⟨a', back, ha', hb'⟩
    step as ⟨m', hm'⟩
    step as ⟨a'', ha''⟩
    refine ⟨s2, _, q.val, rfl, ?_, h2, by rw [hq, hp, ex, ey, e3], abs_le.2 (by omega)⟩
    rw [hb', alloc.vec.Vec.set_val_eq]; exact put_of (by scalar_tac) (by scalar_tac) ha' ha''
  · intro it it' s v en hs lv hP
    simp only [prove.state.draw_masks_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, lv, within_iff.2 fun j hj => abs_le.1 (hP j (lv ▸ hj)).2, hs,
      blocks_eq_of fun j hj => (hP j (mul_assoc 256 n r ▸ hj)).1⟩
theorem draw_spec (s f) (h : V.At s f 0) : prove.state.State.draw s ⦃ y s' =>
    IsState y (drawState cat1 f) 32 497 2982 5467 ∧ V.At s' f (16 * cat1.draws) ⦄ := by
  have G := degree_val
  unfold prove.state.State.draw prove.state.State.draw_loop0 prove.state.State.draw_loop1
  refine spec_bind (low_loop _ (fun k s => V.At s f (16 * k)) (fun k => 2 * gaussOf cat1 (cat1.var / (4 * cat1.κ)) (coin cat1 f k)) 32
    (by norm_num) _ h ?_ ?_) ?_
  · intro k it it' s c hk en hs
    simp only [prove.state.State.draw_loop0.body, en, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := tails_slice ht c_tails
    have t2 : t.val.length = 16 := t2
    step with gauss_spec V t t1 (by omega) s f _ hs (by omega) as ⟨x, s1, ex, bx, h1⟩
    rw [t2, abs_le] at bx
    step as ⟨y, hy⟩
    step as ⟨c', hc'⟩
    exact ⟨s1, y, by rw [hc'], h1, by rw [hy, ex], abs_le.2 (by omega)⟩
  · intro it it' s c en
    simp [prove.state.State.draw_loop0.body, en]
  rintro ⟨s1, c⟩ ⟨h1, ec, bc⟩
  step with Array.index_usize_spec as ⟨r, hr⟩
  have er : r.val = 3 := by simp [hr, params.RANKS]
  step with zeros_spec as ⟨v, hv⟩
  step with Array.index_usize_spec as ⟨r', hr'⟩
  have er' : r'.val = 3 := by simp [hr', params.RANKS]
  step as ⟨b, hb⟩
  refine spec_bind (coef_loop _ 3 (fun k s => V.At s f (16 * (128 + k)))
    (fun k x => x = gaussOf cat1 cat1.var (coin cat1 f (128 + k)) ∧ |x| ≤ 497)
    (fun r => V.At r.1 f (16 * 896) ∧ r.2.val.length = 3 ∧ vec 3 r.2.val = Vec.of 3 (fun k => gaussOf cat1 cat1.var (coin cat1 f k)) 128 ∧
      Within (-497) 497 r.2.val) _ (by scalar_tac) _ _ (by omega) h1 ?_ ?_) ?_
  · intro k it it' s v hk en hs lv
    simp only [prove.state.State.draw_loop1.body, en, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := tails_slice ht z_tails
    step with gauss_spec V t t1 t2.le s f _ hs (by omega) as ⟨x, s1, ex, bx, h1⟩
    rw [t2] at bx
    step as ⟨i', hi'⟩
    step as ⟨a', back, ha', hb'⟩
    step as ⟨m', hm'⟩
    step as ⟨a'', ha''⟩
    refine ⟨s1, _, x.val, rfl, ?_, h1, ex, bx⟩
    rw [hb', alloc.vec.Vec.set_val_eq]; exact put_of (by scalar_tac) (by scalar_tac) ha' ha''
  · intro it it' s v en hs lv hP
    simp only [prove.state.State.draw_loop1.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs, lv, vec_eq_of fun j hj => (hP j hj).1, within_iff.2 fun j hj => abs_le.1 (hP j (lv ▸ hj)).2⟩
  rintro ⟨s2, z⟩ ⟨h2, lz, ez, bz⟩
  step with Array.index_usize_spec as ⟨L, hL⟩
  obtain rfl : L = layer1 := by simp [hL, params.STRETCH_LAYERS, layer1]
  step with draw_masks_spec V layer1 4 7 5 (by decide) (by simp [layer1, params.RANKS]) rfl rfl (by decide) s2 f _ h2 (by norm_num)
    as ⟨m1, s3, l1, b1, h3, e1⟩
  step with Array.index_usize_spec as ⟨L, hL⟩
  obtain rfl : L = layer2 := by simp [hL, params.STRETCH_LAYERS, layer2]
  step with draw_masks_spec V layer2 9 5 10 (by decide) (by simp [layer2, params.RANKS]) rfl rfl (by decide) s3 f _ h3 (by norm_num)
    as ⟨m2, s4, l2, b2, h4, e2⟩
  exact ⟨⟨⟨ec, lz, ez, bc, bz⟩, ⟨l1, l2, e1, e2, b1, b2⟩⟩, h4⟩
end VrfRefine.LatticeVrf
