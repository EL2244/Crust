import VrfRefine.LatticeVrf.Proof.StateDraw
import VrfRefine.LatticeVrf.Proof.StateSums
/-! # States: the move, products and sums -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow Runs
namespace Runs
theorem copy_spec (a : Slice Poly) : alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize core.clone.CloneI32) a ⦃ r => r.val = a.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ a fun x _ => poly_clone x) fun r h => by rw [h]; rfl
theorem concatenate_spec (a b : Slice Poly) (h : a.val.length + b.val.length ≤ 45) :
    prove.state.concatenate a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  have := usize_big
  unfold prove.state.concatenate
  step with copy_spec as ⟨v, hv⟩
  exact hv ▸ extend_spec' _ poly_clone v b (by rw [hv]; omega)
theorem blocks_snoc (ℓ n) (e s : List Poly) (le : e.length = n * ℓ) :
    blocks (ℓ + 1) n (e ++ s) = Fin.snoc (α := fun _ => Vec n) (blocks ℓ n e) (vec n s) := by
  funext d i
  have := i.isLt
  induction d using Fin.lastCases with
  | last => simp [blocks, vec, List.getElem!_eq_getElem?_getD, List.getElem?_append_right, le]
  | cast d =>
    have := Nat.mul_le_mul_left n d.isLt
    rw [Nat.mul_succ] at this
    simp only [Fin.snoc_castSucc, blocks, List.getElem!_eq_getElem?_getD, Fin.val_castSucc]
    rw [List.getElem?_append_left (by omega)]
theorem within_append {lo hi} {a b : List Poly} (ha : Within lo hi a) (hb : Within lo hi b) : Within lo hi (a ++ b) := fun i hi => by
  rw [List.length_append] at hi
  by_cases c : i < a.length
  · have := ha i c
    rwa [List.getElem!_eq_getElem?_getD, ← List.getElem?_append_left c (l₂ := b), ← List.getElem!_eq_getElem?_getD] at this
  · have := hb (i - a.length) (by omega)
    rwa [List.getElem!_eq_getElem?_getD, ← List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD] at this
theorem low_single (j : Fin cat1.T) : low (Pi.single j 1 : Fin cat1.T → ℤ) = Vrf.Lattice.X ^ j.val := by
  ext u
  rw [X_pow_apply (j.isLt.trans (by decide)), low_apply]
  have := j.isLt
  split_ifs with a b b
  · rw [show (⟨u, a⟩ : Fin cat1.T) = j from Fin.ext b, Pi.single_eq_same]
  · exact Pi.single_eq_of_ne (fun e => b (congrArg Fin.val e)) _
  · omega
  · rfl
theorem weights_spec : prove.state.WEIGHTS ⦃ a => a.val = [603980#i64, 2626#i64, 101#i64, 26#i64] ⦄ := by
  unfold prove.state.WEIGHTS params.KAPPA prove.state.LAMBDA_1 prove.state.LAMBDA_2
  step as ⟨a, ha⟩
  have : a.val = 230 := by rw [ha]; rfl
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [show c = 603980#i64 by scalar_tac, show d = 2626#i64 by scalar_tac]; rfl
theorem deref_mut_spec (v : alloc.vec.Vec Poly) : lift (alloc.vec.Vec.deref_mut v)
    ⦃ (s : Slice Poly) (back : Slice Poly → alloc.vec.Vec Poly) => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  simp only [lift, spec_ok]; exact ⟨rfl, fun _ => rfl⟩
end Runs

theorem movement_spec {s S} (h : IsSecrets s S) : prove.state.State.movement s ⦃ m => IsState m (move S ⟨0, by decide⟩) 1 1 1 1 ⦄ := by
  have := h.ls; have := h.le
  obtain ⟨a0, b0⟩ := h.ts 0 (by decide); obtain ⟨a1, b1⟩ := h.ts 1 (by decide); obtain ⟨a2, b2⟩ := h.ts 2 (by decide)
  obtain ⟨c0, d0⟩ := h.te 0 (by decide); obtain ⟨c1, d1⟩ := h.te 1 (by decide)
  unfold prove.state.State.movement
  step as ⟨c, hc⟩
  step as ⟨e1, he1⟩
  step as ⟨s1, hs1⟩
  replace he1 : e1 = s.e.val[0]! := by rw [he1, getElem!_pos]
  replace hs1 : s1 = s.s.val[1]! := by rw [hs1, getElem!_pos]
  step with concatenate_spec e1.deref s1.deref (by rw [deref_val, deref_val, he1, hs1, a1, c0]; decide) as ⟨m1, hm1⟩
  step as ⟨e2, he2⟩
  step as ⟨s2, hs2⟩
  replace he2 : e2 = s.e.val[1]! := by rw [he2, getElem!_pos]
  replace hs2 : s2 = s.s.val[2]! := by rw [hs2, getElem!_pos]
  step with concatenate_spec e2.deref s2.deref (by rw [deref_val, deref_val, he2, hs2, a2, c1]; decide) as ⟨m2, hm2⟩
  step as ⟨s0, hs0⟩
  replace hs0 : s0 = s.s.val[0]! := by rw [hs0, getElem!_pos]
  step with copy_spec as ⟨z, hz⟩
  simp only [deref_val, he1, hs1, he2, hs2, hs0] at hm1 hm2 hz
  have ec (n) (hn : n < 256) : (c.val[n]!).val = if n = 0 then 1 else 0 := by
    rw [hc, Array.set_val_eq, List.getElem!_eq_getElem?_getD]
    split_ifs with e
    · rw [e, show (0#usize).val = 0 from rfl, List.getElem?_set_self (by rw [Array.repeat_val, List.length_replicate]; decide)]; rfl
    · rw [List.getElem?_set_ne (show (0#usize).val ≠ n from Ne.symm e), ← List.getElem!_eq_getElem?_getD, zero_get hn]; rfl
  simp only [move, pow_zero, one_mul]
  refine ⟨⟨?_, hz ▸ a0, hz ▸ h.s0, fun n hn => by rw [ec n hn]; split_ifs <;> simp, hz ▸ b0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [low_single]; ext u; rw [X_pow_apply (by decide)]; exact ec u u.isLt
  · show m1.val.length = 28
    rw [hm1, List.length_append, a1, c0]; rfl
  · show m2.val.length = 45
    rw [hm2, List.length_append, a2, c1]; rfl
  · show blocks _ _ m1.val = _
    rw [hm1, blocks_snoc _ _ _ _ c0, h.e1, h.s1]
  · show blocks _ _ m2.val = _
    rw [hm2, blocks_snoc _ _ _ _ c1, h.e2, h.s2]
  · exact hm1 ▸ within_append d0 b1
  · exact hm2 ▸ within_append d1 b2
theorem inner_spec {s y m S j} (hs : IsState s y 160 625 3110 5595) (hm : IsState m (move S j) 1 1 1 1) :
    s.inner_product m ⦃ r => r.val = inner y (move S j) ∧ |r.val| ≤ 6 * 10 ^ 9 ⦄ := by
  obtain ⟨⟨ec, lz, ez, bc, bz⟩, l1, l2, e1, e2, b1, b2⟩ := hs
  obtain ⟨⟨ec', lz', ez', bc', bz'⟩, l1', l2', e1', e2', b1', b2'⟩ := hm
  have ls : s.masks.val.length = 2 := s.masks.property
  have lm : m.masks.val.length = 2 := m.masks.property
  have one {c : Poly} {B} (h : In (-B) B c) : Within (-B) B [c] := fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact h
  have ed : dots [s.response.c] [m.response.c] (256 * 1) = y.1 j := by
    have hj : j.val < 256 := j.isLt.trans (by decide)
    rw [← inner_vec, Vec.inner, Fin.sum_univ_one, show vec 1 [s.response.c] 0 = _ from ec,
      show vec 1 [m.response.c] 0 = _ from ec'.trans (low_single j),
      Finset.sum_eq_single ⟨j, hj⟩ (fun u _ hu => by rw [X_pow_apply hj, if_neg fun e => hu (Fin.ext e), mul_zero]) (by simp),
      X_pow_apply hj, if_pos rfl, mul_one, low_apply, dif_pos j.isLt]
  have bd : -160 ≤ y.1 j ∧ y.1 j ≤ 160 := by
    have hj : j.val < 256 := j.isLt.trans (by decide)
    have := congrArg (fun a : R => a ⟨j, hj⟩) ec
    simp only [low_apply, dif_pos j.isLt] at this
    exact this ▸ bc j hj
  unfold prove.state.State.inner_product
  step with weights_spec as ⟨w, hw⟩
  step with Array.index_usize_spec as ⟨w0, h0⟩
  replace h0 : w0.val = 603980 := by simp [h0, hw]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  replace ha : a.val = [s.response.c] := by rw [ha]; rfl
  replace hb : b.val = [m.response.c] := by rw [hb]; rfl
  step with dots_spec a b 1 (by rw [ha]; rfl) (by rw [hb]; rfl) (by omega) (A := 160) (by omega) (ha ▸ one bc) (hb ▸ one bc') as ⟨x0, f0, _⟩
  rw [ha, hb, ed] at f0
  have p0 : w0.val * x0.val = 603980 * y.1 j := by rw [h0, f0]
  step as ⟨t0, g0⟩
  step with weights_spec as ⟨w, hw⟩
  step with Array.index_usize_spec as ⟨w1, h1⟩
  replace h1 : w1.val = 2626 := by simp [h1, hw]
  step with dots_spec _ _ 3 ((deref_val _).symm ▸ lz) ((deref_val _).symm ▸ lz') (by omega) (A := 625) (by omega)
    ((deref_val _).symm ▸ bz) ((deref_val _).symm ▸ bz') as ⟨x1, f1, k1⟩
  rw [deref_val, deref_val, ← inner_vec] at f1
  rw [abs_le] at k1
  have p1 : w1.val * x1.val = 2626 * x1.val := by rw [h1]
  step as ⟨t1, g1⟩
  step as ⟨u1, n1⟩
  step with weights_spec as ⟨w, hw⟩
  step with Array.index_usize_spec as ⟨w2, h2⟩
  replace h2 : w2.val = 101 := by simp [h2, hw]
  step as ⟨v, hv⟩
  step as ⟨v', hv'⟩
  replace hv : v.deref.val = s.masks.val[0]!.val := by rw [deref_val, hv, getElem!_pos]
  replace hv' : v'.deref.val = m.masks.val[0]!.val := by rw [deref_val, hv', getElem!_pos]
  step with dots_spec _ _ 28 (hv ▸ l1) (hv' ▸ l1') (by omega) (A := 3110) (by omega) (hv ▸ b1) (hv' ▸ b1') as ⟨x2, f2, k2⟩
  rw [hv, hv', show 28 = 4 * 7 from rfl, ← inner_blocks] at f2
  rw [abs_le] at k2
  have p2 : w2.val * x2.val = 101 * x2.val := by rw [h2]
  step as ⟨t2, g2⟩
  step as ⟨u2, n2⟩
  step with weights_spec as ⟨w, hw⟩
  step with Array.index_usize_spec as ⟨w3, h3⟩
  replace h3 : w3.val = 26 := by simp [h3, hw]
  step as ⟨o, ho⟩
  step as ⟨o', ho'⟩
  replace ho : o.deref.val = s.masks.val[1]!.val := by rw [deref_val, ho, getElem!_pos]
  replace ho' : o'.deref.val = m.masks.val[1]!.val := by rw [deref_val, ho', getElem!_pos]
  step with dots_spec _ _ 45 (ho ▸ l2) (ho' ▸ l2') (by omega) (A := 5595) (by omega) (ho ▸ b2) (ho' ▸ b2') as ⟨x3, f3, k3⟩
  rw [ho, ho', show 45 = 9 * 5 from rfl, ← inner_blocks] at f3
  rw [abs_le] at k3
  have p3 : w3.val * x3.val = 26 * x3.val := by rw [h3]
  step as ⟨t3, g3⟩
  step as ⟨r, hr⟩
  refine ⟨?_, abs_le.2 (by omega)⟩
  have e0 : ∑ i, y.1 i * (move S j).1 i = y.1 j := by simp [move, Pi.single_apply]
  rw [Vrf.Lattice.inner, e0, ← ez, ← ez', ← e1, ← e1', ← e2, ← e2', hr, n2, n1, g0, g1, g2, g3, p0, p1, p2, p3, f1, f2, f3]
  rfl
theorem add_multiple_spec {s y m v a b c d} (hs : IsState s y a b c d) (hm : IsState m v 1 1 1 1) (ε : I32) (hε : |ε.val| ≤ 1)
    (hb : a < 2 ^ 30 ∧ b < 2 ^ 30 ∧ c < 2 ^ 30 ∧ d < 2 ^ 30) :
    s.add_multiple ε m ⦃ r => IsState r (y + ε.val • v) (a + 1) (b + 1) (c + 1) (d + 1) ⦄ := by
  obtain ⟨⟨ec, lz, ez, bc, bz⟩, l1, l2, e1, e2, b1, b2⟩ := hs
  obtain ⟨⟨ec', lz', ez', bc', bz'⟩, l1', l2', e1', e2', b1', b2'⟩ := hm
  have ls : s.masks.val.length = 2 := s.masks.property
  have lm : m.masks.val.length = 2 := m.masks.property
  have G := degree_val
  unfold prove.state.State.add_multiple prove.state.State.add_multiple_loop
  refine spec_bind (index_loop _ (fun k (x : prove.state.State) => x.response.z = s.response.z ∧ x.masks = s.masks ∧ ∀ n < 256,
    (x.response.c.val[n]!).val = (s.response.c.val[n]!).val + if n < k then ε.val * (m.response.c.val[n]!).val else 0)
    (fun x => x.2 = m ∧ x.1.response.z = s.response.z ∧ x.1.masks = s.masks ∧ ∀ n < 256,
      (x.1.response.c.val[n]!).val = (s.response.c.val[n]!).val + ε.val * (m.response.c.val[n]!).val) _ _ _ (by simp)
    ⟨rfl, rfl, by simp⟩ ?_ ?_) ?_
  · intro k it it' x hk en ⟨h1, h2, h3⟩
    have lx : x.response.c.val.length = 256 := x.response.c.property
    have lc : m.response.c.val.length = 256 := m.response.c.property
    simp only [prove.state.State.add_multiple_loop.body, en, bind_tc_ok]
    have := small_step (bc k (by omega)) (bc' k (by omega)) hε
    step as ⟨p, hp⟩
    rw [← getElem!_pos] at hp
    rw [← hp] at this
    step as ⟨q, hq⟩
    step as ⟨u, hu⟩
    rw [← getElem!_pos] at hu
    have eu := hu ▸ h3 k (by omega)
    rw [if_neg (lt_irrefl _), add_zero] at eu
    step as ⟨t, ht⟩
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, h1, h2, fun n hn => ?_⟩
    rw [hc', Array.set_val_eq, List.getElem!_eq_getElem?_getD]
    by_cases e : n = k.val
    · rw [e, List.getElem?_set_self (by omega), if_pos (by omega), ← hp, ← eu, ← hq, ← ht]; rfl
    · rw [List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD, h3 n hn, if_congr (show n < k.val ↔ n < k.val + 1 by omega) rfl rfl]
  · intro it it' x en ⟨h1, h2, h3⟩
    simp only [prove.state.State.add_multiple_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h1, h2, fun n hn => by rw [h3 n hn, if_pos (by omega)]⟩
  rintro ⟨⟨⟨xc, xz⟩, xm⟩, m'⟩ ⟨h0, h1, h2, h3⟩
  dsimp only at h0 h1 h2 h3
  obtain rfl := h0.symm
  subst h1 h2
  step with deref_mut_spec as ⟨z, bz0, hz, hz'⟩
  step with add_slices_spec _ _ ε hε 3 (hz ▸ lz) ((deref_val _).symm ▸ lz') hb.2.1 (hz ▸ bz) ((deref_val _).symm ▸ bz') as ⟨z', r1, r2, r3⟩
  step as ⟨v, back, hv, hback⟩
  step with deref_mut_spec as ⟨p, bp, hp, hp'⟩
  step as ⟨v', hv'⟩
  replace hp : p.val = s.masks.val[0]!.val := by rw [hp, hv, getElem!_pos]
  replace hv' : v'.deref.val = m.masks.val[0]!.val := by rw [deref_val, hv', getElem!_pos]
  step with add_slices_spec _ _ ε hε 28 (hp ▸ l1) (hv' ▸ l1') hb.2.2.1 (hp ▸ b1) (hv' ▸ b1') as ⟨p', s1, s2, s3⟩
  step as ⟨o, back', ho, hback'⟩
  step with deref_mut_spec as ⟨q, bq, hq, hq'⟩
  step as ⟨o', ho'⟩
  replace hq : q.val = s.masks.val[1]!.val := by rw [hq, ho, getElem!_pos _ 1 (by omega)]; simp [hback]
  replace ho' : o'.deref.val = m.masks.val[1]!.val := by rw [deref_val, ho', getElem!_pos]
  step with add_slices_spec _ _ ε hε 45 (hq ▸ l2) (ho' ▸ l2') hb.2.2.2 (hq ▸ b2) (ho' ▸ b2') as ⟨q', t1, t2, t3⟩
  have f0 : (back' (bq q')).val[0]!.val = p'.val := by simp [hback', hback, ls, hp']
  have f1 : (back' (bq q')).val[1]!.val = q'.val := by simp [hback', hback, ls, hq']
  rw [hz, deref_val] at r3; rw [hp, hv'] at s3; rw [hq, ho'] at t3
  refine ⟨⟨?_, (hz' _).symm ▸ r1, ?_, fun n hn => h3 n hn ▸ (small_step (bc n hn) (bc' n hn) hε).2, (hz' _).symm ▸ r2⟩,
    ⟨f0 ▸ s1, f1 ▸ t1, ?_, ?_, f0 ▸ s2, f1 ▸ t2⟩⟩
  · ext u
    have g := congrArg (fun a : R => a u) ec
    have g' := congrArg (fun a : R => a u) ec'
    simp only [poly, Digest.Poly.of_apply, low_apply] at g g' ⊢
    rw [h3 u u.isLt, g, g']
    split_ifs
    exacts [rfl, by simp]
  · rw [hz', vec_add (n := cat1.n0) r3, ez, ez']; rfl
  · rw [f0, blocks_add s3, e1, e1']; rfl
  · rw [f1, blocks_add t3, e2, e2']; rfl
theorem shift_spec {m S} (j : Fin cat1.T) (hm : IsState m (move S j) 1 1 1 1) :
    m.multiply_by_x ⦃ r => ∀ j' : Fin cat1.T, j'.val = j.val + 1 → IsState r (move S j') 1 1 1 1 ⦄ := by
  obtain ⟨⟨ec, lz, ez, bc, bz⟩, l1, l2, e1, e2, b1, b2⟩ := hm
  have lm : m.masks.val.length = 2 := m.masks.property
  unfold prove.state.State.multiply_by_x
  step with multiply_by_x_spec _ (by norm_num) bc as ⟨c, hc, bc'⟩
  step with deref_mut_spec as ⟨z, bz0, hz, hz'⟩
  step with shift_slice_spec z (hz ▸ bz) as ⟨z', r1, r2, r3⟩
  step as ⟨v, back, hv, hback⟩
  step with deref_mut_spec as ⟨p, bp, hp, hp'⟩
  replace hp : p.val = m.masks.val[0]!.val := by rw [hp, hv, getElem!_pos]
  step with shift_slice_spec p (hp ▸ b1) as ⟨p', s1, s2, s3⟩
  step as ⟨o, back', ho, hback'⟩
  step with deref_mut_spec as ⟨q, bq, hq, hq'⟩
  replace hq : q.val = m.masks.val[1]!.val := by rw [hq, ho, getElem!_pos _ 1 (by omega)]; simp [hback]
  step with shift_slice_spec q (hq ▸ b2) as ⟨q', t1, t2, t3⟩
  have f0 : (back' (bq q')).val[0]!.val = p'.val := by simp [hback', hback, lm, hp']
  have f1 : (back' (bq q')).val[1]!.val = q'.val := by simp [hback', hback, lm, hq']
  rw [hz, lz] at r1 r3; rw [hp, l1] at s1 s3; rw [hq, l2] at t1 t3
  intro j' hj
  refine ⟨⟨?_, (hz' _).symm ▸ r1, ?_, bc', (hz' _).symm ▸ r2⟩, ⟨f0 ▸ s1, f1 ▸ t1, ?_, ?_, f0 ▸ s2, f1 ▸ t2⟩⟩ <;>
    simp only [move, hj, pow_succ', mul_assoc]
  · rw [hc, ec, low_single, hj, pow_succ']; exact congrArg _ (low_single j)
  · funext i; rw [hz', vec, r3 i i.isLt]; exact congrArg _ (congrFun ez i)
  · funext d i
    have : d.val < 7 := d.isLt
    have : i.val < 4 := i.isLt
    rw [f0, blocks, s3 _ (by show 4 * d.val + i.val < 28; omega)]; exact congrArg _ (congrFun (congrFun e1 d) i)
  · funext d i
    have : d.val < 5 := d.isLt
    have : i.val < 9 := i.isLt
    rw [f1, blocks, t3 _ (by show 9 * d.val + i.val < 45; omega)]; exact congrArg _ (congrFun (congrFun e2 d) i)
theorem IsState.mono {s y a b c d a' b' c' d'} (h : IsState s y a b c d) (e : a ≤ a' ∧ b ≤ b' ∧ c ≤ c' ∧ d ≤ d') :
    IsState s y a' b' c' d' := by
  obtain ⟨⟨ec, lz, ez, bc, bz⟩, l1, l2, e1, e2, b1, b2⟩ := h
  exact ⟨⟨ec, lz, ez, fun n hn => by have := bc n hn; omega, fun i hi n hn => by have := bz i hi n hn; omega⟩,
    l1, l2, e1, e2, fun i hi n hn => by have := b1 i hi n hn; omega, fun i hi n hn => by have := b2 i hi n hn; omega⟩
end VrfRefine.LatticeVrf
