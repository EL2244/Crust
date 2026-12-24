import VrfRefine.LatticeVrf.Proof.Run
import VrfRefine.LatticeVrf.Proof.Encode
import VrfRefine.LatticeVrf.Proof.Walk
import VrfRefine.LatticeVrf.Proof.FanBase
/-! # One attempt of the prover -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP Classical
theorem bounded_spec {r c z} (h : IsResponse r c z 160 625) (m1 m2) : prove.is_bounded r ⦃ b =>
    Is b (Bounded (P := cat1) (c, z, m1, m2)) ∧ (Bounded (P := cat1) (c, z, m1, m2) → IsResponse r c z 8 190) ⦄ := by
  unfold prove.is_bounded
  have hC : params.C_BOUND.val = 8 := by simp [params.C_BOUND]
  have hZ : params.Z_BOUND.val = 190 := by simp [params.Z_BOUND]
  step as ⟨s0, h0⟩
  have l0 : prove.is_bounded_loop0 ⟨0#usize, ring.DEGREE⟩ r s0 ⦃ r' t => r' = r ∧ (Fine t ↔ In (-8) 8 r.c) ⦄ := by
    unfold prove.is_bounded_loop0
    refine index_loop _ (fun k t => Fine t ↔ ∀ n < k, -8 ≤ (r.c.val[n]!).val ∧ (r.c.val[n]!).val ≤ 8) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
    · intro n it it' t hn e ht
      enter_body prove.is_bounded_loop0.body e
      rw [deg256] at hn
      have := h.bc n hn
      step as ⟨x, hx⟩; step as ⟨a, ha⟩
      rw [← getElem!_pos] at hx
      step with within_spec t x a params.C_BOUND (by rw [hx, abs_lt]; omega) (by rw [ha, hC]; norm_num) (by rw [hC]; norm_num) as ⟨t', ht'⟩
      exact ⟨_, rfl, by rw [ht', ht, forall_lt_succ (n := n.val), hx, ha, hC]⟩
    · intro it it' t e ht
      enter_body prove.is_bounded_loop0.body e
      exact ⟨_, rfl, rfl, by rwa [deg256] at ht⟩
  step with l0 as ⟨r', s1, e1, h1⟩
  subst e1
  step as ⟨i, hi⟩
  have hi : i.val = 3 := by rw [hi]; simp [params.RANKS, Array.make]
  step with Usize.mul_spec (x := i) (y := ring.DEGREE) (by rw [hi, deg256]; scalar_tac) as ⟨j, hj⟩
  rw [hi, deg256] at hj
  have l1 : prove.is_bounded_loop1 ⟨0#usize, j⟩ r' s1 ⦃ t => Fine t ↔ Fine s1 ∧ Within (-190) 190 r'.z.val ⦄ := by
    unfold prove.is_bounded_loop1
    refine index_loop _ (fun k t => Fine t ↔ Fine s1 ∧ ∀ n < k, -190 ≤ co r'.z.val n ∧ co r'.z.val n ≤ 190) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro n it it' t hn e ht
      enter_body prove.is_bounded_loop1.body e
      have lz := h.lz
      have := deg256
      have := within_iff.1 h.bz n (by omega)
      step as ⟨a, ha⟩
      rw [deg256] at ha
      step as ⟨p, hp⟩; step as ⟨b, hb⟩
      rw [deg256] at hb
      step as ⟨x, hx⟩; step as ⟨w, hw⟩
      have hx : x.val = co r'.z.val n := by
        rw [← getElem!_pos] at hx hp; rw [co, ← ha, ← hb, hx, hp]
      step with within_spec t x w params.Z_BOUND (by rw [hx, abs_lt]; omega) (by rw [hw, hZ]; norm_num) (by rw [hZ]; norm_num) as ⟨t', ht'⟩
      exact ⟨_, rfl, by rw [ht', ht, forall_lt_succ (n := n.val), hx, hw, hZ, and_assoc]⟩
    · intro it it' t e ht
      enter_body prove.is_bounded_loop1.body e
      exact ⟨_, rfl, by rw [ht, within_iff, h.lz, hj]⟩
  step with l1 as ⟨s2, h2⟩
  have key : In (-8) 8 r'.c ∧ Within (-190) 190 r'.z.val ↔ Bounded (P := cat1) (c, z, m1, m2) := by
    have ec (n) (hn : n < 256) : (r'.c.val[n]!).val = low c ⟨n, hn⟩ := congrFun h.ec ⟨n, hn⟩
    refine and_congr ⟨fun a j => ?_, fun a n hn => ?_⟩ ⟨fun a i k => ?_, fun a i hi n hn => ?_⟩
    · have hj : j.val < 128 := j.isLt
      have := a j (by omega)
      rw [ec j (by omega)] at this
      simpa [low, abs_le] using this
    · rw [ec n hn]; simp only [low, Digest.Poly.of_apply]
      split
      · exact abs_le.1 (a _)
      · norm_num
    · rw [← h.ez]; exact abs_le.2 (a i (i.isLt.trans_eq h.lz.symm) k k.isLt)
    · have hi' : i < cat1.n0 := hi.trans_eq h.lz
      have := a ⟨i, hi'⟩ ⟨n, hn⟩
      rw [← h.ez] at this; exact abs_le.1 this
  step as ⟨b, hb⟩
  rw [h2, h1, key] at hb
  exact ⟨hb, fun a => ⟨h.ec, h.lz, h.ez, (key.2 a).1, (key.2 a).2⟩⟩
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem expand_spec {k K K7 pk} (hk : IsKey V k K K7 pk) {h x b} (hi : IsInput V h pk x b) {cl claim} (hc : IsClaim cl claim) {s y}
    (hs : IsState s y 256 1024 8192 8192) : prove.expand k h cl s ⦃ m s' => s' = s ∧
      bytes m.bytes.val = y.message K K7 b claim ∧ Is m.guard_passed (Guard y K K7 b claim) ⦄ := by
  unfold prove.expand
  step with stretch_masks_spec V hk hs as ⟨z, m, e, hl, hz⟩
  step with first_message_spec V hk hi hc s.response.c _ hs.response.ec z hl as ⟨f, f1, f2⟩
  rw [hz] at f1 f2
  exact ⟨by rw [e], f1, f2.congr (guard_iff ..).symm⟩
/-- What an attempt returns, against the model's verdict. -/
def Ends (r : core.result.Result (Array U8 852#usize) prove.Dropped) (v : Verdict cat1) : Prop := match r with
  | .Ok body => v.body = some (bytes body.val) ∧ dropped v = none
  | .Err d => v.body = none ∧ dropped v = some d
theorem attempt_spec {sk k'} (hk : IsSecretKey V sk k') {h x b} (hi : IsInput V h k'.pk x b) {cl claim} (hc : IsClaim cl claim)
    (st f) (hf : V.At st f 0) : prove.attempt sk.public h cl sk.movement st ⦃ r _ => Ends r (judge k'.K k'.K7 b claim
      (walk rule k'.S (challenge (g (hashIn cat1 k'.pk x 1 ((drawState cat1 f).message k'.K k'.K7 b claim))))
        (fun j => coin cat1 f (cat1.draws + j)) (drawState cat1 f))) ⦄ := by
  unfold prove.attempt
  step with draw_spec V st f hf as ⟨s, st1, hs, h1⟩
  generalize drawState cat1 f = y at *
  step with expand_spec V hk.key hi hc (hs.mono (by norm_num)) as ⟨m, s1, e1, hm, _⟩
  subst e1
  step with challenge_spec V hi m as ⟨ch, hch⟩
  rw [hm] at hch
  step with walk_spec V hs hk.movement hk.weight ch _ hch st1 f h1 as ⟨c, s2, st2, hw⟩
  generalize walk rule k'.S _ _ y = o at *
  cases o with
  | none =>
    step with declassify_spec c hw as ⟨b0, hb0⟩
    rw [if_neg (by simp [hb0])]; simp [Ends, judge, dropped, Verdict.body]
  | some y' =>
    step with declassify_spec c hw.1 as ⟨b0, hb0⟩
    rw [if_pos (hb0.2 trivial)]
    step with bounded_spec hw.2.response y'.2.2.1 y'.2.2.2 as ⟨c1, a1, a2⟩
    step with declassify_spec c1 a1 as ⟨b1, hb1⟩
    split
    · rename_i t1
      have t1 : Bounded y' := hb1.1 t1
      step with expand_spec V hk.key hi hc (hw.2.mono (by norm_num)) as ⟨m1, s3, e3, _, hg⟩
      subst e3
      step with declassify_spec _ hg as ⟨b2, hb2⟩
      split
      · rename_i t2
        step with encode_spec V hk.key ⟨a2 t1, (hw.2.mono (a' := 160) (b' := 625) (by norm_num)).masks⟩ as ⟨o, ho⟩
        simp only [judge, t1, hb2.1 t2, not_true, if_false, ← ho]
        cases o <;> simp [Ends, dropped, Verdict.body]
      · rename_i t2
        simp only [judge, t1, mt hb2.2 t2, not_true, not_false_eq_true, if_false, if_true]
        simp [Ends, dropped, Verdict.body]
    · rename_i t1
      have t1 : ¬ Bounded y' := mt hb1.2 t1
      simp only [judge, t1, not_false_eq_true, if_true]
      simp [Ends, dropped, Verdict.body]
end VrfRefine.LatticeVrf
