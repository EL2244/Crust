import VrfRefine.LatticeVrf.Proof.Attempt
import VrfRefine.LatticeVrf.Proof.Verify
import VrfRefine.LatticeVrf.Proof.Keygen
import Vrf.Lattice.Proof.Correct.Main
import Vrf.Lattice.Proof.Bytes.Main
/-! # KeyGen, Evaluate and Prove -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP Classical
theorem dot_lt (b z i) : dot cat1 b z i < 2 ^ 200 := Int.emod_lt_of_pos _ (by norm_num [Params.Q, cat1])
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem attempts_spec {sk k'} (hk : IsSecretKey V sk k') {h x b} (hi : IsInput V h k'.pk x b) {cl claim} (hc : IsClaim cl claim)
    (rnd : Seed) (seed : Array U8 66#usize) (hs : (bytes seed.val).take 64 = List.ofFn k'.seed ++ List.ofFn rnd) :
    prove.SecretKey.prove_observed_loop ⟨0#u16, params.MAX_ATTEMPTS⟩ sk.movement (alloc.vec.Vec.new _) sk.public h cl seed ⦃ r l =>
      let m := firstBody (verdict g rule k' x rnd b claim) (List.range 4096)
      l.val = m.2.filterMap dropped ∧ match r with
        | .Ok p => m.1 = some (bytes p.body.val) ∧ p.claim = cl
        | .Err e => m.1 = none ∧ e = .ProvingFailed ⦄ := by
  unfold prove.SecretKey.prove_observed_loop
  have hM : params.MAX_ATTEMPTS.val = 4096 := by simp [params.MAX_ATTEMPTS]
  obtain ⟨f, hf⟩ : ∃ f, f = verdict g rule k' x rnd b claim := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M, M = firstBody f (List.range 4096) := ⟨_, rfl⟩
  rw [← hf, ← hM']
  refine span_loop steps16 _ (fun i (s : alloc.vec.Vec prove.Dropped × Array U8 66#usize) => s.1.val.length = i ∧
      (bytes s.2.val).take 64 = List.ofFn k'.seed ++ List.ofFn rnd ∧ M.1 = (firstBody f (List.range' i (4096 - i))).1 ∧
      M.2.filterMap dropped = s.1.val ++ (firstBody f (List.range' i (4096 - i))).2.filterMap dropped) _ _ _ _
    ⟨rfl, hs, by rw [hM', List.range_eq_range']; rfl, by rw [hM', List.range_eq_range']; rfl⟩ ?_ ?_
  · rintro i it it' ⟨d, sd⟩ - hi' e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [hM] at hi'
    simp only [prove.SecretKey.prove_observed_loop.body, e, bind_tc_ok]
    step as ⟨s1, back, _, l1, hback⟩; step as ⟨a, ha⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩; step as ⟨s4, hs4⟩
    have sl : sd.val.length = 66 := sd.property
    have al : a.val.length = 2 := a.property
    have e4 : (back s3).val = sd.val.take 64 ++ a.val := by
      rw [hback, hs3, hs2, to_slice_val]; simp [List.setSlice!, sl, al, List.take_of_length_le al.le]
    have e5 : bytes (back s3).val = List.ofFn k'.seed ++ List.ofFn rnd ++ toLE 2 i.val := by
      rw [e4, bytes_append, bytes_take, h2, ha, show bytes (List.map UScalar.mk i.bv.toLEBytes) = Rust.le 2 i.val from toLE_bytes 2 i.bv]
      simp [Rust.le, toLE, List.range_succ]
    unfold hash.InputHash.stream
    step with V.stream h.hash _ x hash.COINS s4 hi.hash as ⟨st, hst⟩
    rw [hs4, to_slice_val, e5, show byte hash.COINS = 3 by simp [hash.COINS]; rfl] at hst
    step with attempt_spec V hk hi hc st _ hst as ⟨r, _, hr⟩
    replace hr : Ends r (f i.val) := hf ▸ hr
    rw [show 4096 - i.val = 4096 - (i.val + 1) + 1 by omega, List.range'_succ, firstBody] at h3 h4
    cases r with
    | Ok body =>
      rw [if_pos (by rw [hr.1]; rfl)] at h3 h4
      exact (spec_ok _).2 <| .inr ⟨_, rfl, by simp [h4, hr.2], h3.trans hr.1, rfl⟩
    | Err dr =>
      rw [if_neg (by rw [hr.1]; simp)] at h3 h4
      have := usize_big
      step as ⟨d', hd'⟩
      refine .inl ⟨_, rfl, by simp [hd', h1], ?_, h3, by simp [h4, hd', hr.2]⟩
      dsimp only
      rw [e5, List.take_left' (by simp)]
  · rintro it it' ⟨d, sd⟩ e ⟨h1, h2, h3, h4⟩
    simp only [prove.SecretKey.prove_observed_loop.body, e, bind_tc_ok]
    rw [hM, show max (0#u16).val 4096 = 4096 from rfl] at h3 h4
    exact ⟨_, rfl, by simpa [firstBody] using h4.symm, h3, rfl⟩
/-- The result of the call is the proof o. -/
def Gave (r : core.result.Result verify.Proof error.Error) (o : Option Bytes) : Prop := match r with
  | .Ok p => p.to_bytes ⦃ v => o = some (bytes v.val) ⦄ ∧ ∃ b, IsClaim p.claim b
  | .Err e => o = none ∧ e = .ProvingFailed
theorem observed_spec {sk k'} (hk : IsSecretKey V sk k') (x : Slice U8) (rnd : Word) {m}
    (hm : Common.fixed g (prove rule k' (input x) (fixed 32 rnd.val)) = .pure m) :
    prove.SecretKey.prove_observed sk x rnd (alloc.vec.Vec.new _) ⦃ r l => l.val = m.2.2.2.filterMap dropped ∧ Gave r m.1 ⦄ := by
  unfold prove.SecretKey.prove_observed keys.SecretKey.public_key
  rw [run_prove] at hm
  replace hm := (pure_inj hm).symm
  simp only [bind_tc_ok]
  step with input_new_spec V sk.public _ hk.key.hash x as ⟨h, hi⟩
  step with dot_spec V hi sk.k.deref (by simpa using hk.tk.1) (fun i hi n hn => by have := hk.tk.2 i (by simpa using hi) n hn; simp only [deref_val]; omega) as ⟨w, hw⟩
  rw [deref_val, hk.ek] at hw
  step with shortest_spec w (by rw [hw]; exact dot_lt _ _) as ⟨o, ho⟩
  rw [hw] at ho
  cases o with
  | none => rw [ho] at hm; rw [hm]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some cl =>
    obtain ⟨claim, e, hc⟩ := ho
    rw [e, proved] at hm
    dsimp only
    step as ⟨s1, b1, _, l1, hb1⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩
    step as ⟨s4, b2, _, l2, hb2⟩; step as ⟨s5, hs5⟩; step as ⟨s6, hs6⟩
    have a1 : sk.seed.val.length = 32 := sk.seed.property
    have a2 : rnd.val.length = 32 := rnd.property
    have hs : (bytes (b2 s6).val).take 64 = List.ofFn k'.seed ++ List.ofFn (fixed 32 rnd.val) := by
      rw [← hk.seed, ofFn_fixed _ _ a1, ofFn_fixed _ _ a2, ← bytes_append, ← bytes_take, hb2, hb1, hs6, hs5, hs3, hs2, to_slice_val, to_slice_val]
      simp [List.setSlice!, a1, a2, List.take_of_length_le, List.take_append]
    refine spec_mono (attempts_spec V hk hi hc _ _ hs) fun ⟨r, l⟩ ⟨h1, h2⟩ => ?_
    generalize firstBody _ _ = M at hm h1 h2
    subst hm
    refine ⟨h1, ?_⟩
    cases r with
    | Ok p => exact ⟨spec_mono (to_bytes_spec p (h2.2 ▸ hc)) fun v hv => by dsimp only; rw [h2.1, hv]; rfl, _, h2.2 ▸ hc⟩
    | Err _ => exact ⟨congrArg (Option.map _) h2.1, h2.2⟩
omit X D in
theorem proves_by : ProvesBy rule := fun X D g ⟨V⟩ hD seed x rnd => by
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (from_seed_spec V hD seed)
  obtain ⟨m, hm⟩ : ∃ m, _ = PMF.pure m := ⟨_, run_prove g rule (keyOf g (fixed 32 seed.val)) (input x) (fixed 32 rnd.val)⟩
  obtain ⟨⟨r, l⟩, e, h1, h2⟩ := spec_imp_exists (observed_spec V hk x rnd hm)
  have e' : prove.SecretKey.prove k x rnd = ok r := by unfold prove.SecretKey.prove; rw [e]; simp
  simp only [proves, drops, ek, e, e', bind_tc_ok, spec_ok, fixed_map, fixed_bind, run_expandSeed, PMF.pure_bind, hm]
  cases r with
  | Ok p =>
    obtain ⟨v, ev, hv⟩ := spec_imp_exists h2.1
    simp only [ev, bind_tc_ok, spec_ok]
    rw [hv, show l.val = _ from h1]
  | Err _ => simp only [spec_ok]; rw [show m.1 = none from h2.1, show l.val = _ from h1]
omit X D in
theorem handsOver : HandsOver := fun X D g ⟨V⟩ hD seed x rnd => spec_mono (from_seed_spec V hD seed) fun k hk => by
  unfold prove.SecretKey.prove
  step with observed_spec V hk x rnd (run_prove g rule _ _ _) as ⟨r, l, _, h⟩
  cases r with
  | Ok p => obtain ⟨b, hb⟩ := h.2; exact parse_back p hb
  | Err e => exact h.2
omit X D in
theorem evaluates_model : Evaluates := fun X D g ⟨V⟩ hD seed x => by
  unfold evaluates function.SecretKey.evaluate keys.SecretKey.public_key
  rw [fixed_bind, run_expandSeed, PMF.pure_bind, run_evaluate]
  step with from_seed_spec V hD seed as ⟨sk, hk⟩
  step with input_new_spec V sk.public _ hk.key.hash x as ⟨h, hi⟩
  step with dot_spec V hi sk.k.deref (by simpa using hk.tk.1) (fun i hi n hn => by have := hk.tk.2 i (by simpa using hi) n hn; simp only [deref_val]; omega) as ⟨w, hw⟩
  rw [deref_val, hk.ek] at hw
  step with output_spec V hi w (by rw [hw]; exact dot_lt _ _) as ⟨y, hy⟩
  simp only [function.Output.as_bytes, bind_tc_ok, spec_ok, hy, hw]
omit X D in
theorem generates : Generates := fun X D g ⟨V⟩ hD seed => by
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (from_seed_spec V hD seed)
  obtain ⟨r1, r2, r3⟩ := keyOf_reads g (fixed 32 seed.val)
  refine ⟨?_, fun x π => ?_⟩
  · simp only [publicKey, ek, keys.SecretKey.public_key, keys.PublicKey.as_bytes, bind_tc_ok, spec_ok, fixed_map, run_expandSeed,
      PMF.pure_bind, deref_val, hk.key.bytes]
  · simp only [verifiesOwn, ek, keys.SecretKey.public_key, bind_tc_ok]
    rw [fixed_bind, run_expandSeed, PMF.pure_bind, run_verify, show cat1.body = 852 from rfl, show Shared.draw cat1 _ = sharedOf g from rfl, r2, r3]
    exact spec_mono (checks_spec V hk.key x π) fun o h => by rw [h]; simp only [r1, true_and]
omit X D in
theorem codeCorrect : CodeCorrect := fun X D g hX hD seed x rnd pk π e1 e2 => by
  have c := Correct.Main.correct cat1 rule g (fixed 32 seed.val) (input x) (fixed 32 rnd.val) allSized.1
  obtain ⟨m, hm⟩ : ∃ m, _ = PMF.pure m := ⟨_, run_prove g rule (keyOf g (fixed 32 seed.val)) (input x) (fixed 32 rnd.val)⟩
  have h1 := (generates X D g hX hD seed).1
  have h2 := proves_by X D g hX hD seed x rnd
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (verifies_model X D g hX hD pk x π)
  rw [e1, spec_ok, fixed_map, run_expandSeed, PMF.pure_bind] at h1
  rw [e2, spec_ok] at h2
  obtain ⟨l, -, h2⟩ := spec_imp_exists h2
  rw [fixed_map, fixed_bind, run_expandSeed, PMF.pure_bind, hm, PMF.pure_bind] at h2
  refine spec_mono (evaluates_model X D g hX hD seed x) fun y hy => ?_
  rw [fixed_bind, run_expandSeed, PMF.pure_bind] at hy c
  simp only [Vrf.Core.Scheme.fails, fixed_bind, fixed_map, hy, hm, PMF.pure_bind, pure_inj h1] at c
  rw [show m.1 = some (bytes π.val) from (Prod.ext_iff.1 (pure_inj h2)).1, Option.elim_some, fixed_map, ho, PMF.pure_bind] at c
  have := not_or.1 (pure_inj (b := False) c).mp
  rw [eo, not_not.1 this.2]
end VrfRefine.LatticeVrf
