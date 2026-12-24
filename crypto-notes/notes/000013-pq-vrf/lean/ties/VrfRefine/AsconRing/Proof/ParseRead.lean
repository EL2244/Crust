import VrfRefine.AsconRing.Proof.Layout
/-! # Reading proofs -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open proof primitives.field

@[simp] theorem GARBLED_eq : GARBLED = ok 13152#usize := eq_ok <| by unfold GARBLED; step*
@[simp] theorem CHALLENGE_eq : CHALLENGE = ok 35264#usize := eq_ok <| by unfold CHALLENGE; step*
@[simp] theorem COMMITMENTS_eq : COMMITMENTS = ok 32448#usize := eq_ok <| by unfold COMMITMENTS; step*
@[simp] theorem SEEDS_eq : SEEDS = ok 18880#usize := eq_ok <| by unfold SEEDS; step*
@[simp] theorem COUNTER_eq : COUNTER = ok 35392#usize := eq_ok <| by unfold COUNTER; step*
@[simp] theorem POLYNOMIAL_eq : POLYNOMIAL = ok 17856#usize := eq_ok <| by unfold POLYNOMIAL; step*
@[simp] theorem ALPHA_eq : ALPHA = ok 17344#usize := eq_ok <| by unfold ALPHA; step*
@[simp] theorem FIRST_MESSAGE_eq : FIRST_MESSAGE = ok 448#usize := eq_ok <| by unfold FIRST_MESSAGE; step*
@[simp] theorem SALT_eq : SALT = ok 320#usize := eq_ok <| by unfold SALT; step*

theorem read_correction_spec (b : Slice U8) (s : Usize) (h : s.val + 1195 ≤ 8 * b.val.length) (h' : s.val + 1195 ≤ Usize.max) :
    read_correction b s ⦃ r => words r.val = cut (bnum b.val) s.val 1195 ⦄ := by
  unfold read_correction read_correction_loop
  simp only [WITNESS_BITS_eq, bind_tc_ok]
  step as ⟨z, hz⟩
  refine index_loop _ (fun k (x : Array U64 19#usize) => words x.val = cut (bnum b.val) s.val k) _ _ _ _ (by simp)
    (by simp [hz, cut, Nat.mod_one]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [read_correction_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, hx, hy, hp, cut, cut, mod_add _ i.val 1, Nat.shiftRight_add, Nat.mod_mod]
  · intro it it' w e hw
    simp only [read_correction_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
theorem first_read (b : Slice U8) (h : b.val.length = 4428) : FirstMessage.read b 448#usize ⦃ r => match r with
    | .Ok f => First (bnum b.val) (8 * 56) f
    | .Err x => cut (bnum b.val) (8 * 56 + 11 * 1195) 7 ≠ 0 ∧ x = .MalformedProof ⦄ := by
  have l0 : ∀ c, FirstMessage.read_loop0 ⟨0#usize, 11#usize⟩ b 448#usize c
      ⦃ r => ∀ g < 11, words r.val[g]!.val = cut (bnum b.val) (8 * 56 + 1195 * g) 1195 ⦄ := fun c => by
    unfold FirstMessage.read_loop0
    refine spec_mono (fill_loop _ (fun g (x : Array U64 19#usize) => words x.val = cut (bnum b.val) (8 * 56 + 1195 * g) 1195)
      _ _ _ (by simp) le_rfl ?_ ?_) fun r hr g hg => hr.1 g (by simp) hg
    · intro i it it' x _ hi e _ _
      simp only [FirstMessage.read_loop0.body, e, bind_tc_ok, WITNESS_BITS_eq]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step with read_correction_spec as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨y, by rw [hy, hq, hp, Nat.mul_comm], by rw [hz]⟩
    · intro it it' w e
      simp only [FirstMessage.read_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  have l1 : ∀ c, FirstMessage.read_loop1 ⟨0#usize, 312#usize⟩ b 448#usize c
      ⦃ r => ∀ g < 312, r.val[g]!.val = cut (bnum b.val) (8 * 56 + 8 * 1644 + 12 * g) 12 ⦄ := fun c => by
    unfold FirstMessage.read_loop1
    refine spec_mono (fill_loop _ (fun g (x : U64) => x.val = cut (bnum b.val) (8 * 56 + 8 * 1644 + 12 * g) 12)
      _ _ _ (by simp) le_rfl ?_ ?_) fun r hr g hg => hr.1 g (by simp) hg
    · intro i it it' x _ hi e _ _
      simp only [FirstMessage.read_loop1.body, e, bind_tc_ok, MASKS_eq, GARBLED_eq]
      step as ⟨o, ho⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨y, by rw [hy, hq, hp, ho, Nat.mul_comm]; rfl, by rw [hz]⟩
    · intro it it' w e
      simp only [FirstMessage.read_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  unfold FirstMessage.read
  simp only [WITNESS_BITS_eq, GARBLED_eq, bind_tc_ok, params.GROUPS, params.PRODUCTS]
  step as ⟨e, he⟩
  step as ⟨p, hp⟩
  step as ⟨n, hn⟩
  step as ⟨y, hy⟩
  rw [hp, hn, he] at hy
  split
  · rename_i c
    exact (spec_ok _).2 ⟨fun z => by simp [UScalar.eq_equiv] at c; exact c (hy.trans z), rfl⟩
  · rename_i c
    step as ⟨z, _⟩
    step with l0 as ⟨u, hu⟩
    step with l1 as ⟨v, hv⟩
    exact ⟨hu, by simp [UScalar.eq_equiv] at c; exact c.symm.trans hy, hv⟩
theorem read_elements_spec (N : Usize) (b : Slice U8) (s : Usize) (h : s.val + 128 * N.val ≤ 8 * b.val.length)
    (h' : s.val + 128 * N.val ≤ Usize.max) :
    read_elements N b s ⦃ r => ∀ i < N.val, r.val[i]!.val = cut (bnum b.val) (s.val + 128 * i) 128 ⦄ := by
  unfold read_elements read_elements_loop
  refine spec_mono (fill_loop _ (fun g (x : U128) => x.val = cut (bnum b.val) (s.val + 128 * g) 128)
    _ _ _ (by simp) le_rfl ?_ ?_) fun r hr g hg => hr.1 g (by simp) hg
  · intro i it it' x _ hi e _ _
    simp only [read_elements_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy, _⟩
    step as ⟨z, hz⟩
    exact ⟨y, by rw [hy, hq, hp]; rfl, by rw [hz]⟩
  · intro it it' w e
    simp only [read_elements_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem opening_read (b : Slice U8) (h : b.val.length = 4428) : Opening.read b ⦃ r => match r with
    | .Ok o => Last (bnum b.val) o ∧ Allowed (chal o.challenge.val 0) ∧ o.seeds.val.length = (opened (chal o.challenge.val 0)).length
    | .Err x => (let c := chal (bnum b.val) (8 * 4408)
        ¬ (Allowed c ∧ ∀ k, (opened c).length ≤ k → k < 106 → cut (bnum b.val) (8 * 2360 + 128 * k) 128 = 0)) ∧
        x = .MalformedProof ⦄ := by
  have l0 : ∀ u : Usize, u.val ≤ 106 → Opening.read_loop0 ⟨u, 106#usize⟩ b 0#u128
      ⦃ r => r.val = 0 ↔ ∀ k, u.val ≤ k → k < 106 → cut (bnum b.val) (8 * 2360 + 128 * k) 128 = 0 ⦄ := fun u hu => by
    unfold Opening.read_loop0
    refine index_loop _ (fun j (r : U128) => u.val ≤ j ∧
      (r.val = 0 ↔ ∀ k, u.val ≤ k → k < j → cut (bnum b.val) (8 * 2360 + 128 * k) 128 = 0)) _ _ _ _ hu
      ⟨le_rfl, by simp; omega⟩ ?_ ?_
    · rintro i it it' x hi e ⟨h1, hx⟩
      simp only [Opening.read_loop0.body, e, bind_tc_ok, SEEDS_eq, lift]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨y, hy, _⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, hx, hy, hq, hp]
      refine ⟨fun ⟨u, v⟩ k h1 h2 => ?_, fun v => ⟨fun k h1 h2 => v k h1 (by omega), v _ h1 (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with c | rfl
      exacts [u k h1 c, v]
    · intro it it' w e hw
      simp only [Opening.read_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hw.2⟩
  have l1 : ∀ u : Usize, u.val ≤ 106 → Opening.read_loop1 ⟨0#usize, u⟩ b (alloc.vec.Vec.with_capacity U128 u)
      ⦃ r => r.val.length = u.val ∧ ∀ k < u.val, r.val[k]!.val = cut (bnum b.val) (8 * 2360 + 128 * k) 128 ⦄ := fun u hu => by
    unfold Opening.read_loop1
    refine index_loop _ (fun j (r : alloc.vec.Vec U128) => r.val.length = j ∧
      ∀ k < j, r.val[k]!.val = cut (bnum b.val) (8 * 2360 + 128 * k) 128) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' x hi e ⟨h1, hx⟩
      simp only [Opening.read_loop1.body, e, bind_tc_ok, SEEDS_eq]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨y, hy, _⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [hz, h1], fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [← hx k c, hz]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h1 ▸ c)]
      · rw [hz, cut, ← hp, show 8 * 2360 + p.val = q.val from hq.symm, ← hy, ← h1]; simp
    · intro it it' w e hw
      simp only [Opening.read_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hw⟩
  have l2 : ∀ c, Opening.read_loop2 ⟨0#usize, 11#usize⟩ b c
      ⦃ r => ∀ g < 11, words r.val[g]!.val = cut (bnum b.val) (8 * 4056 + 256 * g) 256 ⦄ := fun c => by
    unfold Opening.read_loop2
    refine spec_mono (fill_loop _ (fun g (x : Array U64 4#usize) => words x.val = cut (bnum b.val) (8 * 4056 + 256 * g) 256)
      _ _ _ (by simp) le_rfl ?_ ?_) fun r hr g hg => hr.1 g (by simp) hg
    · intro i it it' x _ hi e _ _
      simp only [Opening.read_loop2.body, e, bind_tc_ok, COMMITMENTS_eq]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨y, by rw [hy, hq, hp]; rfl, by rw [hz]⟩
    · intro it it' w e
      simp only [Opening.read_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  unfold Opening.read
  simp only [CHALLENGE_eq, bind_tc_ok, params.GROUPS, params.MAX_OPENED_SEEDS]
  step as ⟨c, hc, _⟩
  have ec : chal c.val 0 = chal (bnum b.val) (8 * 4408) := by rw [hc]; exact chal_cut ..
  step as ⟨o, ho⟩
  by_cases a : Allowed (chal c.val 0)
  · rw [ho, if_pos a]
    step as ⟨v, hv⟩
    have lv : v.val.length = (opened (chal c.val 0)).length := by simpa using hv.2.length_eq
    have le : v.len.val ≤ 106 := by have := a.2; simpa [lv]
    step with l0 _ le as ⟨u, hu⟩
    rw [vec_len_val, lv] at hu
    split
    · rename_i z
      refine (spec_ok _).2 ⟨fun w => ?_, rfl⟩
      simp [UScalar.eq_equiv] at z
      exact z (hu.2 (ec ▸ w.2))
    · rename_i z
      simp [UScalar.eq_equiv] at z
      step with l1 _ le as ⟨s, hs, hs'⟩
      step with l2 as ⟨t, ht⟩
      rw [vec_len_val, lv] at hs hs'
      refine ⟨⟨hs ▸ a.2, fun i hi => ?_, ht, hc⟩, a, hs⟩
      by_cases w : i < (opened (chal c.val 0)).length
      · exact hs' i w
      · rw [hu.1 z i (by omega) hi, getElem!_neg (alloc.vec.Vec.val s) _ (by omega), default_val]
  · rw [ho, if_neg a]
    exact (spec_ok _).2 ⟨fun w => a (ec ▸ w.1), rfl⟩
theorem residual (x : error.Error) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual proof.Proof
    (core.convert.FromSame error.Error) (.Err x) = ok (.Err x) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem from_bytes_lays (b : Slice U8) : proof.Proof.from_bytes b ⦃ r => match r with
    | .Ok p => b.val.length = 4428 ∧ Lays (bnum b.val) p ∧ Allowed (chal p.opening.challenge.val 0) ∧
        p.opening.seeds.val.length = (opened (chal p.opening.challenge.val 0)).length
    | .Err x => decode (bytes b.val) = none ∧ x = if b.val.length ≠ 4428 then .ProofLength b.len else .MalformedProof ⦄ := by
  unfold proof.Proof.from_bytes
  simp only [proof.Proof.BYTES, FIRST_MESSAGE_eq, SALT_eq, ALPHA_eq, POLYNOMIAL_eq, COUNTER_eq, bind_tc_ok, lift]
  split
  · rename_i c
    have c : b.val.length ≠ 4428 := by simpa [UScalar.eq_equiv] using c
    exact (spec_ok _).2 ⟨if_neg fun h => c (by simpa using h.1), (if_pos c).symm⟩
  rename_i c
  have c : b.val.length = 4428 := by simpa [UScalar.eq_equiv] using c
  step with first_read b c as ⟨f, hf⟩
  rcases f with f | x
  swap
  · obtain ⟨h, rfl⟩ := hf
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [residual]
    exact (spec_ok _).2 ⟨if_neg fun w => h (word_zero.1 w.2.1), by simp [c]⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with opening_read b c as ⟨o, ho⟩
  rcases o with o | x
  swap
  · obtain ⟨h, rfl⟩ := ho
    simp only [bind_tc_ok]
    rw [residual]
    exact (spec_ok _).2 ⟨if_neg fun w => h ⟨⟨w.2.2.1, w.2.2.2.1⟩, fun k h1 h2 => word_zero.1 (w.2.2.2.2 k h1 h2)⟩, by simp [c]⟩
  simp only [bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨s, hs, _⟩
  step with read_elements_spec as ⟨α, hα⟩
  step with read_elements_spec as ⟨a, ha⟩
  step as ⟨t, ht⟩
  refine ⟨c, ⟨hv, hs, hf, hα, ha, ho.1, ?_⟩, ho.2⟩
  rw [UScalar.cast_val_eq, ht]; exact Nat.mod_mod _ _
theorem from_bytes_spec (b : Slice U8) : proof.Proof.from_bytes b ⦃ r => match r with
    | .Ok p => ∃ v π e, decode (bytes b.val) = some (v, π, e) ∧ Shows p v π e
    | .Err x => decode (bytes b.val) = none ∧ x = if b.val.length ≠ 4428 then .ProofLength b.len else .MalformedProof ⦄ :=
  spec_mono (from_bytes_lays b) fun r h => match r, h with
    | .Ok _, h => h.2.1.decode (by simpa using h.1) h.2.2.1 h.2.2.2
    | .Err _, h => h
end VrfRefine.AsconRing
