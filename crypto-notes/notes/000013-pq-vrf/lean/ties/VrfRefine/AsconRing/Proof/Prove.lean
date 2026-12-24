import VrfRefine.AsconRing.Proof.Prover
import VrfRefine.AsconRing.Proof.Verify
import VrfRefine.AsconRing.Proof.Interpolate
/-! # The prover -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open Vrf.Vole (val)
variable [X : Ext] {u : params.Suite} {T : Tables}

omit X in
theorem along_comp {K ι κ : Type} [Field K] [Fintype K] (e : κ → ι) (φ : (κ → K) → K) (a b : ι → K) (k) :
    along φ (fun w => a (e w)) (fun w => b (e w)) k = along (fun x => φ fun w => x (e w)) a b k := rfl
/-- What the prover returns for the string w, which meets the constraints. -/
theorem prove_spec (hX : Computes X u T) {s : proof.Statement} {R} (hs : s.suite = u) (hR : Loaded X s.ring R) (v) (w : Array U64 19#usize)
    (hw : words w.val < 2 ^ 1195) (c : Array U8 60#usize) (ok : W.R.Holds
      (T.st R (input s.input) (bytes s.message.val) (state v), (), fun _ _ => ()) (Sum.elim 0 (label w))) :
    voleith.prove s v w c ⦃ r => let x := T.st R (input s.input) (bytes s.message.val) (state v)
      let π := (val T.g ((seeded (bnum c.val)).prove (x, (), fun _ _ => ()) (Sum.elim 0 (label w)))).map unseeded
      match r with
      | .Ok p => ∃ q e, π = some q ∧ Shows p (state v) q e ∧ val T.g (ground x q) = e.toNat
      | .Err e => e = .NoChallenge ∧ π = none ⦄ := by
  have := @usize_big
  unfold voleith.prove
  simp only [lift, bind_tc_ok, hs]
  refine spec_bind (read_block_spec _ _ (by simp) (by simp; omega)) fun r ⟨_, r0⟩ => spec_bind (read_block_spec _ _ (by simp) (by simp; omega))
    fun a ⟨_, ha⟩ => spec_bind (read_block_spec _ _ (by simp) (by simp; omega)) fun b ⟨_, hb⟩ => spec_bind (hX.salt s R v r hs hR) fun h0 e0 =>
    spec_bind (new_tree_spec hX h0 _) fun t ⟨t1, t2, t3, k2, k3⟩ => spec_bind (sums_spec hX t1) fun (z, l) ⟨z1, z2, l1⟩ => ?_
  rw [to_slice_val] at r0 ha hb
  generalize hr : (fun p : G.Pos => (∑ j with j p.2 = 1, strAt (tapes T t) p.1 j : Str)) = ρ at z1
  step as ⟨i, hi⟩
  step as ⟨d, d1, d2⟩
  have hi : i.val = 48 := hi
  refine spec_bind (masks_spec hX z1 z2 h0 w hw d (by scalar_tac)) fun m hm => ?_
  have co : ∀ (k : W.S.Mask) (j : ℕ), j < 7 → bit d.val[mask k]!.val j = bit (bnum c.val) (384 + 8 * mask k + j) := fun k j _ => by
    have := mask_lt k
    rw [bit, bit, testBit_bnum, show (384 + 8 * mask k + j) / 8 = 48 + mask k by omega, show (384 + 8 * mask k + j) % 8 = j by omega,
      d1, hi, List.getElem!_drop, to_slice_val]
  generalize hy : (fun m : W.S.Mask => Gadget.mask (S := G) (fun p => (∑ j, strAt (tapes T t) p.1.1 j).2 m p.1.2)
    fun b => bit d.val[mask m]!.val b) = y at hm
  refine spec_bind (slopes_spec w m.slopes hm.slopes) fun p hp => spec_bind (all_lines_spec z1 m.intercepts hm.intercepts) fun q hq =>
    spec_bind (corrections_spec z2 w hw) fun f ⟨f1, f2⟩ => ?_
  have sl : ∀ k : Fin 8, el m.slopes.val[k.val]! = _ := fun k => hm.slopes (.inl (.inl k))
  have ic : ∀ k : Fin 8, el m.intercepts.val[k.val]! = _ := fun k => hm.intercepts (.inl k)
  have sends : Sends ⟨f, m.garbled⟩ (fun i => label f.val[i.1.val]!, fun _ p => (p.2 trivial).elim)
    fun e k => bit m.garbled.val[Crt.index e]!.val (mask k) := ⟨f1, hm.narrow, fun _ => rfl, fun _ _ => rfl⟩
  rw [← deref_val] at hp hq
  have zero : ∀ k, constraint setup.β (setup.data (T.st R (input s.input) (bytes s.message.val) (state v))) k
      (fun w => el (alloc.vec.Vec.deref p).val[wire w]!) = 0 := fun k => (congrArg _ (funext hp.wit)).trans ((ok fun e => e.elim).2 [()] rfl k)
  generalize hu : ((up (Sum.elim 0 (label w) : Vrf.Vole.Bits W.S.Wit) fun a => y (.inr a), fun m => y (.inl m)) : W.S.Tags) = U at hp
  generalize hv : Shape.tags (S := W.S) ρ (hashes T (digest h0) (Shape.label (S := W.S) ρ)) = V at hq ic
  replace sl : ∀ k : Fin 8, el m.slopes.val[k.val]! = U.2 (.inl k) := hu ▸ sl
  refine spec_bind (first_bytes_spec sends) fun g ⟨g1, g2, g3⟩ => spec_bind (hX.first h0 _ g (by rw [deref_val]; exact l1.1) g1) fun h1 e1 =>
    spec_bind (hX.matrix h1) fun M ⟨M1, M2⟩ => ?_
  rw [g2, g3, deref_val, show commitments l.val = _ from funext₂ l1.eq] at e1
  rw [← deref_val] at M1 M2
  refine spec_bind (line_check_spec _ _ M1 M2 hp Empty.elim) fun α hα => spec_bind (line_check_spec _ _ M1 M2 hq Empty.elim) fun β hβ =>
    spec_bind (hX.second h1 α β) fun h2 e2 => spec_bind (constraints_spec hX hs hR v h2) fun K hK => ?_
  rw [hβ] at e2
  obtain ⟨A, eA, hA⟩ := spec_imp_exists (along_spec hK (lineDeg_sum (fun k => circuitDegree _ _ _ _ k) _) _ _ hp.size hq.size
    (sum_eq_zero fun k _ => mul_eq_zero_of_right _ (zero k)))
  rw [← bind_assoc_eq, eA, bind_tc_ok]
  simp only [funext hp.wit, funext hq.wit] at hA
  replace hA := fun k h => (hA k h).trans (along_comp (fun w => (.inl (.inr w) : W.S.Wit ⊕ W.S.Pad)) _ U.1 V.1 k)
  refine spec_bind (polynomial_spec A m hA sl ic) fun (o, o0) ⟨y1, y2⟩ => spec_bind (hX.third h2 o o0) fun h3 e3 =>
    spec_bind (grind_spec hX h3) fun o' ho => ?_
  dsimp only at y1 y2
  rw [y2] at e3
  let C : Course T (T.st R (input s.input) (bytes s.message.val) (state v)) (label w) (bnum c.val) (tapes T t) :=
    ⟨digest h0, digest h1, digest h2, digest h3, ρ, y, _, _, U, V, elements α.val, _, r0 ▸ e0, hr.symm,
      hy.symm.trans (funext fun k => congrArg _ (funext fun j => co k j j.2)), fun i => f2 i.1, hm.garbled, hu.symm, hv.symm, e1, hα, e2, y1, e3⟩
  have hτ : ∀ i j, tapes T t i j = T.g (.leaf C.σ i j (seedAt t (spotOf ⟨i, j⟩))) := fun i j => by rw [tapes, t1.salt]
  have pv := C.val_prove (t2.trans ha) (t3.trans hb) k2 k3 hτ
  rcases o' with _ | ⟨n, x⟩
  · exact (spec_ok _).2 ⟨rfl, pv.trans (congrArg _ (List.find?_eq_none.2 fun i _ h => ho i i.2 (of_decide_eq_true h)))⟩
  · obtain ⟨j, j1, j2, j3, j4, j5⟩ := ho
    refine spec_bind (open_spec t1 x (j4 ▸ j2.2) l.deref (by rw [deref_val]; exact l1.1)) fun o ⟨o1, o2⟩ => (spec_ok _).2 ?_
    rw [← j4, deref_val] at o2
    have lt : x.val / 2 ^ 121 < 2 ^ 7 := j5 ▸ j2.1
    refine ⟨C.proof (seedAt t) j, .ofNat 7 (x.val / 2 ^ 121), pv.trans (congrArg _ (find_first j2 j3)),
      ⟨rfl, r0.symm, sends, ?_, by rw [o1]; exact Nat.mod_eq_of_lt lt, rfl, rfl, j1⟩,
      (C.val_ground (t2.trans ha) (t3.trans hb) k2 k3 hτ ok j2).trans (j5.trans (Nat.mod_eq_of_lt lt).symm)⟩
    exact { o2 with hidden := fun i => (l1.eq i _).symm.trans (o2.hidden i) }
theorem with_coins_spec (hX : Computes X u T) {s : proof.Statement} {R} (hs : s.suite = u) (hR : Loaded X s.ring R) (k : keys.SecretKey)
    (hk : k.k3.val < 2 ^ 32) (c) : keys.SecretKey.prove k s c ⦃ r =>
      let x := input s.input; let m := bytes s.message.val; let v := T.value (key k) x
      let π := fun i => T.prove (key k) R x m i (bnum c.val)
      let Last := fun i => R i = T.pk (key k) ∧ ∀ j > i, R j ≠ T.pk (key k)
      match r with
      | .Ok p => ∃ i q e, Last i ∧ π i = some q ∧ Shows p v q e ∧ val T.g (ground (T.st R x m v) q) = e.toNat
      | .Err e => e = .NotInRing ∧ (∀ i, R i ≠ T.pk (key k)) ∨ e = .NoChallenge ∧ ∃ i, Last i ∧ π i = none ⦄ := by
  unfold keys.SecretKey.prove
  refine spec_bind (evaluates k hk hX).1 fun p hp => spec_bind (selector_for_spec hR p) fun o ho => ?_
  rw [hp] at ho
  rcases o with b | e
  · obtain ⟨i, i1, i2, i3⟩ := ho
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (value_spec hX k hk _) fun v hv => spec_bind (witness_spec hX k hk s.input b _ i3) fun w ⟨w1, w2⟩ => ?_
    have ok := setup.honest In Bytes Vrf.Ring.Code.basis (T.st R (input s.input) (bytes s.message.val) (T.value (key k) (input s.input)))
      (key k, i) ⟨i1, rfl⟩ _ ((PMF.mem_support_pure_iff _ _).2 rfl)
    refine spec_mono (prove_spec hX hs hR v w w1 c (by rw [hv, w2]; exact ok)) fun r hr => ?_
    rw [hv, w2] at hr
    rcases r with p | e
    · obtain ⟨q, e, h⟩ := hr
      exact ⟨i, q, e, ⟨i1, i2⟩, h⟩
    · exact .inr ⟨hr.1, i, ⟨i1, i2⟩, hr.2⟩
  · obtain ⟨rfl, h⟩ := ho
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok]
    exact .inl ⟨trivial, h⟩
theorem proves : Proves u T := by
  intro k s R c hk hs hX hR
  unfold proveBytes
  refine spec_bind (with_coins_spec hX hs hR k hk c) fun r hr => ?_
  rcases r with p | e
  · obtain ⟨i, q, e, h1, h2, h3, h4⟩ := hr
    exact spec_bind (to_bytes_spec h3) fun b hb => (spec_ok _).2 ⟨i, q, e, h1, h2, hb, h4⟩
  · exact (spec_ok _).2 hr
theorem rereads : Rereads u T := fun k s R c hk hs hX hR => spec_mono (with_coins_spec hX hs hR k hk c) fun r hr p e => by
  subst e
  obtain ⟨i, q, e, -, -, h, -⟩ := hr
  refine spec_mono (to_bytes_spec h) fun b hb => ?_
  obtain ⟨r, e1, e2⟩ := spec_imp_exists (from_bytes_spec b.to_slice)
  rw [e1]
  rw [to_slice_val, hb] at e2
  rcases r with p' | x
  · obtain ⟨_, _, _, d, h'⟩ := e2
    simp only [Option.some.injEq, Prod.mk.injEq] at d
    obtain ⟨d1, d2, d3⟩ := d
    rw [← d1, ← d2, ← d3] at h'; rw [h.inj h']
  · exact (Option.some_ne_none _ e2.1).elim
end VrfRefine.AsconRing
