import VrfRefine.AsconVrf.Proof.Lines
import Vrf.Vole.Proof.CompleteAlg
import Vrf.Symmetric.Ascon.Main
/-! # The degree check -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.degree_check

theorem COUNT_spec : ascon.constraints.RoundConstraints.COUNT ⦃ r => r.val = 1280 ⦄ := by
  unfold ascon.constraints.RoundConstraints.COUNT ascon.state.STATE_BITS; step*
attribute [local step] COUNT_spec
theorem point_of {v : alloc.vec.Vec U128} {n} {l : List U128} (e : v.val = (alloc.vec.Vec.with_capacity U128 n).val ++ l)
    (a : l.length = (840#usize).val) {x : Wit → Gf 128} (h : ∀ j < (840#usize).val, el l[j]! = wire x j) : PointIs v.deref.val x := by
  rw [deref_val, e, with_capacity_val, List.nil_append]
  exact ⟨a, fun k => (h _ k.num_lt).trans (AsconVrf.wire_num x k)⟩
theorem horner (v Δ : Gf 128) (c q : ℕ → Gf 128) : (List.range' 0 (8 - 0)).foldl (fun x m => (x + c m) * Δ + q m) (v * Δ) =
    Δ ^ (8 + 1) * v + ∑ k : Fin 8, (Δ ^ k.val * q (8 - 1 - k) + c (8 - 1 - k) * Δ ^ (k.val + 1)) := by
  simp [List.range', Fin.sum_univ_succ]; ring
theorem basis : ∀ k j : Fin 9, ∑ i : Fin 9, (Gf.ofWord (i + 1) : Gf 128) ^ (k.val + 1) * el LAGRANGE_BASIS.val[i.val]!.val[j.val]! =
    if k = j then 1 else 0 := by
  unfold LAGRANGE_BASIS; decide +kernel
/-- The basis reads the coefficients of a polynomial of degree 9 with a root at zero. -/
theorem interpolate {ι : Type} {φ : (ι → Gf 128) → Gf 128} (h : LineDeg 9 φ) (w v) (z : φ w = 0) (j : Fin 9) :
    ∑ i ∈ Finset.range 9, φ (w + (Gf.ofWord (i + 1) : Gf 128) • v) * el LAGRANGE_BASIS.val[i]!.val[j.val]! = along φ w v (j + 1) := by
  simp only [eval_along h, Finset.sum_range_succ' _ 9, along_zero h, z, zero_mul, add_zero, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_range]
  simp only [← Finset.mul_sum, Finset.sum_range, basis]
  simp
theorem pick (y z : ℕ → Gf 128) (j : Fin 9) :
    ∑ m : Fin 8, ((if m.val = 8 - j.val then z (7 - m) else 0) + if m.val + 1 = 8 - j.val then y (7 - m) else 0) =
      (if j.val < 8 then y j else 0) + if 0 < j.val then z (j - 1) else 0 := by
  fin_cases j <;> simp [Fin.sum_univ_succ, add_comm]
theorem chi_any {P : Cipher.Params} (g h) : val g ((Cipher.chain P).chi h) = fun k => P.toK (val g (Cipher.aes256 h (Fin.val (n := P.nh) k))) := by
  show val g (all fun k : Fin P.nh => P.toK <$> Cipher.aes256 h k.val) = _
  simp only [val_all, val_map]
theorem coeffA_eq {s : Size} (φ) (u v : (PP s).S.Tags) (y z : ℕ → Gf 128) (hy : ∀ m : Fin 8, u.2 (.inl m) = y (7 - m))
    (hz : ∀ m : Fin 8, v.2 (.inl m) = z (7 - m)) (j : Fin 9) : Rel.coeffA φ u v (8 - j) =
      along φ u.1 v.1 (j + 1) + ((if j.val < 8 then y j else 0) + if 0 < j.val then z (j - 1) else 0) := by
  unfold Rel.coeffA
  refine congrArg₂ (· + ·) (congrArg _ (show 8 + 1 - (8 - j.val) = _ by omega)) ?_
  exact (Finset.sum_congr rfl fun (m : Fin 8) _ => by rw [hy, hz]).trans (pick y z j)
@[step] theorem node_spec (i : Usize) (h : i.val < 9) : node i ⦃ r => el r = Gf.ofWord (i.val + 1) ⦄ := by
  unfold node
  step*
  rw [← ofWord_val]; congr 1; scalar_tac
theorem add_row (a : Array U128 9#usize) (i : Usize) (v : U128) (h : i.val < 9) :
    Polynomial.prove_loop0_loop1 ⟨0#usize, ascon.constraints.DEGREE⟩ a i v ⦃ r =>
      ∀ j < 9, el r.val[j]! = el a.val[j]! + el v * el LAGRANGE_BASIS.val[i.val]!.val[j]! ⦄ := by
  unfold Polynomial.prove_loop0_loop1
  have := DEGREE_val
  refine spec_mono (fill_loop _ (fun j x => el x = el a.val[j]! + el v * el LAGRANGE_BASIS.val[i.val]!.val[j]!) _ _ _ (by simp)
    (by simp [this]) ?_ ?_) fun r h j l => h.1 j (by simp) (by omega)
  · intro j it it' x _ hj e _ old
    simp only [Polynomial.prove_loop0_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨g3, ?_, by rw [index_mut_back_post]⟩
    rw [VrfRefine.AsconVrf.Fn.bang] at g_post a_post i1_post
    rw [g3_post, g2_post, g_post, g1_post, i1_post, a_post, old _ (.inr le_rfl)]
  · intro it it' x e
    simp [Polynomial.prove_loop0_loop1.body, e]
theorem add_masks (a : Array U128 9#usize) (y z : Array U128 12#usize) (n : Usize) (h : n.val = 8) :
    Polynomial.prove_loop1 ⟨0#usize, n⟩ y z a ⦃ r => ∀ j < 9, el r.val[j]! = el a.val[j]! +
      ((if j < 8 then el y.val[j]! else 0) + if 0 < j then el z.val[j - 1]! else 0) ⦄ := by
  unfold Polynomial.prove_loop1
  refine index_loop _ (fun k (r : Array U128 9#usize) => ∀ j < 9, el r.val[j]! = el a.val[j]! +
    ((if j < k then el y.val[j]! else 0) + if 0 < j ∧ j ≤ k then el z.val[j - 1]! else 0)) _ _ _ _ (by simp)
    (fun j _ => by rw [if_neg (by simp), if_neg (by simp; omega)]; simp) ?_ ?_
  · intro k it it' x hi e old
    simp only [Polynomial.prove_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun j l => ?_⟩
    have a1 := old k.val (by omega)
    have a2 := old (k.val + 1) (by omega)
    have a3 := old j l
    have lx : x.val.length = 9 := x.property
    rw [VrfRefine.AsconVrf.Fn.bang] at g_post g1_post g3_post g4_post
    simp only [index_mut_back_post, index_mut_back1_post, Array.set_val_eq, i_post, List.getElem!_eq_getElem?_getD] at *
    by_cases c : j = k.val + 1
    · subst c
      rw [List.getElem?_set_self (by simp; omega), Option.getD_some, g5_post, g3_post, List.getElem?_set_ne (by omega), a2, g4_post]
      simp only [lt_self_iff_false, if_false, Nat.not_succ_lt_self, Nat.not_succ_le_self, and_false, Nat.succ_pos, le_refl, and_self,
        if_true, add_zero, zero_add, Nat.add_sub_cancel]
    rw [List.getElem?_set_ne (by omega)]
    by_cases c' : j = k.val
    · subst c'
      rw [List.getElem?_set_self (by omega), Option.getD_some, g2_post, g_post, a1, g1_post]
      simp only [lt_self_iff_false, if_false, Nat.lt_succ_self, if_true, le_refl, Nat.le_succ, zero_add]
      ring
    · rw [List.getElem?_set_ne (by omega), a3]
      simp only [show j < k.val + 1 ↔ j < k.val by omega, show j ≤ k.val + 1 ↔ j ≤ k.val by omega]
  · intro it it' x e old
    simp only [Polynomial.prove_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨x, rfl, fun j l => ?_⟩
    rw [old j l, h, if_congr (and_iff_left (by omega : j ≤ 8)) rfl rfl]
variable {s : Size} {H : Tables s}
variable (H) in
/-- The weights that the second digest gives. -/
def chi (h : Dg) : Fin 1280 → Gf 128 := fun k => toK (ctr H h k)
theorem val_chi (h : Dg) : val (tab H) ((Cipher.chain (PP s)).chi h) = chi H h := chi_any ..
variable [Ext] [C : Computes s H]
theorem chi_spec (h : Array U8 32#usize) (n : Usize) (hn : n.val = 1280) :
    transcript.Transcript.weights h n ⦃ v => Els v.deref.val (chi H (bits 256 h)) ⦄ :=
  spec_mono (weights_spec h n (by omega)) fun v ⟨a, b⟩ => by
    rw [deref_val]; exact ⟨a.trans hn, fun i => b i (by omega)⟩
@[step] theorem degree_recover_spec (h : Array U8 32#usize) (r) (c : Array U128 8#usize) (l : Slice U128) (m : Array U128 12#usize)
    (Δ : U128) {t} {a : Fin 8 → Gf 128} {q} (hr : Evals r t) (ha : Els c.val (a ∘ Fin.rev)) (hq : TagsIs s l.val m q) (hΔ : el Δ ≠ 0) (u) :
    Polynomial.recover h r c l m Δ ⦃ y => y.coefficients = c ∧
      el y.constant = Rel.const ((PP s).R.batch t () u (chi H (bits 256 h))) a q (el Δ) ⦄ := by
  unfold Polynomial.recover Polynomial.recover_loop0 Polynomial.recover_loop1
  have l1 := hq.1.1
  have := usize_big
  rw [LEN_eq]
  step as ⟨n, hn⟩
  refine spec_bind (chi_spec h n hn) fun w hw => ?_
  step as ⟨i, hi⟩
  refine spec_bind (push_loop _ (fun j y => el y = wire ((el Δ)⁻¹ • (q.1 ∘ .inl)) j) _ _ (by simp; omega) ?_ ?_) ?_
  · intro j it it' x hj e hx
    simp only [Polynomial.recover_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨g1, _, ?_, rfl, point1_post⟩
    rw [g1_post, g_post, ← getElem!_pos, hq.1.wire (by simpa using hj), wire_smul, hi, mul_comm]
  · intro it it' x e
    simp [Polynomial.recover_loop0.body, e]
  rintro v ⟨u, u1, u2, u3⟩
  refine spec_bind (hr _ _ _ _ hw (point_of u1 u2 u3)) fun g hg => ?_
  step as ⟨y, hy⟩
  step as ⟨k, hk⟩
  refine spec_bind (fold_loop _ el (fun x j => (x + el c.val[j]!) * el Δ + el m.val[j]!) (fun _ _ => True) _ _ _ (by simp) trivial
    ?_ ?_) ?_
  · intro j it it' x _ hj e _
    simp only [Polynomial.recover_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [constant1_post, g2_post, g1_post, g_post, g3_post, getElem!_pos, getElem!_pos]
  · intro it it' x e
    simp [Polynomial.recover_loop1.body, e]
  rintro z ⟨hz, -⟩
  refine (spec_ok _).2 ⟨rfl, ?_⟩
  rw [hz, hk, hy, hg]
  refine (horner _ _ (fun j => el c.val[j]!) fun j => el m.val[j]!).trans (congrArg₂ (· + ·) (if_neg hΔ).symm (Finset.sum_congr rfl fun k _ => ?_))
  have := ha.2 k.rev
  rw [Function.comp, Fin.rev_rev, Fin.val_rev, show 8 - (k.val + 1) = 8 - 1 - k by omega] at this
  rw [← this, ← hq.2 (.inl k)]; rfl

/-! ## The prover -/
@[step] theorem degree_prove_spec (h : Array U8 32#usize) (r) (w) (l : Slice U128) (y z : Array U128 12#usize) {t x} {u v : (PP s).S.Tags}
    (hr : Evals r t) (hw : WitIs w x) (hx : ∀ k, u.1 (.inl k) = algebraMap F2 _ (x k)) (hy : ∀ m, el y.val[mno (PP s) (.inl m)]! = u.2 m)
    (hv : TagsIs s l.val z v) (c) (h0 : ∀ k, (PP s).R.high t () c k u.1 = 0) :
    Polynomial.prove h r w l y z ⦃ q => let A := Rel.coeffA ((PP s).R.batch t () c (chi H (bits 256 h))) u v
      Els q.coefficients.val ((fun k : Fin 8 => A (k + 1)) ∘ Fin.rev) ∧ el q.constant = A 0 ⦄ := by
  unfold Polynomial.prove Polynomial.prove_loop0
  have l1 := hv.1.1
  have := usize_big
  have := DEGREE_val
  set φ := (PP s).R.batch t () c (chi H (bits 256 h))
  step as ⟨n, hn⟩
  refine spec_bind (chi_spec h n hn) fun ws hws => ?_
  step as ⟨o, o1, o2⟩
  refine spec_bind (index_loop _ (fun k (a : Array U128 9#usize) => ∀ j < 9, el a.val[j]! = ∑ i ∈ Finset.range k,
    φ (u.1 + (Gf.ofWord (i + 1) : Gf 128) • v.1) * el LAGRANGE_BASIS.val[i]!.val[j]!) (fun a => ∀ j : Fin 9, el a.val[j.val]! =
      along φ u.1 v.1 (j + 1)) _ _ _ (by simp) (fun j l => by interval_cases j <;> exact o2) ?_ ?_) fun a ha => ?_
  · intro i it it' a hi e old
    simp only [Polynomial.prove_loop0.body, Polynomial.prove_loop0_loop0, e, bind_tc_ok, LEN_eq]
    refine spec_bind (push_loop _ (fun j g => el g = wire ((u.1 + (Gf.ofWord (i + 1) : Gf 128) • v.1) ∘ .inl) j) _ _
      (by simp; omega) ?_ ?_) ?_
    · intro j it it' p hj e hp
      simp only [Polynomial.prove_loop0_loop0.body, e, bind_tc_ok]
      have : j.val < 840 := by simpa using hj
      step*
      refine ⟨g4, _, ?_, rfl, point1_post⟩
      obtain ⟨k, hk⟩ : ∃ k : Wit, k.num = j.val := by
        by_cases c : j.val < 128
        exacts [⟨.inl ⟨_, c⟩, rfl⟩, ⟨.inr ⟨j.val - 128, by omega⟩, by simp only [AsconVrf.Wit.num]; omega⟩]
      rw [g4_post, g3_post, g_post, g1_post, g2_post, ← getElem!_pos, ← hk, hv.1.2, AsconVrf.wire_num, mul_comm]
      rw [← hk, AsconVrf.wire_num] at b_post
      simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, ← b_post]
      cases b <;> simp
    · intro it it' x e
      simp [Polynomial.prove_loop0_loop0.body, e]
    rintro p ⟨q, q1, q2, q3⟩
    refine spec_bind (hr _ _ _ _ hws (point_of q1 q2 q3)) fun g hg => ?_
    refine spec_bind (add_row a i g (by omega)) fun a' ha' => (spec_ok _).2 ⟨_, rfl, fun j l => ?_⟩
    rw [ha' j l, old j l, Finset.sum_range_succ, hg]; rfl
  · intro it it' a e old
    simp only [Polynomial.prove_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨a, rfl, fun j => ?_⟩
    rw [old j j.2, this]
    exact interpolate (lineDeg_sum (fun k => (AsconVrf.constraints _ _).2.1.high t () c k) _) _ _
      (Finset.sum_eq_zero fun k _ => by rw [h0, mul_zero]) j
  step as ⟨k, hk⟩
  refine spec_bind (add_masks a y z k hk) fun b hb => ?_
  have key : ∀ j : Fin 9, el b.val[j.val]! = Rel.coeffA φ u v (8 - j) := fun j => by
    rw [hb j j.2, ha, coeffA_eq φ u v (fun j => el y.val[j]!) (fun j => el z.val[j]!) (fun m => (hy (.inl m)).symm)
      fun m => (hv.2 (.inl m)).symm]
  step*
  have l2 : s1.val.length = 8 := by scalar_tac
  have e : (to_slice_mut_back s2).val = s1.val := by rw [to_slice_mut_back_post, s2_post]; simp [Array.from_slice, l2]
  refine ⟨⟨e ▸ l2, fun i => ?_⟩, ?_⟩
  · rw [e, s1_post, get_slice _ _ _ _ (by scalar_tac), Nat.zero_add, to_slice_val]
    refine (key i.castSucc).trans (congrArg _ ?_)
    simp only [Fin.val_castSucc, Fin.val_rev]; omega
  · rw [g2_post, VrfRefine.AsconVrf.Fn.bang, i3_post, this]; exact key 8
end VrfRefine.AsconVrf
