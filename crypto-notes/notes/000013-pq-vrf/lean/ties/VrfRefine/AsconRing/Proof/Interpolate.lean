import VrfRefine.AsconRing.Proof.Circuit
/-! # The constraints along the prover's lines -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open Polynomial

/-- The element numbered j. -/
def node (j : ℕ) : Gf 128 := .ofWord j
theorem el_cast (i : Usize) : el (UScalar.cast .U128 i) = node i.val := by
  have := usize_small
  rw [el_eq, node]; congr 1; scalar_tac
theorem node_inj : Set.InjOn node (range 10 : Finset ℕ) := fun a ha b hb h => by
  have := congrArg Gf.word h
  simp only [coe_range, Set.mem_Iio] at ha hb
  rwa [node, node, Gf.word_ofWord_of_lt (by omega), Gf.word_ofWord_of_lt (by omega)] at this
/-- a holds the first ten coefficients of p. -/
def Coeffs (a : Array U128 10#usize) (p : (Gf 128)[X]) : Prop := ∀ k < 10, el a.val[k]! = p.coeff k
theorem ten : params.DEGREE + 1#usize = ok 10#usize := add_ok _ (by simp)

theorem times_linear_run {a p} (h : Coeffs a p) (x) : voleith.times_linear a x ⦃ r => Coeffs r (p * (X + C (el x))) ⦄ := by
  simp only [voleith.times_linear, voleith.times_linear_loop, ten, bind_tc_ok]
  step as ⟨g, hg⟩
  step as ⟨g1, hg1⟩
  step as ⟨b, hb⟩
  refine spec_mono (fill_loop _ (fun k v => el v = (p * (X + C (el x))).coeff k) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' w h1 hi e _ _
    simp only [voleith.times_linear_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨v, hv⟩
    refine ⟨z, ?_, by rw [hv]⟩
    rw [hz, hy, hc, hd, get_bang, get_bang, h _ hi, h _ (by scalar_tac), mul_add, coeff_add, coeff_mul_C,
      show i.val = j.val + 1 by scalar_tac, coeff_mul_X]
  · intro it it' x e
    simp [voleith.times_linear_loop.body, e]
  · intro r hr k hk
    rcases k with _ | k
    · rw [hr.2 0 (.inl (by decide)), hb, Array.set_val_eq, set_bang (by simp), if_pos (by rfl), hg1, hg, get_bang]
      simp [← h 0 hk]
    · exact hr.1 _ (by simp) hk
theorem lagrange_run (i : Usize) : voleith.lagrange i ⦃ a d =>
    Coeffs a (∏ j ∈ (range 10).erase i.val, (X + C (node j))) ∧ el d = ∏ j ∈ (range 10).erase i.val, (node i.val + node j) ⦄ := by
  simp only [voleith.lagrange, voleith.lagrange_loop, ten, bind_tc_ok]
  step as ⟨b, hb⟩
  refine index_loop _ (fun k q => Coeffs q.1 (∏ j ∈ (range k).erase i.val, (X + C (node j))) ∧
    el q.2 = ∏ j ∈ (range k).erase i.val, (node i.val + node j)) _ _ _ _ (by simp) ⟨fun k hk => ?_, by simp⟩ ?_ ?_
  · rw [hb, Array.set_val_eq, set_bang (by simp), repeat_bang _ _ (by exact hk)]
    rcases k with _ | k <;> simp [coeff_one]
  · rintro j it it' ⟨a, d⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [voleith.lagrange_loop.body, e, bind_tc_ok, lift]
    show spec (if _ then _ else _) _
    split
    · have c : j.val ≠ i.val := by scalar_tac
      step with times_linear_run h1 as ⟨a', ha⟩
      step as ⟨g, hg⟩
      step as ⟨d', hd⟩
      refine ⟨_, rfl, ?_, ?_⟩ <;> rw [range_add_one, erase_insert_of_ne c, prod_insert (by simp), mul_comm]
      · rw [← el_cast j]; exact ha
      · rw [hd, hg, el_cast, el_cast, h2]
    · have c : j.val = i.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [c] at h1 h2
      rw [range_add_one, c, erase_insert_eq_erase]
      exact ⟨h1, h2⟩
  · rintro it it' ⟨a, d⟩ e h
    simp only [voleith.lagrange_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem add_scaled {a b p q} (ha : Coeffs a p) (hb : Coeffs b q) (s) :
    voleith.interpolate_loop0_loop0 ⟨0#usize, 10#usize⟩ a b s ⦃ r => Coeffs r (p + C (el s) * q) ⦄ := by
  unfold voleith.interpolate_loop0_loop0
  refine spec_mono (fill_loop _ (fun k v => el v = (p + C (el s) * q).coeff k) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' w _ hi e _ h
    simp only [voleith.interpolate_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨g, back, hg, hback⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨z, ?_, by rw [hback]⟩
    rw [hz, hy, hg, hc, get_bang, get_bang, h _ (.inr le_rfl), ha _ hi, hb _ hi, coeff_add, coeff_C_mul]
  · intro it it' x e
    simp [voleith.interpolate_loop0_loop0.body, e]
  · exact fun r h k hk => h.1 k (Nat.zero_le _) hk
theorem interpolate_run (v : Array U128 10#usize) (h0 : el v.val[0]! = 0) :
    voleith.interpolate v ⦃ r => Coeffs r (Lagrange.interpolate (range 10) node fun i => el v.val[i]!) ⦄ := by
  simp only [voleith.interpolate, voleith.interpolate_loop0, ten, bind_tc_ok]
  refine index_loop _ (fun k a => Coeffs a (∑ i ∈ range k, C (el v.val[i]!) * Lagrange.basis (range 10) node i))
    _ _ _ _ (by simp) (fun k hk => ?_) ?_ ?_
  · rw [repeat_bang _ _ (by exact hk), show (1#usize).val = 1 from rfl, sum_range_one, h0]; simp
  · intro i it it' a hi e h
    simp only [voleith.interpolate_loop0.body, e, ten, bind_tc_ok]
    step with lagrange_run as ⟨n, d, hn, hd⟩
    step as ⟨g, hg⟩
    step as ⟨d', hd'⟩
    step as ⟨s, hs⟩
    step with add_scaled h hn as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ]
    convert hr using 2
    rw [hs, hg, get_bang, hd', hd, C_mul, mul_assoc, ← prod_inv_distrib, map_prod, ← prod_mul_distrib]
    simp only [Lagrange.basis, Lagrange.basisDivisor, CharTwo.sub_eq_add]
  · intro it it' a e h
    simp only [voleith.interpolate_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem point_run (s t : Slice U128) (hs : s.val.length = 1207) (ht : t.val.length = 1207) (p : alloc.vec.Vec U128)
    (hp : p.val.length = 1195) (i : Usize) : voleith.evaluate_along_loop0_loop0 ⟨0#usize, 1195#usize⟩ s t p i ⦃ q =>
      q.val.length = 1195 ∧ ∀ n < 1195, el q.val[n]! = el s.val[n]! + node i.val * el t.val[n]! ⦄ := by
  unfold voleith.evaluate_along_loop0_loop0
  refine index_loop _ (fun k (q : alloc.vec.Vec U128) => q.val.length = 1195 ∧
    ∀ n < k, el q.val[n]! = el s.val[n]! + node i.val * el t.val[n]!) _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro j it it' q hj e ⟨h1, h2⟩
    simp only [voleith.evaluate_along_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun n hn => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, set_bang (by scalar_tac)]
    split
    · subst n; rw [hd, hc, ha, hb, get_bang, get_bang, el_cast]
    · exact h2 n (by omega)
  · intro it it' q e h
    simp only [voleith.evaluate_along_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem evaluate_along_run {c φ} (hc : Evals c φ) (s t : Slice U128) (hs : s.val.length = 1207) (ht : t.val.length = 1207) :
    voleith.evaluate_along c s t ⦃ v => el v.val[0]! = 0 ∧ ∀ i, 0 < i → i < 10 →
      el v.val[i]! = φ ((fun w => el s.val[wire w]!) + node i • fun w => el t.val[wire w]!) ⦄ := by
  simp only [voleith.evaluate_along, voleith.evaluate_along_loop0, ten, WITNESS_BITS_eq, bind_tc_ok]
  refine spec_bind (filled_spec _ _ _ _ rfl) fun p hp => ?_
  refine index_loop _ (fun k q => 0 < k ∧ q.2.val.length = 1195 ∧ el q.1.val[0]! = 0 ∧ ∀ i, 0 < i → i < k →
      el q.1.val[i]! = φ ((fun w => el s.val[wire w]!) + node i • fun w => el t.val[wire w]!)) _ _ _ _ (by simp)
    ⟨by decide, by rw [hp, List.length_replicate]; rfl, by rw [repeat_bang _ _ (by decide), el_ZERO], fun i _ h => by scalar_tac⟩ ?_ ?_
  · rintro i it it' ⟨v, p⟩ hi e ⟨h0, h1, h2, h3⟩
    simp only [voleith.evaluate_along_loop0.body, e, WITNESS_BITS_eq, bind_tc_ok]
    step with point_run s t hs ht p h1 as ⟨q, hq, hq'⟩
    refine spec_bind (hc _ (by rw [deref_val, hq])) fun g hg => ?_
    step as ⟨a, ha⟩
    refine ⟨_, rfl, by omega, hq, ?_, fun n hn hn' => ?_⟩ <;> rw [ha, Array.set_val_eq, set_bang (by scalar_tac)]
    · rw [if_neg (by omega)]; exact h2
    · split
      · subst n; rw [hg]; exact congrArg φ (funext fun w => by rw [deref_val]; exact hq' _ (wire_lt w))
      · exact h3 n hn (by omega)
  · rintro it it' ⟨v, p⟩ e ⟨-, -, h⟩
    simp only [voleith.evaluate_along_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem along_eq {K ι : Type} [Field K] [Fintype K] {φ : (ι → K) → K} {w v} {p : K[X]} (h : p.degree < Fintype.card K)
    (e : ∀ t, φ (w + t • v) = p.eval t) (k) : along φ w v k = p.coeff k := by
  rw [along, ← Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) h fun x _ => (e x).symm]

theorem along_spec {c φ} (hc : Evals c φ) (hφ : LineDeg 9 φ) (s t : Slice U128) (hs : s.val.length = 1207) (ht : t.val.length = 1207)
    (h0 : φ (fun w => el s.val[wire w]!) = 0) :
    (do let v ← voleith.evaluate_along c s t; voleith.interpolate v) ⦃ r => ∀ k ≤ 9,
      el r.val[k]! = along φ (fun w => el s.val[wire w]!) (fun w => el t.val[wire w]!) k ⦄ := by
  step with evaluate_along_run hc s t hs ht as ⟨v, hv, hv'⟩
  refine spec_mono (interpolate_run v hv) fun r hr k hk => ?_
  obtain ⟨p, hp, e⟩ := hφ (fun w => el s.val[wire w]!) fun w => el t.val[wire w]!
  have deg : ∀ n : ℕ, 9 < n → p.degree < n := fun n hn => degree_le_natDegree.trans_lt (by exact_mod_cast hp.trans_lt hn)
  rw [hr k (by omega), along_eq (deg _ (by rw [Gf.card]; norm_num)) e,
    ← Lagrange.eq_interpolate_of_eval_eq (f := p) _ node_inj (deg _ (by simp))]
  intro i hi
  rw [← e]
  rcases i with _ | i
  · rw [hv, show node 0 = 0 from Gf.ofWord_word 0, zero_smul, add_zero, h0]
  · exact (hv' _ i.succ_pos (mem_range.1 hi)).symm
end VrfRefine.AsconRing
