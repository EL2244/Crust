import VrfRefine.LatticeVrf.Proof.Ct
import VrfRefine.LatticeVrf.Proof.U256
import VrfRefine.LatticeVrf.Proof.SampleBase
/-! # The draw of fixed weight -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
variable [X : Ext] {g : Oracle} (V : Views X g)
theorem weight_step {f s} {v : alloc.vec.Vec Poly} {wl : I64} {i : Usize} {r w : ℕ} {it it'} (en : nextOf it = ok (some i, it'))
    (hr : i.val + r + 1 = 768) (h : V.At s f (24 * i.val)) (lv : v.val.length = 3) (hw : wl.val = w) (hw' : w ≤ 512) :
    sample.fixed_weight_loop.body 3#usize it s v wl ⦃ y => ∃ s' v' wl', ∃ (x : ℤ) (w' : ℕ), y = .cont (it', s', v', wl') ∧
      V.At s' f (24 * (i.val + 1)) ∧ v'.val.length = 3 ∧ wl'.val = w' ∧ w' ≤ w ∧
      fixedWeight f (r + 1) w (24 * i.val) = x :: fixedWeight f r w' (24 * (i.val + 1)) ∧ ∀ j, co v'.val j = if j = i.val then x else co v.val j ⦄ := by
  unfold sample.fixed_weight_loop.body
  simp only [ring.DEGREE, hash.Stream.fill, sample.PLACE_BYTES, en, bind_tc_ok]
  step as ⟨x, back, _, hx, hback⟩
  have hx : x.val.length = 24 := hx
  step with V.fill s f _ x h (by omega) as ⟨s', y, hs', hy⟩
  rw [hx] at hs' hy
  step as ⟨u, hu⟩
  rw [front_read (by scalar_tac) hy (hback y)] at hu
  have lt : num u < 256 ^ 24 := by rw [hu, ← read_word]; simpa using le_lt (read f (24 * i.val) 24)
  rw [fixedWeight, ← hu]
  generalize hU : num u = U at *
  step as ⟨i1, h1⟩
  have h1 : i1.val = U % 2 := by simpa [hU] using h1
  step with UScalar.hcast_inBounds_spec as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨sign, hsign⟩
  have hsign : sign.val = (-1) ^ U := by
    rcases Nat.even_or_odd (U) with c | c
    · rw [c.neg_one_pow]; have := Nat.even_iff.1 c; omega
    · rw [c.neg_one_pow]; have := Nat.odd_iff.1 c; omega
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with UScalar.cast_inBounds_spec as ⟨pl, hpl⟩
  step as ⟨u1, hu1⟩
  step as ⟨u2, hu2⟩
  step as ⟨u3, hu3⟩
  step as ⟨i6, h6⟩
  have b1 : U / 2 * (r + 1) < 2 ^ 191 * 768 := by
    have : U / 2 < 2 ^ 191 := by omega
    nlinarith
  have h6 : i6.val = U / 2 * (r + 1) / 2 ^ 191 := by
    rw [h6, hu3, hu1, hu2, hU, show pl.val = r + 1 by scalar_tac]
    rw [pow_one, Nat.mod_eq_of_lt (b1.trans (by norm_num)), Nat.mod_eq_of_lt ((Nat.div_lt_of_lt_mul b1).trans (by norm_num))]
  have : i6.val < 768 := h6 ▸ Nat.div_lt_of_lt_mul b1
  clear b1 hu hU lt hu1 hu2 hu3
  generalize U / 2 * (r + 1) / 2 ^ 191 = Q at *
  step with UScalar.hcast_inBounds_spec as ⟨place, hplace⟩
  step as ⟨i7, h7⟩
  step as ⟨c, hc⟩
  have hc : Is c (Q < w) := hc.congr (by omega)
  step with select_spec c _ _ hc as ⟨i8, h8⟩
  have h8 : i8.val = if Q < w then 1 else 0 := by rw [h8]; split_ifs <;> rfl
  have : 0 ≤ i8.val ∧ i8.val ≤ 1 := by split_ifs at h8 <;> omega
  step as ⟨wl', hwl⟩
  step with select_spec c _ _ hc as ⟨i9, h9⟩
  have h9 : i9.val = if Q < w then (-1) ^ U else 0 := by rw [h9, ← hsign]; split_ifs <;> rfl
  step as ⟨k, hk⟩
  step as ⟨a, back', ha, hback'⟩
  step as ⟨j, hj⟩
  have : -1 ≤ i9.val ∧ i9.val ≤ 1 := by rcases neg_one_pow_eq_or ℤ U with e | e <;> split_ifs at h9 <;> omega
  step with IScalar.cast_inBounds_spec as ⟨i12, h12⟩
  step as ⟨a', ha'⟩
  refine ⟨_, _, _, i9.val, wl'.val.toNat, rfl, hs', by simpa [hback'] using lv, ?_, ?_, ?_, fun m => ?_⟩
  · split_ifs at h8 <;> omega
  · split_ifs at h8 <;> omega
  · rw [h9, mul_add_one 24]
    split_ifs at h8 ⊢
    · rw [show wl'.val.toNat = w - 1 by omega]
    · rw [show wl'.val.toNat = w by omega]
  · simp only [hback', ha', ha, alloc.vec.Vec.set_val_eq, ← getElem!_pos]
    rw [co_set _ i.val (by omega) k j hk hj, h12]
theorem weight_loop {f s} {v : alloc.vec.Vec Poly} {wl : I64} {n : Usize} {N w₀ : ℕ} (hn : n.val = N) (hN : N = 768) (h : V.At s f 0)
    (lv : v.val.length = 3) (hw : wl.val = w₀) (hw' : w₀ ≤ 512) :
    sample.fixed_weight_loop ⟨0#usize, n⟩ s 3#usize v wl ⦃ v s' =>
      V.At s' f (24 * N) ∧ v.val.length = 3 ∧ ∀ k < N, co v.val k = (fixedWeight f N w₀ 0).getD k 0 ⦄ := by
  unfold sample.fixed_weight_loop
  refine index_loop _ (fun i (x : hash.Stream × alloc.vec.Vec Poly × I64) => V.At x.1 f (24 * i) ∧ x.2.1.val.length = 3 ∧
    ∃ (w : ℕ) (l : List ℤ), x.2.2.val = w ∧ w ≤ 512 ∧ l.length = i ∧ fixedWeight f N w₀ 0 = l ++ fixedWeight f (N - i) w (24 * i) ∧
      ∀ k < i, co x.2.1.val k = l.getD k 0) _ _ _ _ (Nat.zero_le _) ⟨h, lv, w₀, [], hw, hw', rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, v, wl⟩ hi en ⟨h, lv, w, l, hw, hw', ll, el, hl⟩
    refine WP.spec_mono (weight_step V (r := N - (i.val + 1)) en (by omega) h lv hw hw') ?_
    rintro _ ⟨s', v', wl', x, w', rfl, h1, h2, h3, h4, h5, h6⟩
    refine ⟨_, rfl, h1, h2, w', l ++ [x], h3, by omega, by simp [ll], ?_, fun m hm => ?_⟩
    · rw [el, show N - i.val = N - (i.val + 1) + 1 by omega, h5, List.append_assoc]; rfl
    · rw [h6]
      split_ifs with c
      · rw [c, ← ll, List.getD_append_right _ _ _ _ le_rfl]; simp
      · rw [hl m (by omega), List.getD_append _ _ _ _ (by omega)]
  · rintro it it' ⟨s, v, wl⟩ en ⟨h, lv, w, l, -, -, ll, el, hl⟩
    unfold sample.fixed_weight_loop.body
    rw [hn] at h el hl
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h, lv, fun k hk => by rw [el, hl k hk, Nat.sub_self, fixedWeight, List.append_nil]⟩
theorem fixed_weight_spec (s f) (h : V.At s f 0) : sample.fixed_weight s 3#usize 512#usize ⦃ v s' =>
    V.At s' f 18432 ∧ Tern 3 v.val ∧ ∀ k < 768, co v.val k = (fixedWeight f 768 512 0).getD k 0 ⦄ := by
  unfold sample.fixed_weight
  simp only [ring.DEGREE]
  step with fresh_spec (inst := core.clone.CloneI32) (fun _ => rfl) as ⟨e, he, _⟩
  step with UScalar.hcast_inBounds_spec as ⟨w, hw⟩
  step as ⟨n, hn⟩
  refine WP.spec_mono (weight_loop V (N := 768) (w₀ := 512) hn rfl h he hw le_rfl) fun ⟨v, s⟩ ⟨h, lv, hl⟩ => ?_
  exact ⟨h, ⟨lv, within_iff.2 fun k hk => by rw [hl k (by omega)]; exact abs_le.1 (abs_getD_fixedWeight ..)⟩, hl⟩
end VrfRefine.LatticeVrf
