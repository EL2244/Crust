import VrfRefine.AsconRing.Proof.Combine
/-! # The masks of both sides -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.vole voleith.masks voleith.gadget voleith.gadget.tables
variable [X : Ext] {u : params.Suite} {T : Tables}

/-- The hashes of labels. -/
noncomputable abbrev hashes (T : Tables) (σ : BitVec 256) (l : G.E → Vrf.Vole.Bits (Wire c10)) (e : G.E) : Vrf.Vole.Bits W.S.Mask :=
  T.g (.label σ none e (l e))
omit X in
theorem form_eq (e : G.E) (c : ℕ) :
    Gadget.form e (chal c 0) = ∑ j ∈ range 128, bit CHALLENGE_FORMS.val[Crt.index e]!.val j * bit c j := by
  rw [show 128 = 121 + 7 from rfl, sum_range_add, sum_eq_zero (s := range 7) fun j _ => by rw [bit_of_lt (g_lt _) (by omega), zero_mul],
    add_zero]
  exact (sum_congr rfl fun p _ => by rw [g_eq, chal, zero_add]; rfl).trans
    (sum_lead fun j => bit CHALLENGE_FORMS.val[Crt.index e]!.val j * bit c j)
theorem hash_labels (hX : Computes X u T) (h) (l : alloc.vec.Vec (Array U64 19#usize)) (l1 : l.val.length = 312)
    (l2 : ∀ a ∈ l.val, words a.val < 2 ^ 1195) {L} (l3 : ∀ e, label l.val[Crt.index e]! = L e) : oracle.labels h l.deref ⦃ z =>
      (∀ a ∈ z.val, a.val < 2 ^ 12) ∧ ∀ e m, bit z.val[Crt.index e]!.val (mask m) = hashes T (digest h) L e m ⦄ :=
  spec_mono (hX.labels h l.deref (by rwa [deref_val]) (by rwa [deref_val])) fun _ hz =>
    ⟨hz.1, fun e m => by rw [hz.2, deref_val, l3]⟩
theorem tags_spec (hX : Computes X u T) {s r} (hr : Rowed s r) (h) (γ : Array U64 312#usize) (c : U128) {Γ : G.E → Vrf.Vole.Bits W.S.Mask}
    (hγ : ∀ e m, Γ e m = bit γ.val[Crt.index e]!.val (mask m)) : voleith.masks.tags h s γ c ⦃ x => ∀ m, el x.val[mask (.inl m)]! =
      (Shape.tags (S := W.S) r fun e => hashes T (digest h) (Shape.label (S := W.S) r) e + Gadget.form e (chal c.val 0) • Γ e).2 m ⦄ := by
  unfold voleith.masks.tags
  step with labels_spec hr as ⟨l, l1, l2, l3⟩
  step with hash_labels hX h l l1 l2 l3 as ⟨z, _, hz⟩
  have : tags_loop ⟨0#usize, params.PRODUCTS⟩ γ c z ⦃ y => ∀ n < 312, ∀ m, bit y.val[n]!.val m = bit z.val[n]!.val m +
      (∑ j ∈ range 128, bit CHALLENGE_FORMS.val[n]!.val j * bit c.val j) * bit γ.val[n]!.val m ⦄ := by
    unfold tags_loop
    refine index_loop _ (fun k y => ∀ n < 312, ∀ m, bit y.val[n]!.val m = bit z.val[n]!.val m +
      if n < k then (∑ j ∈ range 128, bit CHALLENGE_FORMS.val[n]!.val j * bit c.val j) * bit γ.val[n]!.val m else 0) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' y hi e I
      have hi : i.val < 312 := by simpa using hi
      simp only [tags_loop.body, e, bind_tc_ok, lift, voleith.challenge.Challenge.bits]
      step as ⟨f, hf⟩
      step as ⟨b, b1, b2⟩
      rw [bang hf] at b2
      split
      · step as ⟨g, hg⟩
        step as ⟨a, ha⟩
        step as ⟨y', hy⟩
        refine ⟨_, rfl, fun n hn m => ?_⟩
        rw [hy, Array.set_val_eq]
        by_cases d : n = i.val
        · have := I n hn m
          rw [if_neg (by omega), add_zero] at this
          rw [set_self (by simpa) d, UScalar.val_xor, bit_xor, bang ha, bang hg, if_pos (by omega), ← this, d, ← b2, ‹b = 1#u64›]
          exact congrArg _ (one_mul _).symm
        · rw [set_ne (Ne.symm d), I n hn m]; exact congrArg _ (if_congr (by omega) rfl rfl)
      · refine (spec_ok _).2 ⟨_, rfl, fun n hn m => (I n hn m).trans (congrArg _ ?_)⟩
        by_cases d : n = i.val
        · rw [if_neg (by omega), if_pos (by omega), d, ← b2, show b.val = 0 by scalar_tac]; exact (zero_mul _).symm
        · exact if_congr (by omega) rfl rfl
    · rintro it it' y e I
      simp only [tags_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun n hn m => (I n hn m).trans (by rw [if_pos (hn.trans_eq (by simp))])⟩
  step with this as ⟨y, hy⟩
  exact combine_spec hr y fun e m => by rw [hy _ (index_lt e), hz, ← form_eq, ← hγ]; rfl

omit X in
theorem slope_spec {s τ} (h : Totalled s τ) (m : Usize) (hm : m.val < 12) (c : U8) : voleith.masks.slope s m c ⦃ x => ∀ k, mask k = m.val →
    el x = Gadget.mask (S := G) (fun p => (∑ j, strAt τ p.1.1 j).2 k p.1.2) fun b => bit c.val b ⦄ := by
  unfold voleith.masks.slope
  have hl := h.1
  have : slope_loop ⟨0#usize, params.GROUPS⟩ s m 0#u128 ⦃ x => ∀ g < 11, ∀ b < 11,
      bit x.val (11 * g + b) = bit (res (words s.totals.val[g]!.val) m.val) b ⦄ := by
    unfold slope_loop
    refine index_loop _ (fun k x => x.val < 2 ^ (11 * k) ∧ ∀ g < k, ∀ b < 11,
      bit x.val (11 * g + b) = bit (res (words s.totals.val[g]!.val) m.val) b) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro g it it' x hg e I
      have hg : g.val < 11 := by simpa using hg
      simp only [slope_loop.body, e, bind_tc_ok, lift, params.INDEX_BITS]
      step as ⟨a, ha⟩
      step as ⟨y, hy⟩
      step as ⟨i, hi⟩
      step as ⟨z, hz, _⟩
      exact ⟨_, rfl, pack_step (σ := fun g b => bit (res (words s.totals.val[g]!.val) m.val) b) hg (hy ▸ res_lt ..) (by rw [hz, hi])
        (fun b => by rw [hy, bang ha]) I⟩
    · rintro it it' x e I
      simp only [slope_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using I.2⟩
  step with this as ⟨x, hx⟩
  simp only [lift, bind_tc_ok, CHALLENGE_BITS_eq]
  step as ⟨i, hi⟩
  step as ⟨j, hj, _⟩
  have hj : j.val = 2 ^ 7 := by rw [hj, hi]; simp [U128.size, U128.numBits]
  step as ⟨q, hq⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_mono (add_spec _ _) fun y hy k hk => ?_
  rw [hy, ha, hb, Gadget.mask, lift_eq, free_eq, to_slice_val, show LIFT.val.length = 121 from LIFT.property, ← sum_row']
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
  · refine sum_congr rfl fun p _ => ?_
    rw [row, hx _ p.1.1.2 _ p.1.2.2, ← h.2, ← idx_res, hk]; rfl
  · have : ∀ c < 256, Gf.ofWord (n := 128) (c % 2 ^ 7) = ∑ s : Fin 7, bit c s • Gf.ofWord (2 ^ s.val) := fun c _ => by
      rw [← Gf.ev_poly]; simp only [← Gf.ev_poly, ← map_smul, ← map_sum, poly_two_pow]
      congr 1; ext i
      simp only [coeff_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases d : i < 7
      · rw [bit_mod d, sum_eq_single ⟨i, d⟩ (fun s _ hs => if_neg fun e => hs (Fin.ext e.symm)) (by simp), if_pos rfl]
      · rw [bit_of_lt (Nat.mod_lt _ (by norm_num)) (by omega), sum_eq_zero fun s _ => if_neg (by omega)]
    rw [el_eq q, hq, hj, show (UScalar.cast .U128 c).val = c.val by simp, this _ (by scalar_tac)]
omit X in
theorem factors_spec (e : Usize) (he : e.val < 312) (y : Array U128 12#usize) : factors e y ⦃ x => x.val < 2 ^ 12 ∧
    ∀ m < 12, bit x.val m = ∑ j ∈ range 128, bit MASK_FORMS.val[e.val]!.val j * bit y.val[m]!.val j ⦄ := by
  unfold factors
  simp only [MASKS_eq, bind_tc_ok]
  unfold factors_loop
  refine index_loop _ (fun k x => x.val < 2 ^ k ∧ ∀ m < k, bit x.val m = ∑ j ∈ range 128, bit MASK_FORMS.val[e.val]!.val j * bit y.val[m]!.val j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e' ⟨I1, I2⟩
    have hi : i.val < 12 := by simpa using hi
    simp only [factors_loop.body, e', bind_tc_ok, lift]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨b, b1, b2⟩
    step as ⟨z, hz, _⟩
    have lt : b.val <<< i.val < 2 ^ (i.val + 1) := by
      rw [Nat.shiftLeft_eq, pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    rw [Nat.mod_eq_of_lt (lt.trans_le ((Nat.pow_le_pow_right two_pos (show _ ≤ 64 by omega)).trans_eq (by simp [U64.size, U64.numBits])))] at hz
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, hz]
    refine ⟨Nat.or_lt_two_pow (I1.trans_le (Nat.pow_le_pow_right two_pos (by omega))) lt, fun m hm => ?_⟩
    by_cases c : m = i.val
    · rw [c, ← bang hf, ← bang hg, ← b2, bit, bit, Nat.testBit_or, Nat.testBit_lt_two_pow I1]; simp [Nat.testBit_shiftLeft]
    · rw [← I2 m (by omega), bit, bit, Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false (by omega)]; simp
  · rintro it it' x e I
    simp only [factors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
/-- The prover's masks, from its rows r, its slopes y and its string w. -/
structure Masked (T : Tables) (σ : BitVec 256) (r : W.S.Rows) (y : W.S.Mask → Gf 128) (w : Vrf.Vole.Bits (Wire c10)) (a : Masks) : Prop where
  slopes : ∀ m, el a.slopes.val[mask m]! = y m
  intercepts : ∀ m, el a.intercepts.val[mask (.inl m)]! = (Shape.tags (S := W.S) r (hashes T σ (Shape.label (S := W.S) r))).2 m
  narrow : ∀ x ∈ a.garbled.val, x.val < 2 ^ 12
  garbled : ∀ e m, bit a.garbled.val[Crt.index e]!.val (mask m) =
    hashes T σ (Shape.label (S := W.S) r) e m + hashes T σ (fun e => Shape.label (S := W.S) r e + w) e m + G.f e (y m)
theorem masks_spec (hX : Computes X u T) {s r τ} (hr : Rowed s r) (ht : Totalled s τ) (h) (w : Array U64 19#usize)
    (hw : words w.val < 2 ^ 1195) (c : Slice U8) (hc : c.val.length = 12) : Masks.new h s w c ⦃ Masked T (digest h) r
      (fun m => Gadget.mask (S := G) (fun p => (∑ j, strAt τ p.1.1 j).2 m p.1.2) fun b => bit c.val[mask m]!.val b) (label w) ⦄ := by
  unfold Masks.new
  simp only [MASKS_eq, bind_tc_ok]
  have : ∀ a, Masks.new_loop0 ⟨0#usize, 12#usize⟩ s c a ⦃ y => ∀ m, el y.val[mask m]! =
      Gadget.mask (S := G) (fun p => (∑ j, strAt τ p.1.1 j).2 m p.1.2) fun b => bit c.val[mask m]!.val b ⦄ := fun a => by
    unfold Masks.new_loop0
    refine spec_mono (fill_loop _ (fun i x => ∀ m, mask m = i → el x = Gadget.mask (S := G) (fun p => (∑ j, strAt τ p.1.1 j).2 m p.1.2)
      fun b => bit c.val[i]!.val b) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr m => hr.1 _ (by simp) (mask_lt _) m rfl
    · intro i it it' x _ hi e _ _
      have hi : i.val < 12 := by simpa using hi
      simp only [Masks.new_loop0.body, e, bind_tc_ok]
      step as ⟨b, hb⟩
      step with slope_spec ht i hi as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨y, by rwa [← bang hb], by rw [hz]⟩
    · intro it it' x e
      simp [Masks.new_loop0.body, e]
  step with this as ⟨y, hy⟩
  step with labels_spec hr as ⟨l, l1, l2, l3⟩
  step with hash_labels hX h l l1 l2 l3 as ⟨z, z1, z2⟩
  have : Masks.new_loop1 ⟨0#usize, params.PRODUCTS⟩ w l ⦃ v => v.val.length = 312 ∧
      ∀ n < 312, words v.val[n]!.val = words l.val[n]!.val ^^^ words w.val ⦄ := by
    unfold Masks.new_loop1
    refine index_loop _ (fun k v => v.val.length = 312 ∧ ∀ n < 312,
      words v.val[n]!.val = words l.val[n]!.val ^^^ if n < k then words w.val else 0) _ _ _ _ (by simp) (by simp [l1]) ?_ ?_
    · rintro i it it' v hi e ⟨I1, I2⟩
      have hi : i.val < 312 := by simpa using hi
      simp only [Masks.new_loop1.body, e, bind_tc_ok]
      step as ⟨a, back, ha, hb⟩
      subst hb
      step as ⟨b, hb⟩
      refine ⟨_, rfl, by simp [I1], fun n hn => ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      by_cases d : n = i.val
      · rw [set_self (by omega) d, hb, bang ha, ← d, I2 n hn, if_neg (by omega), if_pos (by omega), Nat.xor_zero]
      · rw [set_ne (Ne.symm d), I2 n hn]; exact congrArg _ (if_congr (by omega) rfl rfl)
    · rintro it it' v e ⟨I1, I2⟩
      simp only [Masks.new_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I1, fun n hn => (I2 n hn).trans (by rw [if_pos (hn.trans_eq (by simp))])⟩
  step with this as ⟨v, v1, v2⟩
  have v3 : ∀ a ∈ v.val, words a.val < 2 ^ 1195 := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [bang (l := v.val) rfl, v2 i (by omega)]
    exact Nat.xor_lt_two_pow (l2 _ (by rw [getElem!_pos l.val i (by omega)]; exact List.getElem_mem _)) hw
  have l4 : ∀ e : G.E, label v.val[Crt.index e]! = Shape.label (S := W.S) r e + label w := fun e => funext fun k => by
    rw [label, v2 _ (index_lt e), bit_xor, ← l3]; rfl
  step with hash_labels hX h v v1 v3 l4 as ⟨o, o1, o2⟩
  have mem : ∀ (a : Array U64 312#usize) n, n < 312 → a.val[n]! ∈ a.val := fun a n hn => by
    rw [getElem!_pos a.val n (by simpa)]; exact List.getElem_mem _
  have : ∀ a, Masks.new_loop2 ⟨0#usize, params.PRODUCTS⟩ y z o a ⦃ g => ∀ n < 312, g.val[n]!.val < 2 ^ 12 ∧ ∀ m < 12, bit g.val[n]!.val m =
      bit z.val[n]!.val m + bit o.val[n]!.val m + ∑ j ∈ range 128, bit MASK_FORMS.val[n]!.val j * bit y.val[m]!.val j ⦄ := fun a => by
    unfold Masks.new_loop2
    refine spec_mono (fill_loop _ (fun n x => x.val < 2 ^ 12 ∧ ∀ m < 12, bit x.val m =
      bit z.val[n]!.val m + bit o.val[n]!.val m + ∑ j ∈ range 128, bit MASK_FORMS.val[n]!.val j * bit y.val[m]!.val j) _ _ _
      (by simp) (by simp) ?_ ?_) fun r hr n hn => hr.1 _ (by simp) (hn.trans_eq (by simp))
    · intro i it it' x _ hi e _ _
      have hi : i.val < 312 := by simpa using hi
      simp only [Masks.new_loop2.body, e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with factors_spec i hi as ⟨f, f1, f2⟩
      step as ⟨t, ht⟩
      refine ⟨a ^^^ b ^^^ f, ?_, ?_, by rw [ht]⟩ <;> rw [UScalar.val_xor, UScalar.val_xor, bang ha, bang hb]
      exacts [Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (z1 _ (mem _ _ hi)) (o1 _ (mem _ _ hi))) f1, fun m hm => by rw [bit_xor, bit_xor, f2 m hm]]
    · intro it it' x e
      simp [Masks.new_loop2.body, e]
  step with this as ⟨g, hg⟩
  step with combine_spec hr z z2 as ⟨a, ha⟩
  refine ⟨hy, ha, fun x hx => ?_, fun e m => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [bang (l := g.val) rfl]; exact (hg i (by simpa using hi)).1
  · rw [(hg _ (index_lt e)).2 _ (mask_lt m), z2, o2, f_eq, ← hy, el_word]
end VrfRefine.AsconRing
