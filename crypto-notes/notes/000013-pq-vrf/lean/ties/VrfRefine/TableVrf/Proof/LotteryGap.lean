import VrfRefine.TableVrf.Proof.LotteryTerms
/-! # Gaps -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open terms fraction Rust.Scalar
variable {t : terms.Terms} {T : Lottery.Terms}
def IsGaps (G : gap.Gaps) (T : Lottery.Terms) : Prop :=
  T.bits ≤ 21 ∧ G.powers.val.length = T.bits ∧ ∀ k < T.bits, num G.powers.val[k]! = T.power k
theorem gaps_new (h : IsTerms t T) : gap.Gaps.new t ⦃ G => IsGaps G T ⦄ := by
  have hb : T.epoch.log2 ≤ 20 := Nat.lt_succ_iff.1 ((Nat.log2_lt T.epoch_pos.ne').2 (by have := h.epoch_le; omega))
  obtain ⟨c1, c2⟩ := h.2.2.2.2.2
  have := T.inside; have := @usize_big
  unfold gap.Gaps.new Terms.impl.cap Terms.impl.shape Rate.complement gap.Gaps.new_loop
  simp only [core.num.U32.ilog2, ← h.2.2.1, T.epoch_pos.ne', if_false, bind_tc_ok, bind_assoc]
  step as ⟨d, hd⟩
  step as ⟨p, hp⟩
  step as ⟨v, hv⟩
  have e : (⟨BitVec.ofNat 32 T.epoch.log2⟩ : U32).val = T.epoch.log2 := u32_mk_val _ (by omega)
  refine spec_bind (span_loop steps32 _ (fun k s => num s.1 = T.power k ∧ s.2.val.length = k + 1 ∧ ∀ j ≤ k, num s.2.val[j]! = T.power j)
    (fun r => IsGaps ⟨r⟩ T) _ _ _ ?_ ?_ ?_) (by simp)
  · have : num p = T.power 0 := by rw [hp, hd, ← c1, ← c2]; rfl
    simp [hv, this]
  · rintro i it it' ⟨q, w⟩ - hi e' ⟨h1, h2, h3⟩
    turn e' gap.Gaps.new_loop.body
    step as ⟨q', hq⟩
    step as ⟨w', hw⟩
    have : num q' = T.power (i.val + 1) := by rw [hq, h1, Terms.power, sq]
    refine .inl ⟨_, rfl, this, by simp [hw, h2], fun j hj => ?_⟩
    rw [hw]
    rcases hj.eq_or_lt with rfl | c
    · rw [← this, ← h2]; simp
    · rw [← h3 j (by omega)]; simp [List.getElem?_append_left (show j < w.val.length by omega)]
  · rintro it it' ⟨q, w⟩ e' ⟨h1, h2, h3⟩
    leave e' gap.Gaps.new_loop.body
    rw [e] at h2 h3
    exact ⟨by unfold Terms.bits; omega, by simpa [Terms.bits] using h2, fun k hk => h3 k (by unfold Terms.bits at hk; omega)⟩
theorem push_bit {g x y : U32} {i : ℕ} {c : Prop} [Decidable c] (hg : g.val < 2 ^ i) (hi : i < 21) (hx : x.val = g.val <<< 1 % U32.size)
    (hy : y.val = if c then 1 else 0) : (x ||| y).val = (if c then 2 * g.val + 1 else 2 * g.val) ∧ (x ||| y).val < 2 ^ (i + 1) := by
  have : 2 ^ i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) hi.le
  have : (x ||| y).val = y.val + g.val * 2 ^ 1 := by
    rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or]
    refine or_high (by rw [hy]; split_ifs <;> decide) ?_
    rw [hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
  rw [this, hy, pow_succ 2 i]; split_ifs <;> omega
theorem power_at {G : gap.Gaps} (h : IsGaps G T) (i : Usize) (hi : i.val < G.powers.val.length) {β : Type} {f : Fraction → Result β} {P : β → Prop}
    (k : ∀ p, num p = T.power (T.bits - (i.val + 1)) → f p ⦃ P ⦄) : (do
      let i2 ← G.powers.len - 1#usize
      let i3 ← i2 - i
      let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fraction) G.powers i3
      f p) ⦃ P ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨p, hp⟩
  refine k p ?_
  rw [← h3 _ (by omega), hp, getElem!_pos _ _ (by omega)]
  congr 2; scalar_tac
theorem gap_spec {G : gap.Gaps} (h : IsGaps G T) (u : Fraction) :
    G.gap u ⦃ n => n.val = T.search (num u) T.bits 0 0 ∧ n.val < 2 ^ 21 ⦄ := by
  unfold gap.Gaps.gap gap.Gaps.gap_loop
  have ⟨h1, h2, h3⟩ := h
  refine index_loop _ (fun k s => s.1.val < 2 ^ k ∧ T.search (num u) (T.bits - k) s.1.val (num s.2) = T.search (num u) T.bits 0 0)
    _ _ _ _ (by simp) ⟨by simp, by simp [num_zero]⟩ ?_ ?_
  · rintro i it it' ⟨g, b⟩ hi e ⟨a1, a2⟩
    turn e gap.Gaps.gap_loop.body
    have hi' : i.val < G.powers.val.length := by simpa using hi
    refine power_at h i hi' fun p hp => ?_
    step as ⟨m, hm⟩
    step as ⟨f, hf⟩
    step with select_spec _ _ _ hm as ⟨tr, htr⟩
    step as ⟨bl, hbl⟩
    step with select_spec _ _ _ hbl as ⟨b', hb⟩
    step as ⟨x, hx⟩
    step with bit_spec _ hbl as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    obtain ⟨p1, p2⟩ := push_bit a1 (by omega) hx hy
    refine (spec_ok _).2 ⟨_, rfl, p2, ?_⟩
    rw [← a2, show T.bits - i.val = T.bits - (i.val + 1) + 1 by omega, Terms.search, p1, hb]
    have : num tr = if g.val = 0 then T.power (T.bits - (i.val + 1)) else num b * T.power (T.bits - (i.val + 1)) / 2 ^ 256 := by
      rw [htr, hf, hp]; exact if_congr (by simp [UScalar.eq_equiv]) rfl rfl
    rw [← this]; split_ifs <;> rfl
  · rintro it it' ⟨g, b⟩ e ⟨a1, a2⟩
    leave e gap.Gaps.gap_loop.body
    simp only [vec_len_val, h2, Nat.sub_self] at a1 a2
    exact ⟨a2, a1.trans_le (Nat.pow_le_pow_right (by decide) h1)⟩
theorem gap_vartime_spec {G : gap.Gaps} (h : IsGaps G T) (u : Fraction) : G.gap_vartime u ⦃ n =>
    n.val = (T.quick (num u / 2 ^ 192) T.bits 0 (2 ^ 64 - 1)).getD (T.search (num u) T.bits 0 0) ∧ n.val < 2 ^ 21 ⦄ := by
  unfold gap.Gaps.gap_vartime gap.Gaps.gap_vartime_loop
  have ⟨h1, h2, h3⟩ := h
  refine span_loop stepsSize _ (fun k s => s.1.val < 2 ^ k ∧
    T.quick (num u / 2 ^ 192) (T.bits - k) s.1.val s.2.val = T.quick (num u / 2 ^ 192) T.bits 0 (2 ^ 64 - 1))
    _ _ _ _ ⟨by simp, by simp [U64.rMax]⟩ ?_ ?_
  · rintro i it it' ⟨g, b⟩ - hi e ⟨a1, a2⟩
    turn e gap.Gaps.gap_vartime_loop.body
    have hi' : i.val < G.powers.val.length := by simpa using hi
    refine power_at h i hi' fun p hp => ?_
    step as ⟨b', hb'⟩
    step as ⟨q, hq⟩
    step as ⟨q', hq'⟩
    have hm : b'.val * q'.val < 2 ^ 128 := by
      have := limb_lt b; have := limb_lt q
      have : b.val * q.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [hb', hq']; omega
    step as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    step as ⟨tr, htr⟩
    have et : tr.val = b.val * (T.power (T.bits - (i.val + 1)) / 2 ^ 192) / 2 ^ 64 := by
      rw [htr, low_64, hz', Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), hz, hb', hq', hq, hp]
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    have ed : d.val = (num u / 2 ^ 192 + 2 ^ 64 - tr.val) % 2 ^ 64 := by
      have := limb_lt tr
      rw [hd, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, size_eq, hx, Nat.add_sub_assoc this.le, show UScalarTy.U64.numBits = 64 from rfl]
    rw [show T.bits - i.val = T.bits - (i.val + 1) + 1 by omega, Terms.quick, ← et, ← ed] at a2
    have s : gap.SHORTFALL.val = 64 := by simp [gap.SHORTFALL]
    split
    · rw [if_pos (by scalar_tac)] at a2
      step with gap_spec h as ⟨n, hn, hn'⟩
      exact .inr ⟨_, rfl, by rw [← a2, hn, Option.getD_none], hn'⟩
    · rw [if_neg (by scalar_tac)] at a2
      step as ⟨x', hx'⟩
      step as ⟨c, hc⟩
      step as ⟨m, hm'⟩
      have M : Scalar.Mask m (num u / 2 ^ 192 < tr.val) := by
        refine Scalar.Mask.of_val ?_
        rw [hm', hc, ← hx']; split_ifs with c' <;> simp [c']
      simp only [lift, bind_tc_ok]
      step as ⟨y, hy⟩
      obtain ⟨p1, p2⟩ := push_bit (y := UScalar.cast_fromBool .U32 (x' < tr)) (c := num u / 2 ^ 192 < tr.val) a1 (by omega) hy
        (by rw [← hx']; split_ifs with c' <;> simp [c'])
      refine .inl ⟨_, rfl, p2, ?_⟩
      rw [← a2, p1, (choose M tr b).2]; split_ifs <;> rfl
  · rintro it it' ⟨g, b⟩ e ⟨a1, a2⟩
    leave e gap.Gaps.gap_vartime_loop.body
    have z : max (0#usize).val G.powers.len.val = T.bits := by simp [h2]
    rw [z] at a1 a2
    rw [Nat.sub_self] at a2
    exact ⟨by rw [← a2, Terms.quick, Option.getD_some], a1.trans_le (Nat.pow_le_pow_right (by decide) h1)⟩
theorem gaps : Gaps := fun t T h => spec_mono (gaps_new h) fun G hG y => spec_mono (from_node_spec y) fun u hu =>
  ⟨spec_mono (gap_spec hG u) fun _ k => by rw [k.1, hu]; rfl, spec_mono (gap_vartime_spec hG u) fun _ k => by rw [k.1, hu]; rfl⟩
end VrfRefine.TableVrf.Lottery
