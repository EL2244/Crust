import VrfRefine.LatticeVrf.Proof.RingTables
/-! # The two transforms -/
noncomputable section
namespace VrfRefine.LatticeVrf.Ntt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice ring.field ring.ntt

abbrev Values := Array I64 256#usize
/-- Place x is at most B in size, and stands for w x. -/
def Reps (B : ℤ) (a : Values) (w : ℕ → Zq) : Prop := ∀ x < 256, Rep B a.val[x]! (w x)
theorem Reps.mono {B B' a w w'} (h : Reps B a w) (e : B ≤ B') (e' : ∀ x < 256, w x = w' x) : Reps B' a w' :=
  fun x hx => e' x hx ▸ (h x hx).mono e

theorem forward_stage_spec (a b : Values) (t : Row) {B w s} (ha : Reps B a w) (hB : B ≤ 2 ^ 60) (ht : IsRow t ψ s) :
    forward_stage a b t ⦃ r => Reps (B + 2 * (281474305622017 : ℤ)) r (fst ψ s w) ⦄ := by
  unfold forward_stage forward_stage_loop HALF
  refine index_loop _ (fun k y => ∀ x < 2 * k, Rep (B + 2 * (281474305622017 : ℤ)) y.val[x]! (fst ψ s w x)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e h
    have hi : i.val < 128 := hi
    simp only [forward_stage_loop.body, e, bind_tc_ok, HALF]
    step with aread as ⟨u, eu⟩
    step as ⟨i1, e1⟩
    step with aread as ⟨f, ef⟩
    step with aread as ⟨c, ec⟩
    have hu := eu ▸ ha i.val (by omega)
    have hf := (ef ▸ ha i1.val (by omega)).2.2
    apply spec_bind (mul_spec f c (ec ▸ ht i.val hi)); intro v hv
    apply spec_bind (add_spec u v hu hv (by omega)); intro f1 h1
    step as ⟨i2, e2⟩
    step as ⟨y1, ey1⟩
    apply spec_bind (sub_spec u v hu hv (by omega)); intro f2 h2
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨y2, ey2⟩
    refine ⟨_, rfl, fun x hx => ?_⟩
    rw [hf, e1] at h1 h2
    rw [ey2, aset _ _ _ _ (by scalar_tac), ey1, aset _ _ _ _ (by scalar_tac), fst]
    split_ifs with c1 c2 c2 c3 c3
    · omega
    · rwa [show x / 2 = i.val by omega]
    · rwa [show x / 2 = i.val by omega]
    · omega
    all_goals simpa only [fst, c3, if_true, if_false] using h x (by omega)
  · rintro it it' y e h
    simp only [forward_stage_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- An inverse stage undoes a forward stage, up to the factor 2. -/
theorem inverse_stage_spec (a b : Values) (t : Row) {B w s} {k : Zq} (ha : Reps B a fun x => k * fst ψ s w x) (hB : B ≤ 2 ^ 60)
    (hB' : (281474305622017 : ℤ) ≤ B) (ht : IsRow t ψ' s) : inverse_stage a b t ⦃ r => Reps (2 * B) r fun x => 2 * k * w x ⦄ := by
  unfold inverse_stage inverse_stage_loop HALF
  refine index_loop _ (fun n y => ∀ x < n, Rep (2 * B) y.val[x]! (2 * k * w x) ∧ Rep (2 * B) y.val[x + 128]! (2 * k * w (x + 128)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e h
    have hi : i.val < 128 := hi
    simp only [inverse_stage_loop.body, e, bind_tc_ok, HALF]
    step as ⟨i1, e1⟩
    step with aread as ⟨u, eu⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with aread as ⟨v, ev⟩
    have hu := eu ▸ ha i1.val (by omega)
    have hv := ev ▸ ha i3.val (by omega)
    simp only [fst] at hu hv
    rw [if_pos (by omega), show i1.val / 2 = i.val by omega] at hu
    rw [if_neg (by omega), show i3.val / 2 = i.val by omega] at hv
    apply spec_bind (add_spec u v hu hv (by omega)); intro f1 h1
    step as ⟨y1, ey1⟩
    apply spec_bind (sub_spec u v hu hv (by omega)); intro f2 h2
    step with aread as ⟨c, ec⟩
    apply spec_bind (mul_spec f2 c (ec ▸ ht i.val hi)); intro f3 h3
    step as ⟨i4, e4⟩
    step as ⟨y2, ey2⟩
    refine ⟨_, rfl, fun x hx => ?_⟩
    rw [ey2, aset _ _ _ _ (by scalar_tac), aset _ _ _ _ (by scalar_tac), ey1, aset _ _ _ _ (by scalar_tac), aset _ _ _ _ (by scalar_tac)]
    by_cases c1 : x = i.val
    · subst c1
      rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      refine ⟨⟨by linarith [h1.1], by linarith [h1.2.1], h1.2.2.trans (by ring)⟩, (h3.mono (by omega)).1, (h3.mono (by omega)).2.1, ?_⟩
      rw [h3.2.2, h2.2.2]
      linear_combination 2 * k * w (i.val + 128) * tw_inv ψ_inv s i.val
    · rw [if_neg (by omega), if_neg c1, if_neg (by omega), if_neg (by omega)]
      exact h x (by omega)
  · rintro it it' y e h
    simp only [inverse_stage_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, fun x hx => ?_⟩
    by_cases c : x < 128
    · exact (h x c).1
    · have := (h (x - 128) (by simp; omega)).2
      rwa [show x - 128 + 128 = x by omega] at this

theorem forward_spec (a : Values) {w} (ha : Reps (2 * (281474305622017 : ℤ)) a w) : forward a ⦃ r => Reps (18 * (281474305622017 : ℤ)) r (fwd ψ w 8) ⦄ := by
  unfold forward STAGES
  step as ⟨n, en⟩
  have : forward_loop ⟨0#usize, n⟩ a (Array.repeat 256#usize Fq.ZERO) ⦃ r => Reps (18 * (281474305622017 : ℤ)) r (fwd ψ w 8) ⦄ := by
    unfold forward_loop
    refine index_loop _ (fun k y => Reps ((2 + 4 * k) * (281474305622017 : ℤ)) y.1 (fwd ψ w (2 * k))) _ _ _ _ (by simp) (by simpa [fwd] using ha) ?_ ?_
    · rintro i it it' ⟨y, z⟩ hi e h
      simp only [forward_loop.body, e, bind_tc_ok]
      step with forward_table as ⟨t, ht⟩
      step as ⟨i1, e1⟩
      step with aread as ⟨r, er⟩
      apply spec_bind (forward_stage_spec y z r h (by omega) (er ▸ ht _ (by omega))); intro z1 h1
      step with forward_table as ⟨t, ht⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with aread as ⟨r', er'⟩
      apply spec_bind (forward_stage_spec z1 y r' h1 (by omega) (er' ▸ ht _ (by omega))); intro y1 h2
      simp only [spec_ok]
      refine ⟨_, rfl, h2.mono (by push_cast; omega) fun x _ => ?_⟩
      rw [e3, e2, e1]; rfl
    · rintro it it' ⟨y, z⟩ e h
      simp only [forward_loop.body, e, bind_tc_ok]
      rw [en] at h
      exact ⟨_, rfl, h⟩
  exact this

theorem inverse_spec (a : Values) {w} (ha : Reps (4 * (281474305622017 : ℤ)) a (fwd ψ w 8)) : inverse a ⦃ r => Reps (2 ^ 60) r fun x => 256 * w x ⦄ := by
  unfold inverse STAGES
  step as ⟨n, en⟩
  unfold inverse_loop
  refine index_loop _ (fun k y => Reps (4 ^ (k + 1) * (281474305622017 : ℤ)) y.1 fun x => 4 ^ k * fwd ψ w (8 - 2 * k) x) _ _ _ _ (by simp)
    (by simpa using ha) ?_ ?_
  · rintro i it it' ⟨y, z⟩ hi e h
    simp only [inverse_loop.body, e, bind_tc_ok, STAGES]
    have p : (1 : ℤ) ≤ 4 ^ i.val ∧ (4 : ℤ) ^ i.val ≤ 4 ^ 3 := ⟨one_le_pow₀ (by decide), pow_le_pow_right₀ (by decide) (by omega)⟩
    rw [pow_succ, show 8 - 2 * i.val = 6 - 2 * i.val + 1 + 1 by omega] at h
    step with inverse_table as ⟨t, ht⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with aread as ⟨r, er⟩
    apply spec_bind (inverse_stage_spec y z r h (by omega) (by omega)
      (by rw [er, show i3.val = 6 - 2 * i.val + 1 by omega]; exact ht _ (by omega))); intro z1 h1
    step with inverse_table as ⟨t, ht⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with aread as ⟨r', er'⟩
    apply spec_bind (inverse_stage_spec z1 y r' h1 (by omega) (by omega)
      (by rw [er', show i6.val = 6 - 2 * i.val by omega]; exact ht _ (by omega))); intro y1 h2
    simp only [spec_ok]
    refine ⟨_, rfl, h2.mono (by rw [pow_succ, pow_succ]; omega) fun x _ => ?_⟩
    rw [show 8 - 2 * (i.val + 1) = 6 - 2 * i.val by omega]; ring
  · rintro it it' ⟨y, z⟩ e h
    simp only [inverse_loop.body, e, bind_tc_ok]
    rw [en] at h
    exact ⟨_, rfl, h.mono (by decide) fun x _ => by norm_num [fwd]⟩

theorem coefficients_spec (a : Values) {w} (ha : Reps (4 * (281474305622017 : ℤ)) a (fwd ψ w 8)) :
    coefficients a ⦃ r => ∀ x < 256, 0 ≤ r.val[x]!.val ∧ r.val[x]!.val < (281474305622017 : ℤ) ∧ (r.val[x]!.val : Zq) = 256 * w x ⦄ := by
  unfold coefficients coefficients_loop ring.DEGREE
  apply spec_bind (inverse_spec a ha); intro v hv
  refine spec_mono (fill_loop _ (fun x (r : I64) => 0 ≤ r.val ∧ r.val < (281474305622017 : ℤ) ∧ (r.val : Zq) = 256 * w x) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h x hx => h.1 x (by simp) hx
  · intro i it it' y _ hi e _ _
    simp only [coefficients_loop.body, e, bind_tc_ok]
    step with aread as ⟨f, ef⟩
    apply spec_bind (canonical_spec f (ef ▸ hv _ hi)); intro c hc
    step as ⟨r, er⟩
    exact ⟨c, hc.1, hc.2.1, hc.2.2, by rw [er]⟩
  · intro it it' y e
    simp [coefficients_loop.body, e]
end VrfRefine.LatticeVrf.Ntt
