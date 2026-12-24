import VrfRefine.LatticeVrf.Proof.RingField
import VrfRefine.LatticeVrf.Proof.Flat
/-! # The loops of Stretch over coefficients -/
noncomputable section
namespace VrfRefine.LatticeVrf.Stretch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice Ntt expand.stretch
abbrev Polys := alloc.vec.Vec Poly

/-- A loop that writes coefficient k of a vector at turn k. -/
theorem flat_loop (body : Span × Polys → Result (ControlFlow (Span × Polys) Polys)) (f : ℕ → ℤ) (b : Usize) (s : Polys) (n : ℕ)
    (hb : b.val = n * 256) (hl : s.val.length = n)
    (hs : ∀ (k : Usize) it it' (x : Polys), k.val < n * 256 → nextOf it = ok (some k, it') → x.val.length = n → co x.val k = co s.val k →
      body (it, x) ⦃ r => ∃ (x' : Polys) (i m : Usize) (v : I32), r = .cont (it', x') ∧ i.val = k.val / 256 ∧ m.val = k.val % 256 ∧
        x'.val = x.val.set i.val (x.val[i.val]!.set m v) ∧ v.val = f k ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = n ∧ ∀ j < 256 * n, co r.val j = f j ⦄ := by
  refine index_loop body (fun k x => x.val.length = n ∧ ∀ j, co x.val j = if j < k then f j else co s.val j) _ _ b s (by simp)
    ⟨hl, by simp⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h0, h1⟩
    refine spec_mono (hs k it it' x (hb ▸ hk) e h0 (by simpa using h1 k)) ?_
    rintro _ ⟨x', i, m, v, rfl, ei, em, ex, ev⟩
    refine ⟨_, rfl, by simp [ex, h0], fun j => ?_⟩
    rw [ex, co_set _ k (by omega) i m ei em, h1, ev]
    split_ifs <;> first | rfl | omega | simp [*]
  · rintro it it' x e ⟨h0, h1⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, fun j hj => by rw [h1, if_pos (by omega)]⟩

theorem pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℤ) ≤ 2 ^ a ∧ (2 : ℤ) ^ a ≤ 2 ^ b :=
  ⟨one_le_pow₀ (by decide), pow_le_pow_right₀ (by decide) h⟩

theorem residue_loop (b rank : Usize) (logq found : U32) (φ : alloc.vec.Vec Res) (y u : Polys) (scale : I64) {n ℓ : ℕ} (f : ℕ → ℤ)
    (hb : b.val = n * 256) (hr : rank.val = n) (hn : n ≤ 9) (hℓ : ℓ ≤ 6) (hf : found.val < ℓ) (hq : logq.val ≤ 20)
    (lφ : φ.val.length = ℓ * n) (ly : y.val.length = n) (lu : u.val.length = n) (hs : 0 ≤ scale.val ∧ scale.val ≤ 2 ^ 20)
    (hφ : ∀ j < 256 * n, co φ.val (256 * (n * found.val) + j) = f j % (281474305622017 : ℤ) ∧ |f j| ≤ 2 ^ 46)
    (hy : ∀ j < 256 * n, 0 ≤ co y.val j ∧ co y.val j ≤ 2 ^ 20) :
    stretch_layer_loop0_loop0 ⟨0#usize, b⟩ logq rank φ y found scale u ⦃ r => r.val.length = n ∧
      ∀ j < 256 * n, co r.val j = (f j - scale.val * co y.val j) % 2 ^ logq.val ⦄ := by
  unfold stretch_layer_loop0_loop0
  refine flat_loop _ _ b u n hb lu ?_ ?_
  · intro k it it' x hk e lx _
    simp only [stretch_layer_loop0_loop0.body, e, bind_tc_ok, ring.DEGREE]
    obtain ⟨p0, p1⟩ := hφ k.val (by omega)
    obtain ⟨y0, y1⟩ := hy k.val (by omega)
    have q := pow_le hq
    have a0 : (found.val + 1) * n ≤ ℓ * n := Nat.mul_le_mul_right _ hf
    have a1 : ℓ * n ≤ 6 * 9 := Nat.mul_le_mul hℓ hn
    rw [add_one_mul] at a0
    step as ⟨i, ei⟩
    step as ⟨m, em⟩
    step with UScalar.cast_inBounds_spec as ⟨i2, e2⟩
    rw [← hr, ← e2] at a0
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with vread as ⟨a, ea⟩
    step with aread as ⟨c, ec⟩
    have vc : c.val = f k.val % (281474305622017 : ℤ) := by
      rw [← p0, ec, ea, co, mul_comm n, ← e2, show i2.val * n = i3.val by rw [e3, hr], show i4.val = (256 * i3.val + k.val) / 256 by omega,
        show m.val = (256 * i3.val + k.val) % 256 by omega]
    rw [abs_le] at p1
    step as ⟨c', ec'⟩
    have vc' : c'.val = f k.val := by unfold qq at ec'; omega
    step with vread as ⟨a1, ea1⟩
    step with aread as ⟨t, et⟩
    have vt : t.val = co y.val k.val := by rw [et, ea1, co, ei, em]
    step with IScalar.cast_inBounds_spec as ⟨t1, e1⟩
    have m0 : 0 ≤ t1.val * scale.val := mul_nonneg (by omega) hs.1
    have m1 : t1.val * scale.val ≤ 2 ^ 20 * 2 ^ 20 := mul_le_mul (by omega) hs.2 hs.1 (by decide)
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step with shl_u_spec as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12, _⟩
    rw [i64_and_low i9 i11 (k := logq.val) (by omega) (by omega)] at e12
    have r0 := Int.emod_nonneg i9.val (show (2 : ℤ) ^ logq.val ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos i9.val (show (0 : ℤ) < 2 ^ logq.val by omega)
    step with vwrite as ⟨a2, back, ea2, eb⟩
    step with IScalar.cast_inBounds_spec as ⟨v, ev⟩
    step as ⟨a3, ea3⟩
    exact ⟨_, i, m, v, rfl, ei, em, by rw [eb, ea3, ea2], by rw [ev, e12, e9, e8, vc', e1, vt, mul_comm]⟩
  · intro it it' x e
    simp [stretch_layer_loop0_loop0.body, e]

theorem digit_loop (b : Usize) (logB : U32) (y r : Polys) (place : I32) {n : ℕ} (hb : b.val = n * 256) (hB : logB.val ≤ 4)
    (ly : y.val.length = n) (lr : r.val.length = n) (hp : 0 ≤ place.val ∧ place.val ≤ 2 ^ 16)
    (hy : ∀ j < 256 * n, 0 ≤ co y.val j ∧ co y.val j ≤ 2 ^ 20) :
    stretch_layer_loop0_loop1 ⟨0#usize, b⟩ logB y r place ⦃ y' => y'.val.length = n ∧
      ∀ j < 256 * n, co y'.val j = co y.val j + place.val * (co r.val j % 2 ^ logB.val) ⦄ := by
  unfold stretch_layer_loop0_loop1
  refine flat_loop _ _ b y n hb ly ?_ ?_
  · intro k it it' x hk e lx hx
    simp only [stretch_layer_loop0_loop1.body, e, bind_tc_ok, ring.DEGREE]
    obtain ⟨y0, y1⟩ := hy k.val (by omega)
    have q := pow_le hB
    step as ⟨i, ei⟩
    step as ⟨m, em⟩
    step with vread as ⟨a, ea⟩
    step with aread as ⟨c, ec⟩
    have vc : c.val = co r.val k.val := by rw [ec, ea, co, ei, em]
    step with shl_u_spec as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    rw [Scalar.i32_and_low c i4 (k := logB.val) (by omega) (by omega)] at e5
    have r0 := Int.emod_nonneg c.val (show (2 : ℤ) ^ logB.val ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos c.val (show (0 : ℤ) < 2 ^ logB.val by omega)
    have m0 : 0 ≤ i5.val * place.val := mul_nonneg (by omega) hp.1
    have m1 : i5.val * place.val ≤ 2 ^ 4 * 2 ^ 16 := mul_le_mul (by omega) hp.2 hp.1 (by decide)
    step as ⟨i6, e6⟩
    step with vwrite as ⟨a2, back, ea2, eb⟩
    step with aread as ⟨t, et⟩
    have vt : t.val = co y.val k.val := by rw [← hx, et, ea2, co, ei, em]
    step as ⟨v, ev⟩
    step as ⟨a3, ea3⟩
    exact ⟨_, i, m, v, rfl, ei, em, by rw [eb, ea3, ea2], by rw [ev, e6, e5, vc, vt, mul_comm]⟩
  · intro it it' x e
    simp [stretch_layer_loop0_loop1.body, e]

theorem last_loop (b : Usize) (w : U32) (y r : Polys) {n : ℕ} (hb : b.val = n * 256) (hw : w.val ≤ 16)
    (ly : y.val.length = n) (lr : r.val.length = n) (hy : ∀ j < 256 * n, 0 ≤ co y.val j ∧ co y.val j ≤ 2 ^ 20)
    (hr : ∀ j < 256 * n, |co r.val j| ≤ 4) :
    stretch_layer_loop1 ⟨0#usize, b⟩ y w r ⦃ y' => y'.val.length = n ∧
      ∀ j < 256 * n, co y'.val j = co y.val j - 2 ^ w.val * co r.val j ⦄ := by
  unfold stretch_layer_loop1
  refine flat_loop _ _ b y n hb ly ?_ ?_
  · intro k it it' x hk e lx hx
    simp only [stretch_layer_loop1.body, e, bind_tc_ok, ring.DEGREE]
    obtain ⟨y0, y1⟩ := hy k.val (by omega)
    have q := pow_le hw
    step as ⟨i, ei⟩
    step as ⟨m, em⟩
    step with vread as ⟨a, ea⟩
    step with aread as ⟨c, ec⟩
    have vc : c.val = co r.val k.val := by rw [ec, ea, co, ei, em]
    step with shl_u_spec as ⟨i2, e2⟩
    have m0 : |c.val * i2.val| ≤ 4 * 2 ^ 16 := by
      rw [abs_mul]
      exact mul_le_mul (vc ▸ hr _ (by omega)) (abs_le.2 ⟨by scalar_tac, by scalar_tac⟩) (abs_nonneg _) (by decide)
    rw [abs_le] at m0
    step as ⟨i3, e3⟩
    step with vwrite as ⟨a2, back, ea2, eb⟩
    step with aread as ⟨t, et⟩
    have vt : t.val = co y.val k.val := by rw [← hx, et, ea2, co, ei, em]
    step as ⟨v, ev⟩
    step as ⟨a3, ea3⟩
    exact ⟨_, i, m, v, rfl, ei, em, by rw [eb, ea3, ea2], by rw [ev, e3, e2, vc, vt, one_mul, mul_comm]⟩
  · intro it it' x e
    simp [stretch_layer_loop1.body, e]
end VrfRefine.LatticeVrf.Stretch
