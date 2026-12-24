import Vrf.Symmetric.Crate.Proof.IdealLands
import Vrf.Symmetric.Ideal.Main
import Vrf.Symmetric.Secret.Proof.Ascon
/-! # The figure for an ideal permutation -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Fintype

theorem work_sixty {q D H q' D' c : ℝ} (q0 : 0 ≤ q) (hD : 2 ≤ D) (H0 : 0 ≤ H) (h₁ : q' * D' ≤ 54 * (q * D)) (h₂ : c ≤ 12 * H + q) :
    work q' D' c ≤ 60 * work q D H := by
  have a0 := Real.sqrt_nonneg H; have b0 := Real.sqrt_nonneg (q * D)
  have ea := Real.sq_sqrt H0; have eb := Real.sq_sqrt (show 0 ≤ q * D by positivity)
  have x : √c ≤ 3.47 * √H + 0.7072 * √(q * D) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg a0 b0]⟩
  have y : √(q' * D') ≤ 7.349 * √(q * D) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  unfold Core.work
  calc _ ≤ (7.71 * (√H + 2 * √(q * D))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ _ := by nlinarith [sq_nonneg (√H + 2 * √(q * D))]
theorem err_le (P : Params) (hk : keys P ≤ 2 ^ 10) (hc : 2 ≤ card P.G.Chal) (lo : 2 ^ 41 ≤ P.thr) (hi : P.thr ≤ 2 ^ 64) {n : ℕ}
    (hn : n ≤ 2 ^ 64) {W W' : ℝ} (h : √W' ≤ √W + 1.002 * 2 ^ 18 * √n) (hW : n * (2 * nvHide P) ≤ W) :
    quantumErr P 2 n W' ≤ 1.51 * W / 2 ^ 128 + 1.6 * n / 2 ^ 99 := by
  have c : (2 : ℝ) ≤ card P.G.Chal := by exact_mod_cast hc
  have l : (2 : ℝ) ^ 41 ≤ P.thr := by exact_mod_cast lo
  have u : (P.thr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  have c1 : 1 / (card P.G.Chal : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two c
  have c0 : 0 ≤ 1 / (card P.G.Chal : ℝ) := by positivity
  have b : (faker P).stuck ≤ 1 / 2 ^ 128 := (stuck_le P hi (by omega) _ rfl).trans
    (pow_small (by clear hk hn h hc lo hi hW; nlinarith) (by clear hk hn h hc lo hi hW; nlinarith) _ rfl)
  have k : (keys P : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hk
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := by positivity
  have nv : (0 : ℝ) ≤ n * nvHide P := by positivity
  have t : (n.choose 3 : ℝ) ≤ n * (2 ^ 64) ^ 2 / 6 := by
    have : (n.choose 3 : ℝ) ≤ n ^ 3 / 6 := by
      simpa only [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] using Nat.choose_le_pow_div (α := ℝ) 3 n
    exact this.trans (by rw [pow_succ' (n : ℝ) 2]; gcongr)
  have a : crowd P 2 n ≤ n / 2 ^ 100 := by
    calc _ ≤ n * (2 ^ 64) ^ 2 / 6 * (2 ^ 10) ^ (2 + 1) / (2 ^ 128 : ℝ) ^ 2 := by unfold crowd; gcongr
      _ ≤ _ := by linarith
  have W0 : 0 ≤ W := le_trans (by positivity) hW
  have r : (5 + 2 * keys P) * √(W' * n / 2 ^ 256) ≤ 2053 * ((W / 2 ^ 11 + 2 ^ 9 * n + 1.002 * 2 ^ 18 * n) / 2 ^ 128) := by
    have sn := Real.mul_self_sqrt n0
    have am : √W * √n ≤ W / 2 ^ 11 + 2 ^ 9 * n := by nlinarith [sq_nonneg (√W - 2 ^ 10 * √n), Real.sq_sqrt W0]
    have : √(W' * n / 2 ^ 256) ≤ (W / 2 ^ 11 + 2 ^ 9 * n + 1.002 * 2 ^ 18 * n) / 2 ^ 128 := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ n0, show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
      refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg n)).trans ?_) (by positivity)
      rw [add_mul, mul_assoc, sn]; linarith
    exact mul_le_mul (by linarith) this (Real.sqrt_nonneg _) (by positivity)
  have s : n * (faker P).stuck ≤ n * (1 / 2 ^ 128) := mul_le_mul_of_nonneg_left b n0
  rw [quantumErr, mul_add, mul_add, mul_add, ← mul_div_assoc (n : ℝ) (nvHide P)]
  generalize (n.choose (2 + 1) : ℝ) = x at t
  linarith
theorem works (q d h n v H : ℕ) (eh : H = h + 1280 + n * (2 * v)) (v1 : 1 ≤ v) (v2 : v ≤ 2 ^ 24) : let W := Core.work q (max d (n + 2 : ℕ)) H
    Core.work (((2 ^ (2 + 1) - 2 : ℕ) : ℝ) * (3 * q : ℕ)) (max ((3 * d : ℕ) : ℝ) (n + 2)) (((2 ^ (2 + 1) - 2) * (2 * h + n * (2 * v)) : ℕ) + (q + 1 : ℕ)) ≤ 60 * W ∧
    Core.work (3 * q : ℕ) (3 * d : ℕ) (2 * (2 * h + 2 * n + 3) + (q + 1) + 3 : ℕ) ≤ 60 * W ∧
    √(Core.work q d (h + 1280 + n * (2 ^ 36 + 16 * v) : ℕ)) ≤ √W + 1.002 * 2 ^ 18 * √n ∧ n * (2 * v : ℝ) ≤ W := by
  intro W
  have q0 : (0 : ℝ) ≤ q := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have n0 : (0 : ℝ) ≤ n := by positivity
  have h0 : (0 : ℝ) ≤ h := by positivity
  have v0 : (0 : ℝ) ≤ n * v := by positivity
  have e : (H : ℝ) = h + 1280 + 2 * (n * v) := by rw [eh]; push_cast; ring
  have v3 : (n : ℝ) ≤ n * v := le_mul_of_one_le_right n0 (by exact_mod_cast v1)
  have v4 : (n : ℝ) * v ≤ n * 2 ^ 24 := mul_le_mul_of_nonneg_left (by exact_mod_cast v2) n0
  have D₁ : (d : ℝ) ≤ max (d : ℝ) (n + 2 : ℕ) := le_max_left ..
  have D₂ : (n : ℝ) + 2 ≤ max (d : ℝ) (n + 2 : ℕ) := by exact_mod_cast le_max_right (d : ℝ) (n + 2 : ℕ)
  have D₃ : max ((3 * d : ℕ) : ℝ) (n + 2) ≤ 3 * max (d : ℝ) (n + 2 : ℕ) := max_le (by push_cast at D₁ ⊢; linarith) (by linarith)
  simp only [W]
  generalize max (d : ℝ) (n + 2 : ℕ) = D at *
  generalize max ((3 * d : ℕ) : ℝ) (n + 2) = D' at *
  have a := mul_le_mul_of_nonneg_left D₃ q0; have b := mul_le_mul_of_nonneg_left D₁ q0; have c := mul_nonneg q0 d0
  refine ⟨work_sixty q0 (by linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith),
    work_sixty q0 (by linarith) (by positivity) (by push_cast; linarith) (by push_cast; linarith), ?_, ?_⟩
  · unfold Core.work
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have x : √((h + 1280 + n * (2 ^ 36 + 16 * v) : ℕ) : ℝ) ≤ √H + 1.002 * 2 ^ 18 * √n := Real.sqrt_le_iff.2 ⟨by positivity, by
      push_cast; nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) H), Real.sq_sqrt n0,
        mul_nonneg (Real.sqrt_nonneg (H : ℝ)) (Real.sqrt_nonneg (n : ℝ))]⟩
    linarith [Real.sqrt_le_sqrt b]
  · have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) H)
    unfold Core.work; nlinarith [Real.sqrt_nonneg (H : ℝ), Real.sqrt_nonneg ((q : ℝ) * D)]
theorem ideal_sum {W p e i d n z : ℝ} (hz : 1.6 * n / 2 ^ 99 + 102 / 2 ^ 62 ≤ z) (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 122) (d0 : 0 ≤ d) (hi : i ≤ 2 ^ 256)
    (hp : p ≤ (√(8.08 * (60 * W) / 2 ^ 128) + √((60 * W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62)) ^ 2 + i / 2 ^ 320)
    (he : e ≤ 1.51 * W / 2 ^ 128 + 1.6 * n / 2 ^ 99) : p + e ≤ 492 * W / 2 ^ 128 + z ∧
    ((4 * d + 1) * W ≤ 2 ^ 117 → (4 * d + 1) * z ≤ 1 / 2 ^ 7 → √((4 * d + 1) * (p + e)) ≤ 1 / 2) ∧
    ((4 * d + 1) * W ≤ 2 ^ 115 → (4 * d + 1) * z ≤ 1 / 2 ^ 9 → √((4 * d + 1) * (p + e)) ≤ 1 / 4) := by
  have f : (60 * W / 2 ^ 138) ^ 4 ≤ 60 * W / 2 ^ 138 / 2 ^ 30 := by
    have : 60 * W / 2 ^ 138 ≤ 1 / 2 ^ 10 := by linarith
    calc _ = 60 * W / 2 ^ 138 * (60 * W / 2 ^ 138) ^ 3 := by ring
      _ ≤ 60 * W / 2 ^ 138 * (1 / 2 ^ 10) ^ 3 := by gcongr
      _ = _ := by ring
  have ea := Real.sq_sqrt (show 0 ≤ 8.08 * (60 * W) / 2 ^ 128 by positivity)
  have eb := Real.sq_sqrt (show 0 ≤ (60 * W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62 by positivity)
  have one : p + e ≤ 492 * W / 2 ^ 128 + z := by
    generalize √(8.08 * (60 * W) / 2 ^ 128) = a at hp ea
    generalize √((60 * W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62) = b at hp eb
    have : (a + b) ^ 2 ≤ 101 / 100 * a ^ 2 + 101 * b ^ 2 := by nlinarith [sq_nonneg (a / 10 - 10 * b)]
    rw [show (8.08 : ℝ) = 202 / 25 by norm_num] at ea
    generalize (60 * W / 2 ^ 138) ^ 4 = y at f eb
    generalize (a + b) ^ 2 = c at hp this
    rw [ea, eb] at this
    have k : i / 2 ^ 320 ≤ 1 / 2 ^ 64 := by
      rw [show (2 : ℝ) ^ 320 = 2 ^ 256 * 2 ^ 64 from pow_add 2 256 64, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hi) (by positivity)
    generalize i / 2 ^ 320 = j at hp k
    linarith
  refine ⟨one, fun a b => Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩, fun a b => Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩ <;>
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 4 * d + 1 by positivity)]
theorem crate_calls (In : Type) (u : Setting) (h : u.Crate) : nvHide (params In u) ≤ 2 ^ 24 := by
  have k := (crate_sizes In u h).1
  obtain ⟨G, b, c, _, _, _, _, _⟩ := u
  obtain ⟨⟨τ, b', c'⟩, hs, hG, hb, hc⟩ := h
  dsimp only at hG hb hc; subst hG hb hc
  have e : card (Crt.even τ b).E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have f : ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∑ i : Fin x.1, 2 ^ (Crt.depth x.1 x.2.1 i - 1 + 2) *
      ((x.2.2 + 712 + 12 * (Crt.depth x.1 x.2.1 i - 1 + 1) + 127) / 128 + 2) ≤ 2 ^ 24 - 2 ^ 14 := by decide +kernel
  have g (a e k : ℕ) (ha : a ≤ 2 ^ 24 - 2 ^ 14) (he : e = 312) (hk : k ≤ 2 ^ 10) :
      a + 4 * e + 4 * (128 + 712 + 8 + 904) + 1280 + k + 16 ≤ 2 ^ 24 := by omega
  exact g _ _ _ (f _ hs) e k
attribute [local irreducible] NoDraw nvHide in
theorem crateIdeal : CrateIdeal := fun In _ u _ _ ν A q d h n cr wi hν hA hn => by
  beta_reduce; intro e hI
  subst e
  intro S W x s hs hs' hW
  have hn' : n ≤ 2 ^ 64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only at hs' <;> omega
  obtain ⟨-, -, c⟩ := crateLands In u 2 A q d h n cr wi hν hA hn
  obtain ⟨k₁, k₃, k₂⟩ := crate_sizes In u cr
  have sizes : 2 ≤ card (params In u).G.Chal ∧ (params In u).thr ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, ch, -, hi, -⟩ := sets In u cr wi
    refine ⟨ch ▸ Nat.le_self_pow (fun e => ?_) 2, hi⟩
    rw [show (params In u).thr = 2 ^ (u.b - 64) / 9 from rfl, e] at k₂; exact absurd k₂ (by decide)
  obtain ⟨w₁, w₂, w₃, w₄⟩ := works q d h n (nvHide (params In u)) _ rfl (le_trans (by norm_num) k₃) (crate_calls In u cr)
  have p := predicting128 _ _ _ _ expand In (shared (params In u)) (ideal _) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim))
    plain_stream plain_stream whole_ideal _ _ _ padded (predictorOn A 2) _ _ _ _ _ _ _ n (q + 1) (60 * W)
    (fun p => by convert paddedShare In (Padded.Group (params In u)) p)
    (fun pk => (c pk).1) (fun pk => (c pk).2.1) (fun pk => (c pk).2.2) hn' w₁ w₂ (by linarith) ((thin In).2 _)
  have m : (n : ℝ) ≤ 2 ^ s.1 := by exact_mod_cast hs'
  have all (z) (hz) := ideal_sum (d := d) (z := z) hz (sq_nonneg _) hW (Nat.cast_nonneg _) (by exact_mod_cast hI) p
    (err_le (params In u) k₁ sizes.1 k₂ sizes.2 hn' w₃ w₄)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> dsimp only at m ⊢ <;> refine (all _ (by linarith)).imp_right (And.imp ?_ ?_) <;>
  · intro this a b
    have b' := (Nat.cast_le (α := ℝ)).2 b
    push_cast at b'
    exact this a (by linarith)
theorem work_le (q d c : ℝ) (hq : 0 ≤ q * d) (hc : 0 ≤ c) : 4 * (q * d) ≤ Core.work q d c ∧ Core.work q d c ≤ 9 * c + 4.5 * (q * d) := by
  have a := Real.sq_sqrt hq; have b := Real.sq_sqrt hc
  unfold Core.work
  constructor <;> nlinarith [sq_nonneg (4 * √c - √(q * d)), mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg (q * d))]
theorem range_real {q d h n v N B T C : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (v0 : 0 ≤ v) (v1 : v ≤ 2 ^ 24) (N0 : 0 ≤ N)
    (T0 : 0 < T) (e : B = 4 * N * T) (hC : C ≤ N + 2) (small : 9 * ((4 * C + 1) * (1280 + N * 2 ^ 25)) + 9 * (B / 2 ^ 7) + 4.5 * (T / 2 * (N + 2)) ≤ B) :
    let W := Core.work q (max d (n + 2)) (h + 1280 + n * (2 * v))
    (N ≤ n → (4 * d + 1) * W ≤ B → (4 * d + 1) * q < T) ∧
    (n ≤ N → d ≤ C → (4 * d + 1) * q ≤ T / 2 → (4 * d + 1) * h ≤ B / 2 ^ 7 → (4 * d + 1) * W ≤ B) := by
  intro W
  have m := le_max_right d (n + 2)
  obtain ⟨lo, hi⟩ : 4 * (q * max d (n + 2)) ≤ W ∧ W ≤ 9 * (h + 1280 + n * (2 * v)) + 4.5 * (q * max d (n + 2)) :=
    work_le _ _ _ (by positivity) (by positivity)
  have D0 : 0 ≤ 4 * d + 1 := by positivity
  refine ⟨fun a b => lt_of_not_ge fun c => ?_, fun a b c k => ?_⟩
  · have := mul_le_mul c (show N + 2 ≤ max d (n + 2) by linarith) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left lo D0]
  · have x := mul_le_mul c (show max d (n + 2) ≤ N + 2 from max_le (by linarith) (by linarith)) (by positivity) (by positivity)
    have y : (4 * d + 1) * (1280 + n * (2 * v)) ≤ (4 * C + 1) * (1280 + N * 2 ^ 25) :=
      mul_le_mul (by linarith) (by nlinarith [mul_le_mul a v1 v0 N0]) (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hi D0]
attribute [local irreducible] nvHide in
theorem crateRange : CrateRange := fun In u cr q d h n s hs => by
  have v : (nvHide (params In u) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls In u cr
  have all (N B T C) := @range_real q d h n _ N B T C (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) v
  have e : idealWork In u q d h n = Core.work q (max d (n + 2)) (h + 1280 + n * (2 * nvHide (params In u))) := by
    unfold idealWork; push_cast; rfl
  rw [e]
  have key := all (2 ^ s.1) (2 ^ s.2.1) (2 ^ (s.2.1 - s.1 - 2)) (2 ^ s.2.2) (by positivity) (by positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> dsimp only at key ⊢ <;>
  · have := key (by norm_num) (by norm_num) (by norm_num)
    refine ⟨fun a b => ?_, fun a b c k => this.2 (by exact_mod_cast a) (by exact_mod_cast b) ?_ ?_⟩
    · exact_mod_cast this.1 (by exact_mod_cast a) b
    · have := (Nat.cast_le (α := ℝ)).2 c; push_cast at this; norm_num; linarith
    · have := (Nat.cast_le (α := ℝ)).2 k; push_cast at this; norm_num; linarith
end Vrf.Symmetric.AsconVrf
