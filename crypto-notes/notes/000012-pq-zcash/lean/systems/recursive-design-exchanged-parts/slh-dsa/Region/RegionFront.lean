import Region.DegreeRounds
/-! The front with a region in copies: a table that breaks a row ends in a false claim. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
variable {K Msg Cell ι : Type} [Field K] [Fintype K] [CharP K 2]
/-- blocks first, then words -/
theorem mle_rot {w : List K} {n} (l : w.length = n + 8) (f : ℕ → K) : mle w (fun J => f (J / 2 ^ n + 256 * (J % 2 ^ n))) = mle (w.drop n ++ w.take n) f := by
  rw [mle2 w (by omega) fun x y => f (y + 256 * x), OracleLayers.mle_app, mle_sw, show (w.drop n).length = 8 by simp [l]]; rfl
theorem ip_rot (n) (A f : ℕ → K) : ip (n + 8) (fun J => A (J / 2 ^ n + 256 * (J % 2 ^ n))) (fun J => f (J / 2 ^ n + 256 * (J % 2 ^ n))) = ip (n + 8) A f := by
  rw [ip, ip, pow_add, sum_split, mul_comm, sum_split, sum_comm]
  exact sum_congr rfl fun i m => sum_congr rfl fun j _ => by rw [(dm (mem_range.1 m) j).1, (dm (mem_range.1 m) j).2]; rfl
namespace Fx
def F2 (μ : K) (v : ℕ → K) : K := ∑ l ∈ range 3, μ ^ l * v (2 * l) * v (2 * l + 1) + v 6
theorem F2_fd (μ : K) : Fd 2 (F2 μ) := fun _ h => (Deg.sum _ fun _ _ => ((h _).cmul _).mul (h _)).add ((h 6).le one_le_two)
variable (P : Fx K Cell) (dE : Msg → ℕ → K) (x W : ℕ → K)
def T0 (u : K) (k X : ℕ) : K := ∑ i ∈ range 64, P.N.lag u i * P.bl W k (256 * i + X % 2 ^ 8) (X / 2 ^ 8)
def ta (μ u : K) : ℕ → ℕ → K
  | 0 => P.T0 W u 0 | 1 => P.T0 W u 1 | 2 => P.N.tb W u 2 | 3 => P.N.tb W u 3 | 4 => P.N.tb W u 4 | 5 => P.N.tb W u 5
  | _ => fun X => P.T0 W u 2 X + μ * P.N.gl W 2 (X / 2 ^ 6) + μ ^ 2 * if X / 8 % 8 = 0 then P.N.o 0 * P.N.gl W 8 (X / 64) else 0
def er (i X : ℕ) : K := P.bl W 0 (256 * i + X % 2 ^ 8) (X / 2 ^ 8) * P.bl W 1 (256 * i + X % 2 ^ 8) (X / 2 ^ 8) + P.bl W 2 (256 * i + X % 2 ^ 8) (X / 2 ^ 8)
/-- the tables of errors at skip point i -/
def et (i j y : ℕ) : K := let N := P.N; if j = 0 then mle N.r6 fun x => P.er W i (x + 2 ^ 6 * y) else if j = 1 then N.gl W 0 y * N.gl W 1 y + N.gl W 2 y else ∑ k ∈ range 8, N.gl W (16 + k) y * N.gl W (24 + k) y + N.gl W 8 y
variable {P W} {k : ℕ}
theorem fm_lin (s : Finset ι) (c : ι → K) (G : ι → ℕ → ℕ → K) : P.fm W k (fun b y => ∑ i ∈ s, c i * G i b y) = ∑ i ∈ s, c i * P.fm W k (G i) := by
  unfold fm ip; generalize range 64 = p, range (2 ^ (8 + P.s)) = q; simp only [sum_mul, mul_sum, mul_assoc]; rw [sum_comm (s := s)]; exact sum_congr rfl fun _ _ => sum_comm
theorem fm_mle (r : List K) (G : ℕ → ℕ → ℕ → K) : P.fm W k (fun b y => mle r (G · b y)) = mle r fun x => P.fm W k (G x) := by simp only [mle_eq]; exact fm_lin _ _ G
variable [Fintype Cell] {δ : ℝ} (h : P.OK δ) {t : List K} {μ u a : K}
include h
theorem T0_mle (l : t.length = P.N.nb + 8) (k) : mle t (P.T0 W u k) = ∑ i ∈ range 64, P.N.lag u i * (∑ b ∈ range (2 ^ P.N.nb), (if P.b0 ≤ b % 2 ^ P.s ∧ b % 2 ^ P.s < P.b1 then 0 else eqT (t.drop 8) b * mle (t.take 8) fun j => P.N.bl W k (256 * i + j) b) +
    ∑ c ∈ range (2 ^ (P.N.nb - P.s)), eqT (t.drop (8 + P.s)) c * mle (t.take (8 + P.s)) fun x => P.fm W c (P.M2 k i x)) := by
  have := h.sz.2
  unfold T0; rw [mle_s]; refine sum_congr rfl fun i _ => congrArg _ ?_
  have e := mle2 t (k := 8 + P.s) (by omega) fun x c => P.fm W c (P.M2 k i x); rw [mle_eq (t.drop _), ip, show (t.drop (8 + P.s)).length = P.N.nb - P.s by simp [l]; omega] at e
  unfold bl; rw [mle_a, mle2 t (by omega) fun j b => if P.b0 ≤ b % 2 ^ P.s ∧ b % 2 ^ P.s < P.b1 then 0 else P.N.bl W k (256 * i + j) b, ← e, mle_eq (t.drop 8), ip, show (t.drop 8).length = P.N.nb by simp [l]]
  refine congrArg₂ _ (sum_congr rfl fun b _ => by split; exacts [by rw [mle_c, mul_zero], rfl]) (congrArg _ (funext fun X => ?_))
  rw [show (256 * i + X % 2 ^ 8) / 256 = i by omega, show (256 * i + X % 2 ^ 8) % 256 = X % 2 ^ 8 by omega, pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul]; rfl
theorem dotM (k) : ∑ b ∈ range 64, ∑ w ∈ range 256, P.N.M u a t (w + 256 * b) * P.N.cd (W (w + 256 * k)) b = ∑ i ∈ range 64, P.N.lag u i * ∑ j ∈ range 3, [a, a ^ 2, 1].getD j 0 * mle (t.take 8) fun r => P.N.bl W j (256 * i + r) k := by
  refine Eq.trans (sum_congr rfl fun b _ => sum_congr rfl fun w m => ?_) ((sum_split 256 64 fun y => P.N.M u a t y * P.N.z W k y).symm.trans ?_)
  · rw [Fr.z, h.sz.1, if_neg (by omega), (dm (mem_range.1 m) b).1, (dm (mem_range.1 m) b).2]
  unfold Fr.M Fr.bl dot; rw [show 256 * 64 = 16384 from rfl]; generalize range 16384 = s, range 64 = s', range 3 = s''
  simp only [mle_s', sum_mul, mul_sum, mul_assoc]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
theorem Mh_eq (l : t.length = P.N.nb + 8) : ∑ b ∈ range 64, ip (P.N.nb + 8) (P.Mh u a t b) (fun y => P.N.cd (W y) b) = ∑ k ∈ range 3, [a, a ^ 2, 1].getD k 0 * mle t (P.T0 W u k) := by
  have m3 := fun c => show P.fm W c (P.M3 u a t) = _ from (fm_lin ..).trans (sum_congr rfl fun i _ => congrArg _ ((fm_lin ..).trans (sum_congr rfl fun k _ => congrArg _ (fm_mle ..))))
  have e : ∀ b, ip (P.N.nb + 8) (P.Mh u a t b) (fun y => P.N.cd (W y) b) = ∑ k ∈ range (2 ^ P.N.nb), (if P.b0 ≤ k % 2 ^ P.s ∧ k % 2 ^ P.s < P.b1 then 0 else eqT (t.drop 8) k) * ∑ w ∈ range 256, P.N.M u a t (w + 256 * b) * P.N.cd (W (w + 256 * k)) b +
      ∑ c ∈ range (2 ^ (P.N.nb - P.s)), eqT (t.drop (8 + P.s)) c * ip (8 + P.s) (P.M3 u a t b) fun y => P.N.cd (W (y + 2 ^ (8 + P.s) * c)) b := fun b => by
    simp only [ip, Mh, add_mul, sum_add_distrib]; refine congrArg₂ _ ?_ ?_
    · rw [pow_add, mul_comm, sum_split]; refine sum_congr rfl fun k _ => (sum_congr rfl fun w m => ?_).trans (mul_sum ..).symm
      erw [(dm (mem_range.1 m) k).1, (dm (mem_range.1 m) k).2]; split; exacts [by rw [zero_mul, zero_mul], mul_assoc ..]
    · rw [show P.N.nb + 8 = 8 + P.s + (P.N.nb - P.s) by have := h.sz.2; omega, pow_add 2 (8 + P.s), sum_split]; refine sum_congr rfl fun k _ => (sum_congr rfl fun w m => ?_).trans (mul_sum ..).symm
      rw [(dm (mem_range.1 m) k).1, (dm (mem_range.1 m) k).2, mul_assoc]
  simp only [e, sum_add_distrib]; rw [sum_comm, sum_comm (s := range 64)]
  simp only [← mul_sum, dotM h, T0_mle h l]; simp only [fm] at m3; simp only [m3, fm]
  generalize (fun c k i => mle (t.take (8 + P.s)) fun x => ∑ b ∈ range 64, ip (8 + P.s) (P.M2 k i x b) fun y => P.N.cd (W (y + 2 ^ (8 + P.s) * c)) b) = Z
  simp only [mul_add, sum_add_distrib, mul_sum]; refine congrArg₂ _ ?_ ?_
  · rw [sum_comm, sum_comm (s := range 3)]; exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring)
  · rw [sum_comm, sum_comm (s := range 3)]; exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
theorem lin (l : t.length = P.N.nb + 8) : ip (P.N.nb + 8) (P.N.Ag μ a t) W + ∑ b ∈ range 64, ip (P.N.nb + 8) (P.Mh u a t b) (fun y => P.N.cd (W y) b) = mle t (P.ta W μ u 6) + ∑ i ∈ range 6, a ^ Fr.ex i * mle t (P.ta W μ u i) +
    a ^ 5 * mle t (fun X => P.N.gl W 3 (X / 2 ^ 6)) + a ^ 8 * mle (t.take 3) (fun j => W (168 + j)) := by
  have e := Fr.lin (W := W) h.n.nb.2 (show 8 ≤ t.length by omega) μ u a; rw [Fr.M_eq (by omega), h.sz.1] at e; unfold Fr.tc at e
  rw [Mh_eq h l]
  simp only [sum_range_succ, sum_range_zero, ta, Fr.tb, mle_a, Fr.ex, List.getD_cons_succ, List.getD_cons_zero, mul_zero, zero_add] at e ⊢; linear_combination e
variable (hW : ∀ y, W y = ∑ b ∈ range 64, P.N.be b * P.N.cd (W y) b)
include hW
theorem ring_safe {w} (wl : w.1.length = P.N.nb + 8) (x3 : let v := w.1.drop P.N.nb ++ w.1.take P.N.nb; w.2.1 ≠ w.1.prod * ip (P.N.nb + 8) (P.N.Ag μ a t) W + ∑ b ∈ range 64, mle v (P.Mh u a t b) * mle v fun y => P.N.cd (W y) b) :
    Safe δ (fun o => o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.ring dE μ u a t w) := fun s => by
  have vl : (w.1.drop P.N.nb ++ w.1.take P.N.nb).length = P.N.nb + 8 := by simp [wl]; omega
  dsimp only at x3 ⊢; generalize w.1.drop P.N.nb ++ w.1.take P.N.nb = v at *
  have fr : ∀ j, ∑ b ∈ range 64, P.N.be b * (mle v fun y => P.N.cd (W y) b) ^ 2 ^ j = ∑ Y ∈ range (2 ^ (P.N.nb + 8)), eqT v Y ^ 2 ^ j * W Y := fun j => by
    simp only [mle_eq, vl, ip]; generalize range 64 = s, range (2 ^ (P.N.nb + 8)) = s' at hW ⊢
    simp only [fr_sum, mul_pow, (h.n.cd _ _).pow, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    have := hW Y; generalize P.N.cd (W Y) = c at this ⊢; rw [this, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine safe_chal h.n.c2 _ (ring_pr (w.2.1 + ∑ b ∈ range 64, mle v (P.Mh u a t b) * dE s b - w.1.prod * ip (P.N.nb + 8) (P.N.Ag μ a t) W) (D := fun j => ∑ b ∈ range 64, P.N.be b * (dE s b - mle v fun y => P.N.cd (W y) b) ^ 2 ^ j) ?_) fun g z e => z ?_
  · by_cases e : ∃ b < 64, dE s b - mle v (fun y => P.N.cd (W y) b) ≠ 0
    · exact .inr (moore64 h.n.be e)
    push Not at e; refine .inl fun z => x3 ?_
    rw [sum_congr rfl fun b m => by rw [sub_eq_zero.1 (e b (mem_range.1 m))]] at z
    generalize ∑ b ∈ range 64, mle v (P.Mh u a t b) * mle v (fun y => P.N.cd (W y) b) = k at z ⊢; linear_combination z - k * two0 (K := K)
  · have := Fr.ip_ring (N := P.N) (W := W) w.1.prod 0 (P.N.Ag μ a t) (eqT v) fun j => if j < 32 then g.1 else g.2
    simp only [ite_self, add_zero, show P.N.st W 0 = 0 by simp [Fr.st, ip]] at this; dsimp only at e; rw [this] at e
    simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, fr]; linear_combination e
theorem mid_safe {c} (tl : t.length = P.N.nb + 8) (x2 : c ≠ F2 μ (fun i => mle t (P.ta W μ u i)) ∨ mle t (fun X => P.N.gl W 3 (X / 2 ^ 6)) ≠ 0 ∨ mle t (fun X => W (168 + X % 2 ^ 3) + x (X % 2 ^ 3)) ≠ 0) :
    Safe δ (fun o => o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.mid dE x μ u t c) := fun v => by
  refine safe_chal (Fr.dr h.n (a := (8 : ℕ)) (by norm_num)) _ ?_ fun a z => (sr_safe dE (Fr.dr h.n (a := 2) (by norm_num)) (range 64) 0 0 (P.N.nb + 8) (fun b J => P.Mh u a t b (J / 2 ^ P.N.nb + 256 * (J % 2 ^ P.N.nb)))
    (fun b J => (fun y => P.N.cd (W y) b) (J / 2 ^ P.N.nb + 256 * (J % 2 ^ P.N.nb))) (ip (P.N.nb + 8) (P.N.Ag μ a t) W) _ _ z).bind fun w y => ring_safe dE h hW y.1 ?_; swap
  · have i0 : ∀ f g : ℕ → K, ip 0 (folds w.1 f) (folds w.1 g) = mle w.1 f * mle w.1 g := fun f g => by simp [ip, mle]
    have := y.2; rw [pdot_zero, zero_add, sum_congr rfl fun b _ => by rw [i0, mle_rot y.1, mle_rot y.1 fun y => P.N.cd (W y) b]] at this; exact this
  simp only [pdot_zero, zero_add, fun a b => ip_rot P.N.nb (P.Mh u a t b) fun y => P.N.cd (W y) b, lin h tl]
  rw [mle_lo t (by omega) fun j => W (168 + j) + x j, mle_a] at x2; simp only [F2] at x2
  generalize mle (t.take 3) x = x0, mle (t.take 3) (fun j => W (168 + j)) = w0, mle t (P.ta W μ u 6) = C, mle t (fun X => P.N.gl W 3 (X / 2 ^ 6)) = L at x2 ⊢
  let d := fun i => dE v i - mle t (P.ta W μ u i)
  refine le_trans (pr_mono fun a e => ?_) (pow_pr 8 ([c + ∑ l ∈ range 3, μ ^ l * dE v (2 * l) * dE v (2 * l + 1) - C, d 0, d 1, d 2, d 3, -L, d 4, d 5, x0 - w0].getD · 0) ?_)
  · simp only [sum_range_succ, sum_range_zero, Fr.ex, List.getD_cons_succ, List.getD_cons_zero, d] at e ⊢; linear_combination e
  by_contra g; push Not at g
  have gd : ∀ i < 6, dE v i = mle t (P.ta W μ u i) := fun i l => sub_eq_zero.1 (by have := g (Fr.ex i) (by interval_cases i <;> decide); interval_cases i <;> exact this)
  refine x2.elim (fun y => y ?_) fun y => y.elim (· (neg_eq_zero.1 (g 5 (by omega)))) fun y => y (sub_eq_zero.1 (g 8 (by omega)) ▸ CharTwo.add_self_eq_zero _)
  have g0 := sub_eq_zero.1 (g 0 (by omega))
  rw [sum_congr rfl fun k m => by have := mem_range.1 m; rw [gd _ (by omega), gd _ (by omega)]] at g0
  generalize (∑ l ∈ range 3, _ : K) = y at g0 ⊢; linear_combination g0 - y * two0 (K := K)
omit hW
theorem E_om (r : List K) {i} (hi : i < 64) : mle (P.N.r6 ++ r) (fun X => F2 μ (P.ta W μ (P.N.om i) · X)) = ∑ l ∈ range 3, μ ^ l * mle r (P.et W i l) := by
  have T : ∀ k X, P.T0 W (P.N.om i) k X = P.bl W k (256 * i + X % 2 ^ 8) (X / 2 ^ 8) := fun k X => by
    rw [T0, sum_congr rfl fun j m => by rw [Fr.lag_om h.n hi (mem_range.1 m)]]; simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hi, if_true]
  rw [OracleLayers.mle_app, ← mle_s, h.n.r6.1]; refine congrArg _ (funext fun y => Eq.symm ?_)
  have := mle_mid P.N.r6 h.n.r6.1.ge fun k _ => P.N.o k * P.N.gl W (16 + k) y * P.N.gl W (24 + k) y + if k = 0 then P.N.o 0 * P.N.gl W 8 y else 0
  rw [List.take_of_length_le (by simp [h.n.r6.1]), sum_congr rfl (g := fun k => P.N.gl W (16 + k) y * P.N.gl W (24 + k) y + if k = 0 then P.N.gl W 8 y else 0) fun k m => by
    have := h.n.r6.2.1 k (mem_range.1 m); rw [mle_c]; unfold Fr.o; split
    · next q => subst q; field_simp
    · field_simp; ring, sum_add_distrib, sum_ite_eq', if_pos (by simp)] at this
  simp only [F2, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, et, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ← this]
  rw [← mle_c (P.N.gl W 0 y * P.N.gl W 1 y + P.N.gl W 2 y) P.N.r6, ← mle_m, ← mle_m, ← mle_m, ← mle_a, ← mle_a]
  refine mle_cg fun x m => ?_
  rw [h.n.r6.1] at m
  simp only [ta, Fr.tb, T, er, show (x + 2 ^ 6 * y) / 2 ^ 6 = y by omega, show (x + 2 ^ 6 * y) / 64 = y by omega, show (x + 2 ^ 6 * y) / 8 % 8 = x / 8 % 8 by omega]; ring
theorem da {n : ℕ} (l : n ≤ 2) : Draw δ ((n + 3 : ℕ) / Fintype.card K) P.N.ch := Fr.dr h.n (by exact_mod_cast (by omega : n + 3 ≤ 2 ^ 31))
include hW
theorem skip_safe {p} (y : ((∃ X < 2 ^ (P.N.nb + 8), P.N.gl W 3 (X / 2 ^ 6) ≠ 0) ∨ ∃ X < 2 ^ (P.N.nb + 8), W (168 + X % 2 ^ 3) + x (X % 2 ^ 3) ≠ 0) ∨
    ∃ i < 64, ∑ l ∈ range 3, (p ^ 2 ^ (P.N.nb + 2)) ^ l * mle (OracleLayers.kr p (P.N.nb + 2)) (P.et W i l) ≠ 0) :
    Safe δ (fun o => o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.skip dE x p) := fun R => by
  have ln : (P.N.r6 ++ OracleLayers.kr p (P.N.nb + 2)).length = P.N.nb + 8 := by rw [List.length_append, h.n.r6.1, OracleLayers.kr_len]; omega
  dsimp only; generalize p ^ 2 ^ (P.N.nb + 2) = μ at *; generalize OracleLayers.kr p (P.N.nb + 2) = r at *
  have nz := fun (f : ℕ → K) (z : ∃ X < 2 ^ (P.N.nb + 8), f X ≠ 0) u c (k : ∀ t c, t.length = P.N.nb + 8 → mle t f ≠ 0 → Safe δ (fun o => o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.mid dE x μ u t c)) =>
    (ea_nz dE (da h (n := 2) (by omega)) 1 (P.N.r6 ++ r) f c (by rwa [mul_one, ln])).bind fun y ⟨b, _, l, n⟩ => k y.1 y.2 (b.trans ln) (by rwa [mle, ← Nat.lt_one_iff.1 l])
  obtain (y | y) | ⟨i, hi, y⟩ := y
  · exact safe_chal0 h.n.e0 fun u => nz _ y u _ fun _ _ l n => mid_safe dE x h hW l (.inr (.inl n))
  · exact safe_chal0 h.n.e0 fun u => nz _ y u _ fun _ _ l n => mid_safe dE x h hW l (.inr (.inr n))
  refine safe_chal (Fr.dr h.n (a := (126 : ℕ)) (by norm_num)) _ ?_ fun u z => (ea_safe dE (da h (by omega)) (F2_fd μ) [] 0 _ (P.ta W μ u) _ z).bind fun y b => mid_safe dE x h hW (b.1.trans ln) (.inl fun e => b.2 (e.trans (zero_add _).symm))
  have s : Deg 64 P.N.s6 := by have := Deg.prod (range 64) (f := fun j u => u + P.N.om j) fun j _ => Deg.id.add (Deg.const _); rwa [card_range] at this
  have T : ∀ k X, Deg 63 (P.T0 W · k X) := fun k X => Deg.sum _ fun i m => (Fr.lag_deg i m).mulc _
  refine Deg.pr (Deg.sum _ fun j m => (((Deg.pow j).mul s).le (by have := mem_range.1 m; omega)).mulc _) ((Deg.const _).add (mle_deg _ fun X => ?_)) fun e => y ?_
  · simp only [F2, sum_range_succ, sum_range_zero, ta, Fr.tb]
    exact ((((Deg.const _).add (((T 0 X).cmul _).mul (T 1 X))).add (Deg.const _)).add (Deg.const _)).add ((((T 2 X).le (by norm_num)).add (Deg.const _)).add (Deg.const _))
  · have := congrFun e (P.N.om i)
    simp only [show P.N.s6 (P.N.om i) = 0 from prod_eq_zero (mem_range.2 hi) (CharTwo.add_self_eq_zero _), mul_zero, zero_mul, sum_const_zero, zero_add, List.append_nil, E_om h r hi] at this
    exact this.symm
/-- THE FRONT WITH A REGION -/
theorem frontR_safe (n : ¬ P.Rel x W) : Safe δ (fun o => o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.frontR dE x) := by
  by_cases b : (∃ X < 2 ^ (P.N.nb + 8), P.N.gl W 3 (X / 2 ^ 6) ≠ 0) ∨ ∃ X < 2 ^ (P.N.nb + 8), W (168 + X % 2 ^ 3) + x (X % 2 ^ 3) ≠ 0
  · exact safe_chal0 h.n.e0 fun _ => skip_safe dE x h hW (.inl b)
  obtain ⟨i, hi, z⟩ : ∃ i < 64, ∃ j < 3, ∃ y < 2 ^ (P.N.nb + 2), P.et W i j y ≠ 0 := by
    by_contra z; push Not at z b
    have bt : ∀ k < 3, ∀ r b, Bit (P.bl W k r b) := fun k l r b => Bit.add (by split; exacts [.inl rfl, Fr.bl_bit h.n ..]) (Bit.sum _ fun _ _ => Bit.sum _ fun _ _ => (h.mb k l ..).mul (h.n.cd ..))
    refine n ⟨fun b l r m => ?_, fun r m => ⟨CharTwo.add_eq_zero.1 (z 0 (by omega) 1 (by omega) r m), ?_, CharTwo.add_eq_zero.1 (z 0 (by omega) 2 (by omega) r m)⟩, fun j m => ?_⟩
    · have := h.n.r6.2.2 _ (fun _ => ((bt 0 (by omega) ..).mul (bt 1 (by omega) ..)).add (bt 2 (by omega) ..)) (z (r / 256) (by omega) 0 (by omega) (r % 256 / 64 + 4 * b) (by rw [pow_add]; omega)) (r % 64) (by omega)
      rw [show 256 * (r / 256) + (r % 64 + 2 ^ 6 * (r % 256 / 64 + 4 * b)) % 2 ^ 8 = r by omega, show (r % 64 + 2 ^ 6 * (r % 256 / 64 + 4 * b)) / 2 ^ 8 = b by omega] at this
      exact CharTwo.add_eq_zero.1 this
    · have := b.1 (64 * r) (by rw [pow_add] at m ⊢; omega); rwa [show 64 * r / 2 ^ 6 = r by omega] at this
    · have := b.2 j (by have := Nat.two_pow_pos P.N.nb; rw [pow_add]; omega); rw [show j % 2 ^ 3 = j by omega] at this; exact CharTwo.add_eq_zero.1 this
  have kb : ∀ n ≤ 29, Draw δ ((2 ^ n * 3 : ℕ) / Fintype.card K) P.N.ch := fun n l => Fr.dr h.n (by have := Nat.pow_le_pow_right two_pos l; exact_mod_cast (by omega : 2 ^ n * 3 ≤ 2 ^ 31))
  exact safe_chal (kb _ (by have := h.n.nb.1; omega)) _ (OracleLayers.kron z) fun p z => skip_safe dE x h hW (.inr ⟨i, hi, z⟩)
#print axioms frontR_safe
end Fx
end RecursiveVerifier
