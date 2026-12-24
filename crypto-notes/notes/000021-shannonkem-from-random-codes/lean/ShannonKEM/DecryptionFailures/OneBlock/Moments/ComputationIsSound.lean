import ShannonKEM.DecryptionFailures.OneBlock.Moments.FirstAndSecond
/-! This file proves that the programs that compute moment bounds for one inner block are sound:
whenever their checks pass, the tables that they hand to the rest of the computation are valid upper
bounds. The main result `feeds` shows this for `lines`, which bounds the distribution of the clipped
noise weight and the first and second moments that count the wrong candidates near the received
strings. The theorem `diagonal` shows it for `diag`, which bounds the expected number of wrong
candidates whose distance is below the noise weight plus a given offset. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon NoiseLaw NoiseLaw.Packed ShannonKEM.Tables ShannonKEM.Tables.Metrics
variable {α : Type} {B G b H l s b0 n : ℕ} {z : List ℕ} {ψ : ℕ → ℚ} {X Y : Src} {o : Hint} {v : Win}
attribute [local irreducible] avg K
/-- If the given tables are upper bounds, `each` passes valid lines on. -/
theorem each_ok {f : ℕ → ℕ} {a p q : ℕ → NoiseLaw.V} : ∀ n d k, v.d1 + 1 = d + n → each o v f a p q n d k = true → ∃ X, k X = true ∧
    ∀ {Ω : Type} {h u : ℕ} (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b), (∀ i, d ≤ i → i ≤ v.d1 → Line.Ok l w σ v i ⟨f i, 0, a i, ⟨0, 0⟩, false⟩ ∧ (o.t0 ≤ i → i < o.t1 →
      Up v.B (p i) (o.t1 + 1) (fun y => m2 l w σ i y i * 2 ^ v.S) ∧ Up v.B (q i) (o.t1 + 1) fun y => m2 l w σ i y (i + 1) * 2 ^ v.S)) → Lines l w σ v d X
  | 0, d, k, e, r => ⟨[], r, fun _ _ _ => Nat.le_of_eq e⟩
  | n + 1, d, k, e, r => by
    simp only [each, NoiseLaw.force_eq, fv_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at r
    split at r
    · next t =>
      rw [Bool.and_eq_true, Nat.blt_eq] at r
      obtain ⟨X, x, y⟩ := each_ok n (d + 1) _ (by omega) (by simpa only [each, NoiseLaw.force_eq, fv_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using r.2)
      refine ⟨_, x, fun w σ c => ⟨?_, y w σ fun i j => c i (by omega)⟩⟩
      obtain ⟨⟨c1, A, -, c2, -, c3, -⟩, c4⟩ := c d (Nat.le_refl _) (by omega)
      obtain ⟨⟨P, p1, p2⟩, R, r1, r2⟩ := c4 t.1 t.2
      refine ⟨c1, A, _, c2, p1.add r1, c3, fun _ _ _ => ⟨?_, fun y j => ?_⟩⟩ <;> rw [Rat.add_mul, Rat.natCast_add]
      · rw [(p1 (by omega) _).1, (r1 (by omega) _).1]; exact add_le_add (p2 _ (by omega)) (r2 _ (by omega))
      · exact add_le_add (p2 _ (by omega)) (r2 _ (by omega))
    · obtain ⟨X, x, y⟩ := each_ok n (d + 1) _ (by omega) (by simpa only [each, NoiseLaw.force_eq, fv_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using r)
      exact ⟨_, x, fun w σ c => ⟨(c d (Nat.le_refl _) (by omega)).1, y w σ fun i j => c i (by omega)⟩⟩
/-- What the check `fits` establishes. -/
theorem fits_ok (q : fits G b H l s z b0 = true) : (z.length = l + 1 ∧ 3 ≤ G ∧ H ≤ 3 * b) ∧ Good (noise b0 l s z) G l (fun v => (z.getD v 0 : ℕ) / (2 ^ s : ℕ)) ∧ Good (coin b0 l) G l (bin l) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at q
  exact ⟨q.1.1, ⟨q.1.2, rfl, rfl⟩, q.2, rfl, funext fun x => by simp only [coin, chF_eq, bin]⟩
/-- **The table of moments is sound:** `lines` passes on valid lines, for all noise that obeys the
bounds `z`. -/
theorem feeds (G b h u l s : ℕ) (z : List ℕ) (v : Win) (o : Hint) : Feeds G b h u l s (pts 0 z) v (lines G b h u l s z v o) := fun k r => by
  rw [lines, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨c, q⟩, r⟩ := r
  obtain ⟨c, hX, hY⟩ := fits_ok c
  obtain ⟨f, A0, p0, e0⟩ := first_ok (α := Bool) (b := b) (H := h + u) hX hY (Nat.zero_le G) q
  obtain ⟨_, A1, p1, e1⟩ := first_ok (α := Bool) (b := b) (H := h + u) hX hY (show 1 ≤ G by omega) q
  obtain ⟨_, A2, p2, e2⟩ := first_ok (α := Bool) (b := b) (H := h + u) hX hY (show 2 ≤ G by omega) q
  have one {Ω : Type} [Fintype Ω] [Nonempty Ω] {w : Ω → ℕ} {σ : Fin G → Num h u → Symbol b} (P : WeightBounds w l s (pts 0 z)) (i) (x : v.d0 ≤ i) (y : i ≤ v.d1) {a}
      (j : Up v.B a (v.d1 + 1) fun y => (avg fun ξ : Cols Ω G b l => ind (v.cl (wt l w ξ) = i) * (cn (Near l w σ ξ y) : ℕ)) * 2 ^ v.S) : Line.Ok l w σ v i ⟨f i * 2 ^ (v.S - o.r), 0, a, ⟨0, 0⟩, false⟩ := by
    refine ⟨?_, j.imp fun A j => ⟨_, j.1, Has.nil, fun y t => j.2 y (by omega), nofun⟩⟩
    have t := alone (point P c.1) (fun _ : Fin G => (0 : Symbol b)) (χ := fun d _ => ind (v.cl d = i)) (fun _ _ => ind_nonneg _) ((cn_congr fun _ => eq_self_iff_true _).trans cn_true)
    simp only [Nat.sub_self, K, I, Nat.zero_add, Nat.add_zero] at t
    rw [Rat.natCast_mul, cast2, show (2 : ℚ) ^ v.S = 2 ^ o.r * 2 ^ (v.S - o.r) by rw [← pow_add, Nat.add_sub_cancel' (by omega)], ← Rat.mul_assoc, Rat.mul_comm (Pr _)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (mul_le_mul_of_nonneg_left t (two0 _)) (p0 i x y).1) (two0 _)
  rw [e0, e1] at r
  dsimp only at r
  rw [Bool.cond_eq_ite] at r
  split at r
  · next t =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at t
    obtain ⟨P, p, e⟩ := second_ok (α := Bool) (B := v.B) (b := b) (H := h + u) hX hY ⟨by omega, t.2⟩ (by omega) (v.S - (3 * o.r + o.r1 + o.r2 + o.r3)) ⟨t.1.1.2, t.1.2⟩
    rw [Nat.add_sub_cancel' t.1.1.1.2] at p
    rw [e] at r
    refine (each_ok (G := G) (b := b) (l := l) _ _ _ (by omega) r).imp fun X x => ⟨x.1, fun Ω _ _ w σ S m => x.2 w σ fun i d0 d1 => ⟨one S i d0 d1 (((p0 i d0 d1).2.add (p1 i d0 d1).2).mono fun y _ => ?_), fun d0 d1 => ?_⟩⟩
    · simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Rat.zero_add, Rat.add_mul] using Rat.mul_le_mul_of_nonneg_right (first_le m (point S c.1) t.1.1.1.1 (by omega) (v.cl · = i) fun _ => y) (two0 v.S)
    · have j (y y') := Rat.mul_le_mul_of_nonneg_right (second_le m (point S c.1) t.1.1.1.1 c.2.1 i y y' (n := np b (h + u)) fun _ _ => rfl) (two0 v.S)
      exact ⟨(p 0 i (by decide) d0 d1).mono fun y _ => j y i, (p 1 i (by decide) d0 d1).mono fun y _ => j y _⟩
  · rw [Bool.and_eq_true, Nat.beq_eq, e2] at r
    refine (each_ok (G := G) (b := b) (l := l) _ _ _ (by omega) r.2).imp fun X x => ⟨x.1, fun Ω _ _ w σ S m => x.2 w σ fun i d0 d1 =>
      ⟨one S i d0 d1 ((((p0 i d0 d1).2.add (p1 i d0 d1).2).add (p2 i d0 d1).2).mono fun y _ => ?_), fun _ _ => by omega⟩⟩
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Rat.zero_add, Rat.add_mul] using Rat.mul_le_mul_of_nonneg_right (first_le m (point S c.1) c.2.2 (by omega) (v.cl · = i) fun _ => y) (two0 v.S)
/-- `across` bounds its part of the expected number of inner messages whose distance is below the
noise weight plus `j - G l`. -/
theorem across_ok (hX : Good X G l ψ) (hY : Good Y G l (bin l)) {z : ℕ} (hz : z ≤ 1 ∧ 1 ≤ G) (q : n < 2048) : ∃ u, Up B u (n + 1) (fun j => (Nat.choose G z : ℕ) * ((2 ^ (H - b * z) - 1 : ℕ) *
    K l ψ 0 z (G - z) 0 (G - z) 0 0 fun i y _ => ind True * ind (y < i + j - G * l)) * 2 ^ (G * X.s + G * l)) ∧ ∀ k : _ → α, across G b H X Y B n z k = k u := by
  have hn := Nat.sub_le G z
  have hl := hX.len hn
  obtain ⟨m, pm, e1⟩ := tb_ok (α := α) hX (show z ≤ G by omega) l (l + 1) (X.s * z)
  obtain ⟨g, pg, e2⟩ := tb_ok (α := α) hX hn 0 ((G - z) * l + 1) (X.s * (G - z))
  obtain ⟨β, pb, e3⟩ := below_ok (α := α) (B := B) (r := G * l) (N := n + 1) hn hY (by omega) (ways G b H z * m l)
  obtain ⟨A, a, p⟩ := (vec_ok (B := B) (n := (G - z) * l + 1) (g := fun i => g ((G - z) * l - i)) (by omega) fun i _ => pg _ (by omega) (· = (G - z) * l - i) (by omega)).conv
    (fun _ => Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (two0 _) (be_nn _))) pb
  refine ⟨_, Up.take ⟨_, a.shl (z * l), fun j t => ?_⟩, fun k => by rw [across, NoiseLaw.force_eq, hX.2.1, e1, e2, e3]⟩
  have w := pm l (by omega) (fun _ => True) fun s x _ => by have := Nat.mul_le_mul_right l hz.1; omega
  have e : z * l + (G - z) * l = G * l := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
  have n0 : 0 ≤ ∑ i ∈ Finset.range ((G - z) * l + 1), pt l ψ (G - z) ((G - z) * l - i) * sh (be l (G - z)) (z * l + i) j := Finset.sum_nonneg fun _ _ => Rat.mul_nonneg (pt_nn hX ..) (sh_nn be_nn ..)
  have k : (K l ψ 0 z (G - z) 0 (G - z) 0 0 fun i y _ => ind True * ind (y < i + j - G * l)) ≤ (I l ψ z fun _ => ind True) * (∑ i ∈ Finset.range ((G - z) * l + 1), pt l ψ (G - z) ((G - z) * l - i) * sh (be l (G - z)) (z * l + i) j) := by
    simp only [K, I, I_mul, ← I_mul', ← be_sh]
    refine mul_le_mul_of_nonneg_left (I_le hX.nn _ fun x _ => ?_) (ind_nonneg _)
    simp only [← I_mul, ← I_sum_range]
    refine I_le hY.nn _ fun y _ => Rat.le_trans (I_pt hX.nn _) ?_
    rw [← Finset.sum_flip]
    exact sum_range_le _ fun i _ => mul_le_mul_of_nonneg_left (ind_le (by omega)) (pt_nn hX ..)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k Rat.natCast_nonneg) Rat.natCast_nonneg) (two0 _)) (Rat.le_trans (le_of_eq ?_)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right w (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := ways G b H z)) (Rat.mul_nonneg (two0 (X.s * (G - z))) (two0 (G * l)))) n0)) ?_))
  · rw [show G * X.s = X.s * z + X.s * (G - z) by rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega), Nat.mul_comm]]
    simp only [ways, chF_eq, Rat.natCast_mul, pow_add]; grind
  · simp only [sh_add, Finset.mul_sum]
    split
    · rw [sum_range_congr (g := fun _ => 0) _ fun i _ => by rw [sh, ite_eq_left ‹_›]; grind, sum_range_const, Rat.mul_zero]; exact Rat.le_refl
    · exact Rat.le_trans (le_of_eq (sum_range_congr _ fun i _ => by rw [sh, ite_eq_right ‹_›, sh_mul, sh_mul, pt, Rat.natCast_mul]; grind)) (p _ (by omega))
/-- So `diag` passes on valid bounds on these expected numbers. -/
theorem diagonal (G b h l s : ℕ) (z : List ℕ) (B n b0 : ℕ) : Diag G b h 0 l s (pts 0 z) B (G * s + G * l) n (diag G b h l s z B n b0) := fun k r => by
  rw [diag, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨c, q⟩, r⟩ := r
  obtain ⟨c, hX, hY⟩ := fits_ok c
  obtain ⟨_, p0, e0⟩ := across_ok (α := Bool) (B := B) (b := b) (H := h) (z := 0) hX hY (by omega) q.2
  obtain ⟨_, p1, e1⟩ := across_ok (α := Bool) (B := B) (b := b) (H := h) (z := 1) hX hY (by omega) q.2
  obtain ⟨A, a, p⟩ := p0.add p1
  rw [e0, e1, fv_eq] at r
  refine ⟨_, A, r, a, fun Ω _ _ w σ S m j t => Rat.le_trans ?_ (p j (by omega))⟩
  have := Rat.mul_le_mul_of_nonneg_right (first_le m (point S c.1) q.1 (by omega) (fun _ => True) fun i => i + j - G * l) (two0 (G * s + G * l))
  rw [avg_congr fun _ => by rw [ind_pos trivial, Rat.one_mul]] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Rat.zero_add, Rat.add_mul] at this
  exact this
end ShannonKEM.Slots
