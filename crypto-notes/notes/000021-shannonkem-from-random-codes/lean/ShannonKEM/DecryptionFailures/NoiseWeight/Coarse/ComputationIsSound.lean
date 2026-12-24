import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.PackedIntervals
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.EveryKey
/-! This file proves that the computation on packed integers that bounds the distribution of the
noise weight is sound. The main result, `spans`, assumes that the check `Packed.span` succeeds, and
applies to any secret vectors of a key that have the given length and weight and pass an overlap
test whose bounds the check covers. For each triple `(lo, hi, B)` in the checked list, it shows that
a uniform sender's vector of weight `t` gives a noise weight from `lo` to `hi` with probability at
most `B / 2 ^ s`. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Packed Counting Basic Scheme
variable {k : Packed} {J : V} {ix jj : ℕ → ℕ} {a e o d Q H α t : ℕ} {fin : V → Bool}
/-- If `each` succeeds, every interval has passed the test for some column. -/
theorem each_ok {f : ℕ → ℕ × ℕ × ℕ → Bool} : ∀ (As : List (ℕ × ℕ × ℕ)) (i : ℕ), Packed.each As f i = true → ∀ p ∈ As, ∃ c, c < i + As.length ∧ f c p = true
  | q :: As, i, h, p, hp => by
    have h : (f i q && Packed.each As f (i + 1)) = true := h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨i, by rw [List.length_cons]; omega, h.1⟩
    · obtain ⟨c, x, y⟩ := each_ok As _ h.2 p hp; exact ⟨c, by rw [List.length_cons]; omega, y⟩
/-- If the packed run succeeds, every column satisfies the remaining conditions `Chain`, with a
final bound that the last test accepts. While `H` or more steps are left, a constant serves as the
bound inside the zone. -/
theorem run_ok' (hs : k.s < k.b) (hi : ∀ u x, Has k.b u x → Has k.b (k.idx u) fun i => ix i * x i) (hx : ∀ c, c < k.m → ∀ v, v ≤ k.l → ix (k.m * v + c) ≤ v)
    (hJ : Has k.b J jj) (hj : ∀ c, c < k.m → ∀ v, v ≤ k.l → v * 2 ^ (k.c - 2) ≤ jj (k.m * v + c)) (h1 : t ≤ k.l * a + e) (h2 : 2 * t * (k.l * o) ≤ (H + 2) * (k.l * a + e + 1 - t)) (hd : 2 * d + H ≤ 2 * o ∧ 4 * o ≤ k.l * o + 2 * d) :
    ∀ j T P X W L p w s, T + j = t → Has k.b P p → Has k.b W w → Has k.b L s →
    (H ≤ j → ∀ i, s i = 0 ∧ (i < k.m * (k.l + 1) → w i = 2 * (2 ^ (k.s + 1) - 1))) → k.run' J a e o d Q H α fin j T P (k.cut (k.s + 1) X) W L = true →
    ∃ Y, fin Y = true ∧ ∀ c, c < k.m → Chain k.l a e o d Q (dig k.b Y.x c) j T (column k p c) (column k (dig k.b (k.cut (k.s + 1) X).x) c) (column k w c) (s c)
  | 0, T, P, X, W, L, p, w, s, q, _, hW, hL, _, h => by
    replace h : k.zone' J o d Q α T 0 (k.l * a + e + 1 - T) (k.cut (k.s + 1) X) W L (fun W _ => fin W) = true := h
    obtain ⟨Y, Y', y, z⟩ := zone_ok' (by omega) hi hx hJ hj (.cut (by omega) _ X) (by omega) hW hL (Nat.one_mul _).symm (by omega) h
    exact ⟨_, y, fun c hc => ⟨_, _, z c hc, le_of_eq (by rw [column, Nat.mul_zero, Nat.zero_add])⟩⟩
  | j + 1, T, P, X, W, L, p, w, s, q, hP, hW, hL, hw, h => by
    have hb : 0 < k.b := by omega
    have hF := Has.cut hb (k.s + 1) X
    replace h : (cond (j.blt H) (k.zone' J o d Q α T (j + 1) ((j + 2) * (k.l * a + e + 1 - T)) (k.cut (k.s + 1) X) W L fun W L => k.out' J a e T P (k.cut (k.s + 1) X) fun F' => k.run' J a e o d Q H α fin j (T + 1) (k.cut (k.s + 1) X) F' W L)
      (k.out' J a e T P (k.cut (k.s + 1) X) fun F' => k.run' J a e o d Q H α fin j (T + 1) (k.cut (k.s + 1) X) F' W L)) = true := by simpa only [Packed.run', force_eq] using h
    by_cases b : j < H
    · rw [Nat.blt_eq.mpr b, Bool.cond_true] at h
      obtain ⟨Y, Y', y, z⟩ := zone_ok' hb hi hx hJ hj hF (by omega) hW hL rfl (by omega) h
      obtain ⟨X', y, z'⟩ := out_ok' hb hi hx hJ hj hF (by omega) hP y
      obtain ⟨Z, y, z''⟩ := run_ok' hs hi hx hJ hj h1 h2 hd j _ _ _ _ _ _ _ _ (by omega) hF (.cut hb _ Y) (.cut hb _ Y') (by omega) y
      exact ⟨Z, y, fun c hc => ⟨_, _, _, z c hc, z' c hc, z'' c hc⟩⟩
    · rw [Bool.eq_false_iff.2 fun x => b (Nat.blt_eq.mp x), Bool.cond_false] at h
      obtain ⟨X', y, z'⟩ := out_ok' hb hi hx hJ hj hF (by omega) hP h
      obtain ⟨Z, y, z''⟩ := run_ok' hs hi hx hJ hj h1 h2 hd j _ _ _ _ _ _ _ _ (by omega) hF hW hL (fun _ => hw (by omega)) y
      have hf := hF (show 2 ^ (k.s + 1) - 1 < _ by have := Nat.pow_le_pow_right (n := 2) (by decide) (show k.s + 1 ≤ k.b from hs); have := Nat.two_pow_pos k.b; omega)
      refine ⟨Z, y, fun c hc => ⟨_, _, _, ?_, z' c hc, z'' c hc⟩⟩
      have u (v) (g : v ≤ k.l) : column k w c v = 2 * (2 ^ (k.s + 1) - 1 : ℕ) := by rw [column, (hw (by omega) _).2 (at_lt hc (Nat.lt_succ_of_le g)), Rat.natCast_mul]; rfl
      have c0 := Rat.natCast_nonneg (a := 2 ^ (k.s + 1) - 1)
      refine ⟨fun _ => 2 * (2 ^ (k.s + 1) - 1 : ℕ), fun _ => 0, fun _ => 0, 0, 0, 0, ?_, fun v g => ?_, fun v g => ?_, fun v g => ?_⟩
      · rw [(hw (by omega) c).1, Rat.natCast_ofNat]; simp only [Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.le_refl, and_self]
      · rw [u _ g, u _ (by omega), u _ (by omega)]; keep; lin
      · rw [u _ g, u _ (by omega)]; keep; lin
      · have x1 := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.mul_le_mul_right (k.l * o) (show 2 * T ≤ 2 * t by omega)) (Nat.le_trans h2 (Nat.mul_le_mul (show H + 2 ≤ j + 1 + 1 by omega) (show _ ≤ k.l * a + e + 1 - T by omega))))) c0
        have x2 := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (show _ ≤ 2 ^ (k.s + 1) - 1 from (hf (k.m * v + c)).2)) (Rat.natCast_nonneg (a := (j + 1 + 1) * (k.l * a + e + 1 - T)))
        rw [u _ g, column]
        generalize ((2 ^ (k.s + 1) - 1 : ℕ) : ℚ) = s at *
        simp only [Rat.natCast_add, Rat.natCast_mul, Nat.cast_sub (show T ≤ k.l * a + e + 1 by omega), Rat.natCast_ofNat] at x1 x2 ⊢
        generalize ((j : ℚ) + 1 + 1) * _ = y at *
        keep c0 x1 x2; lin
/-- The coarse computation is sound. If `span` succeeds, each listed bound on the probability of an
interval of noise weights holds for every key within the limits `C`. -/
theorem spans {C : OverlapBounds} {s : ℕ} {As} (hC : C.B2 ≤ o ∧ C.B3 ≤ d ∧ C.B1 ≤ k.l * o + (k.l * a + e) + k.l * (o + a) + Q) (h : k.span a e o d t Q H α s As = true)
    (κ : Type) [Fintype κ] (hκ : Nat.card κ = k.l * o + (k.l * a + e)) (u : Table (Fin k.l) κ) (hu : ∀ i, (cn fun x => u i x = 1) = o + a) (ok : Passes C u) (p) (hp : p ∈ As) :
    (Pr fun f : OfWeight κ t => p.1 ≤ noiseWeight u f.1 ∧ noiseWeight u f.1 ≤ p.2.1) * 2 ^ s ≤ p.2.2 := by
  simp only [Packed.span, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨s1, s2, s3, s4, s5⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hb : 0 < k.b := by omega
  obtain ⟨ix, hi⟩ := index hb
  have hU := Has.cut hb 1 k.U
  have one (i) (q : i < k.m * (k.l + 1)) : dig k.b (k.cut 1 k.U).x i = 1 := by
    rw [Packed.cut, dig_and, dig_U hb, dig_low hb (Nat.one_lt_two_pow (Nat.ne_of_gt hb))]; simp [q]
  replace h1 := ((hi _ _ hU).shr k.m).le hb ((hi _ _ hU).add hU) h1
  replace h2 := (hi _ _ hU).le hb (((hi _ _ hU).shr k.m).shl k.m) h2
  replace h3 := ((hi _ _ hU).add hU).le hb (((hi _ _ hU).shr k.m).add (.pad hb)) h3
  obtain ⟨Y, y, z⟩ := run_ok' s4 hi (fun c hc v => by
    induction v with
    | zero => intro _; have := h2 (k.m * 0 + c); rwa [ite_eq_left (by omega), one _ (at_lt hc (by omega)), Nat.mul_one] at this
    | succ v ih => intro q; have := h1 (k.m * v + c); rw [← at_succ, one _ (at_lt hc (by omega)), one _ (at_lt hc (by omega))] at this; have := ih (by omega); omega)
    ((hi _ _ hU).mul _) (fun c hc v q => by
      rw [Nat.mul_comm v]; refine Nat.mul_le_mul_left _ ?_
      induction v with
      | zero => exact Nat.zero_le _
      | succ v ih => have := h3 (k.m * v + c); have := one _ (at_lt hc (Nat.lt_succ_of_lt q)); have := ih (by omega); have := pd_zero hc q; rw [at_succ]; omega)
    (by omega) s2 s5 t 0 _ _ _ _ _ _ _ (Nat.zero_add _) .nil (Has.mul (u := ⟨k.low (k.s + 1), 2 ^ (k.s + 1) - 1⟩) (x := fun i => if i < k.m * (k.l + 1) then 2 ^ (k.s + 1) - 1 else 0)
      (fun q i => ⟨dig_low hb q i, by dsimp only; split; exact Nat.le_refl _; exact Nat.zero_le _⟩) 2) .nil (fun _ i => ⟨rfl, fun q => by rw [ite_eq_left q]⟩) h4
  obtain ⟨c, hc, y⟩ := each_ok As 0 y p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, ShannonKEM.Tables.Metrics.chF_eq] at y
  replace hc : c < k.m := by omega
  have x := Rat.mul_le_mul_of_nonneg_right (chained _ _ _ _ _ _ _ C _ _ _ _ _ hC.1 hC.2.1 hC.2.2 s1 (z c hc) κ hκ u hu ok) (Rat.natCast_nonneg (a := 2 ^ s))
  rw [← Rat.natCast_mul, ← Rat.natCast_mul] at x
  replace x := x.trans (Rat.natCast_le_natCast.2 y.2)
  have p0 := ch_pos (Nat.card κ) t (by omega)
  rw [Rat.natCast_mul, Rat.natCast_mul, ← hκ] at x
  refine Rat.le_of_mul_le_mul_right (Rat.le_trans (Rat.le_trans (le_of_eq ?_) (Rat.mul_le_mul_of_nonneg_right (Finset.sum_le_sum (f := fun f : OfWeight κ t => ind (p.1 ≤ noiseWeight u f.1 ∧ noiseWeight u f.1 ≤ p.2.1) * (2 ^ k.s : ℕ)) fun f _ => ?_)
    Rat.natCast_nonneg)) x) (Rat.mul_pos p0 (Rat.natCast_pos.2 (Nat.two_pow_pos _)))
  · rw [Pr, avg_def, card_ch, ← Finset.sum_mul]
    push_cast
    field_simp
  · by_cases q : p.1 ≤ noiseWeight u f.1 ∧ noiseWeight u f.1 ≤ p.2.1
    · have := ReedSolomon.every_ok y.1 (noiseWeight u f.1 - p.1) (by omega)
      rw [Nat.add_sub_cancel' q.1, Nat.ble_eq] at this
      rw [ind_pos q, Rat.one_mul, column]; exact Rat.natCast_le_natCast.2 this
    · rw [ind_neg q, Rat.zero_mul]; exact Rat.natCast_nonneg
end ShannonKEM.NoiseLaw
