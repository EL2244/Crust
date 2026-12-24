import Acceptance.AcceptanceProofs.Back
/-! The rows of a read. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace ByteValidator
theorem gap_back {I G0 G1 : ℕ → F2} {t} {s1 s2 : F2} (l : t < 3) (e1 : s1 = b2 (t = 2)) (e2 : s2 = b2 (t = 1))
    (e : G1 = gapRow I (fun j => (G0 (1024 + max j 1) + tb 1 j : F2)) t) (lo : fld I (256 * t) 256 < fld (fun j => G0 (1024 + max j 1) + tb 1 j) 0 256)
    (hi : fld (fun j => G0 (1024 + max j 1) + tb 1 j) 0 256 < fld I (256 * (t + 1)) 256) : And8 G1 ∧ s1 * s2 = 0 ∧
    (∀ j < 256, I j = s1 * (I j + I (512 + j)) + (s2 * (I j + I (256 + j)) + (G1 j + (∑ i ∈ range j, G1 (1024 + i) + tb (2 ^ 256 - 1) j))) ∧
      I (256 + j) = s1 * (I (256 + j) + I (512 + (256 + j))) + (s2 * (I (256 + j) + I (256 + (256 + j))) + (G1 (768 + j) + ∑ i ∈ range j, G1 (1280 + i))) ∧
      G1 (512 + j) = ∑ i ∈ range j, G1 (1024 + i) + (G0 (1024 + max j 1) + tb 1 j) ∧
      G1 (256 + j) = ∑ i ∈ range j, G1 (1280 + i) + (G0 (1024 + max j 1) + tb (2 ^ 256 - 2) j)) ∧
    G1 767 = G1 1279 + (G0 1279 + tb 1 0) ∧ G0 1279 = G1 511 + G1 1535 := by
  obtain ⟨z, q⟩ : s1 * s2 = 0 ∧ ∀ n, I n = s1 * (I n + I (512 + n)) + (s2 * (I n + I (256 + n)) + I (256 * t + n)) := by
    have k : ∀ a b : F2, a = a + b + b := by decide
    interval_cases t <;> simp [e1, e2, b2, ← k]
  have t2 : ∀ j < 256, tb (2 ^ 256 - 2) j = tb 1 j + 1 := by decide +kernel
  have u : tb 1 255 = 0 ∧ tb 1 0 = 1 := by decide +kernel
  have n5 : G0 1279 = (fun j => G0 (1024 + max j 1) + tb 1 j) 255 := by simp only [u.1, add_zero]; rfl
  have n6 : ∀ j, G0 (1024 + max j 1) + tb 1 j = (fun j => G0 (1024 + max j 1) + tb 1 j) j := fun _ => rfl
  generalize (fun j => G0 (1024 + max j 1) + tb 1 j) = y at *
  rw [fld_ext (y' := fun j => I (256 * t + j)) (t := 0) fun j _ => by rw [zero_add], ← cy_lt, cy_succ] at lo
  rw [fld_ext (y := I) (y' := fun j => I (256 * t + (256 + j))) (t := 0) fun j _ => congrArg I (by omega), ← cy_lt, cy_succ] at hi
  have c1 := cy_sum (fun j => I (256 * t + j) + 1) y
  have c2 := cy_sum (y · + 1) fun j => I (256 * t + (256 + j))
  obtain ⟨g, a, b⟩ := and_row 256 (fun j => I (256 * t + j) + 1 + cyF (fun j => I (256 * t + j) + 1) y j) (fun j => y j + cyF (fun j => I (256 * t + j) + 1) y j)
    (fun j => y j + 1 + cyF (y · + 1) (fun j => I (256 * t + (256 + j))) j) (fun j => I (256 * t + (256 + j)) + cyF (y · + 1) (fun j => I (256 * t + (256 + j))) j) e
  clear e
  generalize cyF (fun j => I (256 * t + j) + 1) y = c, (cyF (y · + 1) fun j => I (256 * t + (256 + j))) = d at *
  have k : ∀ a b c : F2, a + 1 + b + (b + 1) = a ∧ a + b + b = a ∧ (b + c = 1 → a + b = c + (a + 1)) ∧ (b + c = 1 → a = a + 1 + b + c) := by decide
  refine ⟨g, z, fun j m => ?_, ?_, ?_⟩
  · rw [sum_congr rfl fun i n => (a i (by have := mem_range.1 n; omega) (by have := mem_range.1 n; omega)).2.2, c1,
      sum_congr rfl fun i n => (b i (by have := mem_range.1 n; omega)).2.2, c2, tb_ones m, t2 j m, (a j m (by omega)).1, (a j m (by omega)).2.1,
      (b j (by omega)).1, (b j (by omega)).2.1, (k _ _ 0).1, (k _ _ 0).2.1, ← add_assoc (G0 _), n6]
    exact ⟨q _, q _, add_comm .., add_comm ..⟩
  · rw [(a 255 (by omega) (by omega)).2.1, (a 255 (by omega) (by omega)).2.2, n5, u.2]; exact (k ..).2.2.1 lo
  · rw [(b 255 (by omega)).1, (b 255 (by omega)).2.2, n5]; exact (k ..).2.2.2 hi
theorem top_back {g G2 : ℕ → F2} {f β x} (e : G2 = topRow g f β x) (hf : fld g 1280 64 = f) (hβ : fld g 1344 64 = β) (lf : f < 1024) (lβ : β < 4096) (lx : x < 342) : And8 G2 ∧
    (∀ j < 64, G2 j = ∑ i ∈ range j, G2 (1024 + i) + (g (1280 + j) + tb (2 ^ 64 - 1) j) ∧ G2 (512 + j) = ∑ i ∈ range j, G2 (1024 + i) + g (1344 + j)) ∧
    (∀ j < 343, ∑ i ∈ range j, G2 (64 + i) = G2 (576 + j) ∧ G2 (1088 + j) = 0) ∧ G2 918 = G2 63 ∧
    ∀ y : ℕ → F2, ∑ i ∈ range 342, y i * G2 (64 + i) = if β ≤ f then y x else 0 := by
  have lt := cy_lt (fun j => g (1280 + j)) (fun j => g (1344 + j)) 63
  rw [fld_ext (y' := g) (t := 1280 + 0) fun j _ => by simp, fld_ext (s := 0) (y' := g) (t := 1344 + 0) fun j _ => by simp,
    fld_sub (s := 1280) (n := 64) 0 (by omega), fld_sub (s := 1344) (n := 64) 0 (by omega), hf, hβ] at lt
  have c1 := cy_sum (fun j => g (1280 + j) + 1) fun j => g (1344 + j)
  obtain ⟨z, a, b⟩ := and_row 64 (fun j => g (1280 + j) + 1 + cyF (fun j => g (1280 + j) + 1) (fun j => g (1344 + j)) j)
    (fun j => g (1344 + j) + cyF (fun j => g (1280 + j) + 1) (fun j => g (1344 + j)) j) (fun j => if j = x ∧ β ≤ f then 1 else 0)
    (fun j => ∑ i ∈ range j, if i = x ∧ β ≤ f then 1 else 0) (e.trans (congrArg (andRow 64 _ _ _) (funext (preB_eq fun i => if i = x ∧ β ≤ f then 1 else 0))))
  clear e
  generalize (cyF (fun j => g (1280 + j) + 1) fun j => g (1344 + j)) = c at *
  refine ⟨z, fun j m => ?_, fun j m => ⟨?_, ?_⟩, ?_, fun y => ?_⟩
  · rw [sum_congr rfl fun i n => (a i (by have := mem_range.1 n; omega) (by have := mem_range.1 n; omega)).2.2, c1, tb_ones m, (a j m (by omega)).1,
      (a j m (by omega)).2.1]
    exact ⟨add_comm .., add_comm ..⟩
  · rw [sum_congr rfl fun i n => (b i (by have := mem_range.1 n; omega)).1, (b j (by omega)).2.1]
  · rw [(b j (by omega)).2.2]; split
    exacts [mul_eq_zero_of_right _ (sum_eq_zero fun i n => if_neg (by have := mem_range.1 n; omega)), zero_mul _]
  · rw [(b 342 (by omega)).2.1, (a 63 (by omega) (by omega)).1, ← tb_fld (y := g) (by omega : 63 < 64), hf, tb, Nat.testBit_lt_two_pow (by omega),
      sum_eq_single_of_mem x (mem_range.2 lx) fun i _ n => if_neg fun q => n q.1]
    split
    · rw [(by decide : ∀ p : F2, p ≠ 1 → p = 0) (c 63) fun q => by have := lt.1 q; omega]; rfl
    · rw [lt.2 (by omega)]; rfl
  · rw [sum_congr rfl fun i n => by rw [(b i (by have := mem_range.1 n; omega)).1], sum_eq_single_of_mem x (mem_range.2 lx) fun i _ n => by
      rw [if_neg fun q => n q.1, mul_zero]]
    simp
theorem glue_fld {d : Str} {f β} (ld : d.length = 128) (lf : f < 1024) (lβ : β < 4096) {G : ℕ → F2} (e : ∀ n < 1600, G n = tb (glue0 d f β) n) :
    val d = fld G 0 1024 ∧ val ((H (two 12 0 (H (frame 10 f d)) [])).take 32) = fld G 1024 256 ∧ fld G 1280 64 = f ∧ fld G 1344 64 = β := by
  have := val_lt (d ++ (H (two 12 0 (H (frame 10 f d)) [])).take 32 ++ le 8 f ++ le 8 β)
  rw [p256, show 8 * List.length _ = 1344 + 64 by simp [ld]] at this
  obtain ⟨a, b⟩ := halves (y := G) (s := 0) (m := 1344) (n := 64) (by simp [ld]) ((fld_k fun j l => by rw [zero_add, e j (by omega), glue0]).trans (Nat.mod_eq_of_lt this))
  obtain ⟨a, c⟩ := halves (m := 1280) (n := 64) (by simp [ld]) a.symm
  obtain ⟨a, g⟩ := halves (m := 1024) (n := 256) (by omega) a.symm
  exact ⟨a, g, c.symm.trans ((val_le ..).trans (by omega)), b.symm.trans ((val_le ..).trans (by omega))⟩
theorem read_back {ν} {d : Str} {f β e0} {r : Gap} {tw : ℕ → ℕ} {G0 G1 G2 J : ℕ → F2} (ld : d.length = 128) (lf : f < 1024) (lβ : β < 4096)
    (lk : ∀ i < 4, (r.k i).length = 32) (lt : r.t < 3) (lx : r.x < 342)
    (gp : val (r.k r.t) < val (name (H (frame 10 f d))) ∧ val (name (H (frame 10 f d))) < val (r.k (r.t + 1))) (lp : ∀ t < 19, (r.p t).2.length = 64)
    (rt : val (climb 25 r.p (H (frame 24 0 r.leaf)) 19) ^^^ e0 = if β ≤ f then tw r.x else 0) (vw : Vw ν)
    (c : ∀ i < 22, CallAt ν i (tb (readIn d f r i)) 1088 ∧ ν (.loc i 0 0) 1663 = b2 (if i = 2 then r.t = 2 else (r.p (i - 3)).1))
    (z2 : ν (.loc 2 0 0) 1662 = b2 (r.t = 1)) (e0' : ∀ n < 1600, G0 n = tb (glue0 d f β) n) (eJ : ∀ n < 1088, tb (readIn d f r 2) n = J n)
    (g1 : G1 = gapRow J (fun j => (G0 (1024 + max j 1) + tb 1 j : F2)) r.t) (g2 : G2 = topRow G0 f β r.x) (r0 : ∀ n < 1600, ν (.loc 22 0 0) n = G0 n)
    (r1 : ∀ n < 1600, ν (.loc 22 1 0) n = G1 n) (r2 : ∀ n < 1600, ν (.loc 22 2 0) n = G2 n) :
    (∀ z ∈ ((2, 9, 320), 64, [.cp (.loc 2 0 7) 0]) :: readL, Holds ν z.2) ∧
    ∀ j < 512, ν (.loc 21 3 4) j + tb e0 j = ∑ i ∈ range 342, tb (tw i) j * ν (.loc 22 2 0) (64 + i) := by
  obtain ⟨h0, h1, hf, hβ⟩ := glue_fld ld lf lβ e0'
  obtain ⟨i0, i0'⟩ : fld (tb (readIn d f r 0)) 0 1024 = val d ∧ fld (tb (readIn d f r 0)) 1024 64 = padw 10 f := by rw [readIn]; exact pad_row 10 f ld (by omega)
  obtain ⟨i1, i1'⟩ : fld (tb (readIn d f r 1)) 0 1024 = val (H (frame 10 f d) ++ zero 64) ∧ fld (tb (readIn d f r 1)) 1024 64 = padw 12 0 := by rw [readIn]; exact pad_row 12 0 (by simp) (by omega)
  obtain ⟨i2, i2'⟩ : fld (tb (readIn d f r 2)) 0 1024 = val r.leaf ∧ fld (tb (readIn d f r 2)) 1024 64 = padw 24 0 := by rw [readIn]; exact pad_row 24 0 (by simp [Gap.leaf, lk]) (by omega)
  have p : ∀ i < 19, let z := pairOf (r.p i) (climb 25 r.p (H (frame 24 0 r.leaf)) i); fld (tb (readIn d f r (i + 3))) 1024 64 = padw 25 (i + 1) ∧
      val z.1 = fld (tb (readIn d f r (i + 3))) 0 512 ∧ val z.2 = fld (tb (readIn d f r (i + 3))) 512 512 := fun i l => by
    obtain ⟨la, lb, -⟩ := pair_len (lp i l) (climb_len (t := 25) (p := r.p) (H_len (frame 24 0 r.leaf)) i)
    obtain ⟨v, v'⟩ := pad_row 25 (i + 1) (List.length_append.trans (congrArg₂ _ la lb)) (by omega)
    rw [readIn]; exact ⟨v', halves (m := 512) (n := 512) (by omega) v⟩
  generalize readIn d f r = I at *
  have n0 := (call_out _ 10 f d ld.le i0.symm i0' (by omega)).2
  obtain ⟨j1, j1'⟩ := halves (m := 512) (n := 512) (by simp) i1
  rw [val_zero] at j1'
  have n1 := ((call_out _).two (b := []) (H_len _).le (by simp) j1 j1' i1' (by omega)).2
  rw [name, val_nmf h1] at gp
  rw [n1, take_bs 32 (by omega), val_bs] at h1
  rw [n0, val_bs] at j1
  obtain ⟨k2, k3⟩ := halves (y := J) (s := 0) (m := 768) (n := 256) (by simp [lk]) ((fld_ext fun j l => (eJ _ (by omega)).symm).trans i2)
  obtain ⟨k1, k2⟩ := halves (m := 512) (n := 256) (by simp [lk]) k2.symm
  obtain ⟨k0, k1⟩ := halves (m := 256) (n := 256) (by simp [lk]) k1.symm
  have kk : ∀ i < 4, val (r.k i) = fld J (256 * i) 256 := fun i l => by interval_cases i; exacts [k0, k1, k2, k3]
  rw [kk _ (by omega), kk _ (by omega)] at gp
  have z1 : ν (.loc 2 0 0) 1663 = b2 (r.t = 2) := (c 2 (by omega)).2
  obtain ⟨g1, c1, c2, d2, d3⟩ := gap_back lt z1 z2 g1 gp.1 gp.2
  obtain ⟨g2, e1, e3, e5, e6⟩ := top_back g2 hf hβ lf lβ lx
  have uo : ∀ i ≤ 19, val (climb 25 r.p (H (frame 24 0 r.leaf)) i) = fld (outOf (tb (I (i + 2))) 1088) 0 512 := fun i l => by
    refine (congrArg val ?_).trans (val_bs _ 0 64)
    cases i with
    | zero => exact (call_out _ 24 0 _ (by simp [Gap.leaf, lk]) i2.symm i2' (by omega)).2
    | succ i =>
      obtain ⟨la, lb, -⟩ := pair_len (lp i l) (climb_len (t := 25) (p := r.p) (H_len (frame 24 0 r.leaf)) i)
      rw [climb]; exact ((call_out _).two la.le lb.le (p i l).2.1 (p i l).2.2 (p i l).1 (by omega)).2
  refine ⟨?_, fun j l => ?_⟩
  swap
  · rw [sum_congr rfl fun i m => by rw [r2 _ (by have := mem_range.1 m; omega)], e6, (c 21 (by omega)).1.O, ← zero_add j, ← tb_fld (y := outOf _ _) (n := 512) l,
      ← uo 19 le_rfl, zero_add, ← tb_xor, rt]
    split; exacts [rfl, by simp [tb, b2]]
  have s1 : ∀ o j, o + j ≤ 1600 → ∑ i ∈ range j, ν (.loc 22 1 0) (o + i) = _ := fun o j m => sum_congr rfl fun i n => r1 _ (by have := mem_range.1 n; omega)
  have s2 : ∀ o j, o + j ≤ 1600 → ∑ i ∈ range j, ν (.loc 22 2 0) (o + i) = _ := fun o j m => sum_congr rfl fun i n => r2 _ (by have := mem_range.1 n; omega)
  have lo : ∀ i < 22, ∀ n < 1088, ν (.loc i 0 3) n = tb (I i) n := fun i l n m => (c i l).1.lo (by omega)
  have tg : ∀ i < 22, ∀ {w}, fld (tb (I i)) 1024 64 = w → Holds ν (64, [.cp (.loc i 0 3) 1024, .k w]) := fun i l w e => hold fun j m => by
    rw [lo i l _ (by omega), ← tb_fld (y := tb (I i)) m, e]; exact (add_zero _).symm
  have b0 : ∀ n < 1024, tb (I 0) n = G0 n := fun n l => by simpa using fld_bit (i0.trans h0) l
  simp only [readL, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, upL, List.mem_range]
  refine ⟨hold fun j l => ?_, ⟨hcp fun j l => ?_, hcp fun j l => ?_, hold fun j l => ?_, hcp fun j l => ?_, hold fun j l => ?_, tg 1 (by omega) i1', hcp fun j l => ?_,
    tg 2 (by omega) i2', hold fun j l => ?_, hold fun j l => ?_, hold fun j l => ?_, and_back vw r1 g1, and_back vw r2 g2, hold fun j l => ?_, hold fun j l => ?_,
    hold fun j l => ?_, hold fun j l => ?_, hold fun j l => ?_, hold fun j l => ?_, fun j (l : j < 343) => CharTwo.add_eq_zero.mpr ?_, hold fun j l => ?_, hcp fun j l => ?_, nofun⟩,
    fun i l => (c i l).1.call, fun i l => ⟨tg _ (by omega) (p i l).1, mux_back vw (c _ (by omega)).1 fun j m => by
      rw [(c _ (by omega)).2, (c _ (by omega)).1.O, if_neg (by omega), Nat.add_sub_cancel]
      simpa using half (y := tb (I (i + 3))) (D := outOf (tb (I (i + 2))) 1088) (d := 0) (s := (r.p i).1) (by
        rw [← uo i l.le, ← (p i l).2.1, ← (p i l).2.2, ← apply_ite val]
        exact congrArg val (pair_len (lp i l) (climb_len (H_len _) i)).2.2) j m, nofun⟩⟩ <;>
    (try obtain rfl := Nat.lt_one_iff.mp l) <;>
    simp (disch := omega) only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero, zero_add, vw _ _ _, lo, r0, r1, r2, s1, s2, eJ,
      (c 0 (by omega)).1.O, (c 1 (by omega)).1.O]
  exacts [c1, b0 _ (by omega), b0 _ (by omega), by
      rw [← tb_fld (y := tb (I 0)) l, i0', (by decide +kernel : ∀ f < 1024, padw 10 f = f ^^^ padw 10 0) f lf, tb_xor, ← hf, tb_fld l],
    by simpa using (fld_bit j1 l).symm, by rw [← tb_fld (y := tb (I 1)) l, ← show 0 = fld (tb (I 1)) 512 512 from j1']; simp [tb, b2], by simpa using fld_bit h1 l, c1,
    (c2 j l).1, (c2 j l).2.1, (c2 j l).2.2.1, (c2 j l).2.2.2, d2, d3, (e1 j l).1, (e1 j l).2, (e3 j l).1.trans (add_zero _).symm, (e3 j (by omega)).2, e5]
end ByteValidator
