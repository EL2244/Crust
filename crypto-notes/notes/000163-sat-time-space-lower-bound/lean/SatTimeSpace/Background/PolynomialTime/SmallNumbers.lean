import SatTimeSpace.Background.PolynomialTime.Arithmetic
/-!
# Counting up to a small number

A `Small` number has polynomial value. So it may serve as the number of rounds of a loop, as an
exponent, or as the length of a list.
-/
namespace SatTimeSpace

variable {α β σ : Type} [Enc α] [Enc β] [Enc σ] {a b n : α → ℕ} {l : α → List β}

/-! ## Loops with a counter -/

protected theorem PolyTime.iterate {f : α → σ → σ} {s : α → σ} {B : α → ℕ} (hf : PolyTime2 f)
    (hs : PolyTime s) (hn : Small n) (hB : Poly B)
    (short : ∀ x k, k ≤ n x → sz ((f x)^[k] (s x)) ≤ B x) :
    PolyTime fun x => (f x)^[n x] (s x) := by
  let round (x : α) (z : ℕ × σ) := (z.1 + 1, f x z.2)
  have state (x k) : (round x)^[k] (0, s x) = (k, (f x)^[k] (s x)) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, round]
  suffices loop : PolyTime fun x => (round x)^[n x] (0, s x) from
    loop.snd.congr fun x => by rw [state]
  refine while_loop (c := fun x z => decide (z.1 < n x)) (B := fun x => 2 * n x + B x + 1)
    (by dsimp only [round]; pt) (by pt) (by pt) hn.poly
    (((Poly.const.mul hn.poly).add hB).add Poly.const) (fun x k hk => ?_)
    (fun x k hk => by rw [state]; exact decide_eq_true hk)
    fun x => by rw [state]; exact decide_eq_false (Nat.lt_irrefl _)
  rw [state]
  exact Nat.succ_le_succ (Nat.add_le_add ((sz_nat_le_self k).trans (by omega)) (short x k hk))

/-- A function is computed by counting up to its argument. -/
theorem PolyTime.count (G : α → ℕ → σ) {f : α → σ → σ} {B : α → ℕ} (hf : PolyTime2 f)
    (hn : Small n) (start : PolyTime fun x => G x 0) (hB : Poly B)
    (step : ∀ x k, f x (G x k) = G x (k + 1)) (short : ∀ x k, k ≤ n x → sz (G x k) ≤ B x) :
    PolyTime fun x => G x (n x) := by
  have computes (x k) : (f x)^[k] (G x 0) = G x k := iterate_of_chain (fun i _ => step x i) k le_rfl
  exact (PolyTime.iterate hf start hn hB fun x k hk => by rw [computes]; exact short x k hk).congr
    fun x => (computes x (n x)).symm

/-! ## Which numbers are small -/

namespace Small

@[pt] theorem toNat {p : α → Bool} (hp : PolyTime p) : Small fun x => (p x).toNat :=
  ⟨.of_bit (fun _ b => b.toNat) hp fun _ => .const, Poly.const.of_le fun x => (p x).toNat_le⟩

@[pt] theorem length (hl : PolyTime l) : Small fun x => (l x).length := by
  have bounded : Poly fun x => (l x).length := hl.poly.of_le fun x => length_le_sz (l x)
  have counts (l : List β) : l.foldr (fun _ k => k + 1) 0 = l.length := by simp
  refine ⟨(PolyTime.foldr (f := fun _ _ (k : ℕ) => k + 1) (s := fun _ => 0) (by pt) .const hl
    ((Poly.const (c := 2)).mul bounded) fun x k => ?_).congr fun x => (counts (l x)).symm, bounded⟩
  rw [counts, List.length_drop]
  exact (sz_nat_le_self _).trans (by omega)

@[pt] theorem val {u : α → Unary} (hu : PolyTime u) : Small fun x => (u x).val :=
  have strokes : PolyTime fun x => List.replicate (u x).val () :=
    hu.of_enc (fun _ => rfl) ((hu.poly.mul (Poly.const (c := 1))).of_le fun _ => sz_replicate _ ())
  (length strokes).congr fun _ => List.length_replicate.symm

@[pt] theorem add (ha : Small a) (hb : Small b) : Small fun x => a x + b x :=
  ⟨ha.1.add hb.1, ha.poly.add hb.poly⟩

@[pt] theorem mul (ha : Small a) (hb : Small b) : Small fun x => a x * b x :=
  ⟨ha.1.mul hb.1, ha.poly.mul hb.poly⟩

@[pt] theorem sub (ha : Small a) (hb : PolyTime b) : Small fun x => a x - b x :=
  of_le (ha.1.sub hb) ha fun _ => Nat.sub_le _ _

@[pt] theorem div (ha : Small a) (hb : PolyTime b) : Small fun x => a x / b x :=
  of_le (ha.1.div hb) ha fun _ => Nat.div_le_self _ _

@[pt] theorem min_right (ha : PolyTime a) (hb : Small b) : Small fun x => min (a x) (b x) :=
  of_le (ha.min hb.1) hb fun _ => Nat.min_le_right _ _

@[pt] theorem mod_succ (ha : PolyTime a) (hb : Small b) : Small fun x => a x % (b x + 1) :=
  of_le (ha.mod (hb.1.add .const)) hb fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

@[pt] theorem floor_mul {q : ℚ} (ha : Small a) : Small fun x => ⌊q * a x⌋₊ := by
  rcases le_total q 0 with negative | positive
  · exact const.congr fun x => Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg negative (by simp))
  lift q to ℚ≥0 using positive
  refine Small.congr (n := fun x => q.num * a x / q.den) (by pt) fun x => ?_
  rw [← Nat.floor_div_eq_div (K := ℚ), Nat.cast_mul, mul_div_right_comm, ← NNRat.cast_def]

@[pt] theorem log2 (ha : PolyTime a) : Small fun x => (a x).log2 :=
  ((length ha.bits).sub (PolyTime.const (c := 1))).congr fun x => by
    by_cases zero : a x = 0
    · rw [zero, Nat.zero_bits, Nat.log2_zero]; rfl
    · have := (Nat.log2_lt zero).2 (length_bits_le.1 le_rfl)
      have := length_bits_le.2 (Nat.lt_log2_self (n := a x))
      omega

end Small

/-! ## Powers and shifts -/

namespace PolyTime

@[pt] theorem pow (ha : PolyTime a) (hb : Small b) : PolyTime fun x => a x ^ b x :=
  count (fun x k => a x ^ k) (f := fun x v => v * a x) (B := fun x => 2 * (sz (a x) * b x + 1))
    (by pt) hb const (Poly.const.mul ((ha.poly.mul hb.poly).add Poly.const)) (fun _ _ => rfl)
    fun x k hk => sz_nat_le <| calc
      a x ^ k ≤ (2 ^ sz (a x)) ^ k := Nat.pow_le_pow_left (lt_two_pow_sz _).le k
      _ = 2 ^ (sz (a x) * k) := (Nat.pow_mul ..).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hk))

@[pt] theorem shiftLeft (ha : PolyTime a) (hb : Small b) : PolyTime fun x => a x <<< b x := by
  simp only [Nat.shiftLeft_eq]; pt

/-- There is no need to shift by more places than there are digits. -/
@[pt] theorem shiftRight (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x >>> b x := by
  refine PolyTime.congr (f := fun x => a x / 2 ^ min (b x) (a x).bits.length) (by pt) fun x => ?_
  rw [Nat.shiftRight_eq_div_pow]
  rcases Nat.le_total (b x) (a x).bits.length with near | far
  · rw [Nat.min_eq_left near]
  · rw [Nat.min_eq_right far, Nat.div_eq_of_lt (length_bits_le.1 far),
      Nat.div_eq_of_lt (length_bits_le.1 le_rfl)]

@[pt] theorem testBit (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => (a x).testBit (b x) :=
  (ha.shiftRight hb).bodd

/-! ## Lists of a given length, and positions in a list -/

@[pt] theorem range (hn : Small n) : PolyTime fun x => List.range (n x) :=
  count (fun _ k => List.range k) (f := fun _ l => l ++ [l.length])
    (B := fun x => n x * (2 * n x + 1)) (by pt) hn const (Small.poly (by pt))
    (fun _ _ => by rw [List.length_range, List.range_succ]) fun x k hk =>
    sz_numbers (by rwa [List.length_range]) fun _ mem =>
      ((List.mem_range.1 mem).trans_le hk).trans Nat.lt_two_pow_self

@[pt] theorem replicate {c : α → β} (hn : Small n) (hc : PolyTime c) :
    PolyTime fun x => List.replicate (n x) (c x) :=
  (map (f := fun x _ => c x) (by pt) (range hn)).congr fun _ => by
    rw [List.map_const', List.length_range]

@[pt] theorem unary (hn : Small n) : PolyTime fun x => Unary.mk (n x) :=
  (replicate hn (const (c := ()))).of_enc (fun _ => rfl) hn.poly

@[pt] theorem drop (ha : PolyTime a) (hl : PolyTime l) : PolyTime fun x => (l x).drop (a x) :=
  (count (fun x k => (l x).drop k) (f := fun _ rest => rest.tail) (by pt)
    (.min_right ha (.length hl)) hl hl.poly (fun _ _ => List.tail_drop)
    fun x k _ => sz_drop (l x) k).congr fun _ => List.drop_eq_drop_min

@[pt] theorem getD {c : α → β} (hl : PolyTime l) (ha : PolyTime a) (hc : PolyTime c) :
    PolyTime fun x => (l x).getD (a x) (c x) :=
  ((ha.drop hl).headD hc).congr fun x => by
    rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

end PolyTime

@[pt] theorem Small.pow {k : ℕ} (ha : Small a) : Small fun x => a x ^ k :=
  ⟨ha.1.pow .const, ha.poly.pow k⟩

@[pt] theorem PolyPred.forall_lt {p : α → ℕ → Prop} (hp : PolyPred fun z : α × ℕ => p z.1 z.2)
    (hn : Small n) : PolyPred fun x => ∀ i < n x, p x i :=
  (forall_mem hp (.range hn)).congr fun _ => by simp only [List.mem_range]

end SatTimeSpace
