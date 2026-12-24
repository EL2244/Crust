import ApproximateObfuscation.Background.Inverters
import Shared.Cryptography.OneWay.NextBits

/-!
# The fresh bits of the stream cannot be told from coins

The library's `Hill.stream f` lists random inner products, first with `f x` and then with `x`, and `Hill.Fresh f k i x` picks
out more than `n` of its positions. A test that tells the bit at a fresh position from a coin gives an inverter, by the decoder
of Goldreich and Levin. The library shows this for circuits. Here the inverter tosses coins for everything that the circuit has
wired in, and it does not depend on the number `k` of bits to spare.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Generator

open Complexity Cryptography Hill Finset Function Filter

/-- What is known before position `i` of a stream `g`: the public part of the sample, and the earlier bits. -/
def view {Z X : Type} {L : ℕ} (g : Z × X → Str L) (i : Fin L) (w : Z × X) : Z × Str L := (w.1, entriesBefore i (g w))

/-- The view together with the next bit. If the sample is marked, then this bit is replaced by a coin. -/
def entry {Z X : Type} {L : ℕ} (g : Z × X → Str L) (i : Fin L) (x : (Z × X) × Bool) : Law ((Z × Str L) × F2) :=
  law fun u : F2 => (view g i x.1, if x.2 then u else g x.1 i)

/-! ## Goldreich and Levin -/

section Decoder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ℕ}

/-- A bit to try, and the vectors and guesses of the decoder. -/
abbrev DecoderCoins (ι : Type) (ν : ℕ) : Type := F2 × ((ι → F2) × (Fin ν → ι → F2)) × F2 × (Fin ν → F2)

/-- A candidate for `x`, from a test `d r b` of whether `b` is the inner product of `r` with `x`. -/
def decode (d : (ι → F2) → F2 → F2) (z : DecoderCoins ι ν) : ι → F2 := glDecode (d · z.1) z.2.1 z.2.2

/-- If the test prefers the inner product to a coin, then the decoder finds `x`. -/
theorem preference_le {δ : ℝ} (hδ : 0 < δ) (enough : Fintype.card ι ≤ 2 * δ ^ 2 * 2 ^ ν) (d : (ι → F2) → F2 → F2)
    (x : ι → F2) : ((unif (ι → F2)).ex fun r => (if d r (r ⬝ᵥ x) = 1 then 1 else 0) - (unif F2).pr fun u => d r u = 1) ≤
      δ + 2 * 2 ^ ν * (unif (DecoderCoins ι ν)).pr (decode d · = x) := by
  have point (d : F2 → F2) (b : F2) : (if d b = 1 then 1 else 0) - ((unif F2).pr fun u => d u = 1) =
      ((if d 1 = b then 1 else 0) - if d 0 = b then 1 else 0) / 2 := by
    rw [Law.pr_eq, ex_unif_F2]
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one (d 0) with e0 | e0 <;>
      rcases F2.eq_zero_or_one (d 1) with e1 | e1 <;> norm_num [e0, e1]
  have each (b : F2) : |agreement (d · b) x - 1 / 2| ≤ δ + 2 * 2 ^ ν * (unif _).pr fun z => decode (ν := ν) d (b, z) = x := by
    obtain small | large := lt_or_ge |agreement (d · b) x - 1 / 2| δ
    · exact small.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (Law.pr_nonneg _ _)))
    · calc _ ≤ 2 * 2 ^ ν * (1 / (4 * 2 ^ ν) : ℝ) := (abs_agreement_sub_le _ _).trans_eq (by field_simp; ring)
        _ ≤ _ := le_add_of_nonneg_of_le hδ.le (mul_le_mul_of_nonneg_left (le_pr_glDecode hδ large enough) (by positivity))
  rw [Law.ex_congr _ fun r => point (d r) (r ⬝ᵥ x), Law.ex_div_const, Law.ex_sub, ← Law.pr_eq, ← Law.pr_eq, pr_unif_prod,
    ex_unif_F2]
  simp only [agreement, abs_le] at each
  linarith [(each 0).1, (each 1).2]

end Decoder

/-! ## The inverter -/

section OneLength
variable {n m ν : ℕ} (f : Str n → Str m)

/-- Compute the inner products with `y = f x`, guess those with `x` up to position `i`, and hand them all to `A`. -/
def guessAndFind (i : Fin (3 * n + 1)) (R : Rows n m) (A : Str (3 * n + 1) → Fin m ⊕ Fin n → F2) (y : Str m) : Law (Str n) :=
  law fun (t : Str (i - n)) j => A (fun p => if p.val < n then R p ⬝ᵥ Sum.elim y fun _ => 0 else orZero t (p - n)) (.inr j)

/-- At a fresh position, the earlier bits do not reveal the string whose inner product comes next. -/
theorem pr_finds_le (k : ℕ) (i : Fin (3 * n + 1)) (R : Rows n m) (A : Str (3 * n + 1) → Fin m ⊕ Fin n → F2) :
    ((unif (Str n)).pr fun x => Fresh f k i x ∧ A (entriesBefore i (stream f (R, x))) = hashed f i x) ≤
      1 / 2 ^ k + 2 ^ k * inversionRate f (guessAndFind i R A) := by
  by_cases early : i.val < n
  · -- The string is `f x`, and it has too many possible values.
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (inversionRate_nonneg _ _))
    refine (pr_entriesBefore_le _ i (fun x t => Fresh f k i x ∧ A t = hashed f i x) (ε := 1 / 2 ^ (i.val + k))
      fun t => ?_).trans_eq (by rw [pow_add]; field_simp)
    refine (Law.pr_mono _ fun x h => ?_).trans (pr_value_le f _ fun j => A t (.inl j))
    exact ⟨by have := h.1; omega, by simp [h.2, hashed, early]⟩
  -- The string is `x`. The many preimages of `f x` make up for the bits that have to be guessed.
  let invert (t : Str (i - n)) (y : Str m) : Str n := fun j =>
    A (fun p => if p.val < n then R p ⬝ᵥ Sum.elim y fun _ => 0 else orZero t (p - n)) (.inr j)
  have found (x : Str n) (h : Fresh f k i x ∧ A (entriesBefore i (stream f (R, x))) = hashed f i x) :
      ∃ t, (2 ^ (i.val - n) / 2 ^ k : ℝ) ≤ preimages f x ∧ invert t (f x) = x := by
    refine ⟨fun j => stream f (R, x) ⟨n + j, by omega⟩, (div_le_iff₀ (by positivity)).2 ?_, funext fun j => ?_⟩
    · exact_mod_cast calc
        2 ^ (i.val - n) ≤ 2 ^ (Nat.log 2 (preimages f x) + k) := Nat.pow_le_pow_right two_pos (by have := h.1; omega)
        _ ≤ _ := (pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (preimages_pos f x).ne'))
    · refine (congrArg (A · (.inr j)) (funext fun p => ?_)).trans ((congrFun h.2 _).trans (by simp [hashed, early]))
      simp only [entriesBefore, orZero]
      split_ifs with low <;> try omega
      exacts [by simp [stream, hashed, low], congrArg _ (Fin.ext (by dsimp only; omega)), rfl]
  calc _ ≤ ∑ t, (unif (Str n)).pr fun x => (2 ^ (i.val - n) / 2 ^ k : ℝ) ≤ preimages f x ∧ invert t (f x) = x :=
        (Law.pr_mono _ found).trans (Law.pr_exists_le _ _)
    _ ≤ ∑ t, ((unif (Str n)).pr fun x => f (invert t (f x)) = f x) / (2 ^ (i.val - n) / 2 ^ k) :=
        sum_le_sum fun t _ => (le_div_iff₀ (by positivity)).2 (pr_finds_input_mul_le f _ _)
    _ = 2 ^ k * (unif (Str (i - n))).ex fun t => (unif (Str n)).pr fun x => f (invert t (f x)) = f x := by
        rw [← sum_div, sum_eq_card_mul_ex_unif, show Fintype.card (Str (i - n)) = 2 ^ (i.val - n) by simp]
        push_cast
        field_simp
    _ = 2 ^ k * inversionRate f (guessAndFind i R A) := congrArg _ (inversionRate_bind f _ fun t y => .pure (invert t y)).symm
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The inverter that is made from a test `D` of the entry at position `i`. -/
def inverter (ν : ℕ) (i : Fin (3 * n + 1)) (D : (Rows n m × Str (3 * n + 1)) × F2 → F2) (y : Str m) : Law (Str n) :=
  (unif (Rows n m)).bind fun R => (unif (DecoderCoins (Fin m ⊕ Fin n) ν)).bind fun z =>
    guessAndFind i R (fun before => decode (fun r b => D ((update R i r, before), b)) z) y

/-- How well the test `D` notices that the bit at position `i` is replaced by a coin whenever it is fresh. -/
def freshGap (k : ℕ) (i : Fin (3 * n + 1)) (D : (Rows n m × Str (3 * n + 1)) × F2 → Law F2) : ℝ :=
  gap D ((unif _).bind fun w => entry (stream f) i (w, false)) ((unif _).bind fun w => entry (stream f) i (w, Fresh f k i w.2))

theorem freshGap_le {δ : ℝ} (hδ : 0 < δ) (enough : m + n ≤ 2 * δ ^ 2 * 2 ^ ν) (k : ℕ) (i : Fin (3 * n + 1))
    (D : (Rows n m × Str (3 * n + 1)) × F2 → F2) :
    freshGap f k i (fun v => .pure (D v)) ≤ δ + 2 * 2 ^ ν * (1 / 2 ^ k + 2 ^ k * inversionRate f (inverter ν i D)) := by
  let Δ (R : Rows n m) (x : Str n) : ℝ :=
    (entry (stream f) i ((R, x), false)).pr (D · = 1) - (entry (stream f) i ((R, x), Fresh f k i x)).pr (D · = 1)
  let find (R : Rows n m) (z : DecoderCoins _ ν) (before : Str (3 * n + 1)) :=
    decode (fun r b => D ((update R i r, before), b)) z
  -- Row `i` does not affect the earlier bits, so it can be drawn last.
  have decodes (R : Rows n m) (x : Str n) : ((unif _).ex fun r => Δ (update R i r) x) ≤
      δ + 2 * 2 ^ ν * (unif _).pr fun z => Fresh f k i x ∧ find R z (entriesBefore i (stream f (R, x))) = hashed f i x := by
    have earlier (r) : entriesBefore i (stream f (update R i r, x)) = entriesBefore i (stream f (R, x)) :=
      funext fun j => ite_congr rfl (fun lt => by simp only [stream, update_of_ne (Fin.ne_of_lt lt)]) fun _ => rfl
    have next (r) : stream f (update R i r, x) i = r ⬝ᵥ hashed f i x := by simp only [stream, update_self]
    by_cases fresh : Fresh f k i x
    · simp only [Δ, entry, view, earlier, next, decide_eq_true fresh, and_iff_right fresh, pr_law, Bool.false_eq_true, ite_true,
        ite_false]
      exact (Law.ex_congr _ fun r => by rw [Law.pr_eq, Law.ex_const]).trans_le (preference_le hδ (by simpa using enough)
        (fun r b => D ((update R i r, entriesBefore i (stream f (R, x))), b)) _)
    · simp only [Δ, decide_eq_false fresh, sub_self, Law.ex_const]
      exact add_nonneg hδ.le (mul_nonneg (by positivity) (Law.pr_nonneg _ _))
  calc _ = (unif (Rows n m)).ex fun R => (unif (Str n)).ex (Δ R) := (Law.ex_sub (unif _) _ _).symm.trans (ex_unif_pair _)
    _ = (unif (Rows n m)).ex fun R => (unif (Str n)).ex fun x => (unif _).ex fun r => Δ (update R i r) x := by
        rw [unif_fun (Fin (3 * n + 1)), Law.ex_pi_update _ i]
        exact Law.ex_congr _ fun R => Law.ex_comm _ _ _
    _ ≤ (unif (Rows n m)).ex fun R => δ + 2 * 2 ^ ν * (unif _).ex fun z =>
          1 / 2 ^ k + 2 ^ k * inversionRate f (guessAndFind i R (find R z)) := Law.ex_mono _ fun R => by
        refine (Law.ex_mono _ (decodes R)).trans ?_
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
        gcongr δ + _ * ?_
        exact (Law.ex_comm _ _ _).trans_le (Law.ex_mono _ fun z => pr_finds_le f k i R (find R z))
    _ = _ := by
        unfold inverter
        simp only [inversionRate_bind, Law.ex_add, Law.ex_const, Law.ex_const_mul, find]

end OneLength

/-! ## The inverter runs in polynomial time -/

section Time
variable {α : Type} {e : α → Tree} {n m ν : α → ℕ} {i : ∀ a, Fin (3 * n a + 1)} {y : ∀ a, Str (m a)}

@[ptime] theorem ptime_decode {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {d : ∀ a, (ι a → F2) → F2 → F2} {z : ∀ a, DecoderCoins (ι a) (ν a)} (hι : Listed e ι) (hν : PTime e ν)
    (points : Listed e fun a => Str (ν a)) (hd : PTime (ext e fun a => (ι a → F2) × F2) fun p => d p.1 p.2.1 p.2.2)
    (hz : PTime e z) : PTime e fun a => decode (d a) (z a) := by
  have vector : PTime (ext e fun a => Str (ν a)) fun p => affinePoint p.2 (z p.1).2.1 := by unfold affinePoint; ptime
  have guess : PTime (ext e fun a => Str (ν a)) fun p => affinePoint p.2 (z p.1).2.2 := by
    simp only [affinePoint, smul_eq_mul]
    ptime
  unfold decode glDecode majority
  ptime

@[ptime] theorem psample_guessAndFind {R : ∀ a, Rows (n a) (m a)} {A : ∀ a, Str (3 * n a + 1) → Fin (m a) ⊕ Fin (n a) → F2}
    (hn : PTime e n) (hi : PTime e i) (hR : PTime e R) (hA : PTime (ext e fun a => Str (3 * n a + 1)) fun p => A p.1 p.2)
    (hy : PTime e y) : PSample e fun a => guessAndFind (i a) (R a) (A a) (y a) := by
  unfold guessAndFind
  ptime

@[ptime] theorem psample_inverter {D : ∀ a, (Rows (n a) (m a) × Str (3 * n a + 1)) × F2 → F2} (hn : PTime e n) (hm : PTime e m)
    (hν : PTime e ν) (points : Listed e fun a => Str (ν a)) (hi : PTime e i)
    (hD : PTime (ext e fun a => (Rows (n a) (m a) × Str (3 * n a + 1)) × F2) fun p => D p.1 p.2) (hy : PTime e y) :
    PSample e fun a => inverter (ν a) (i a) (D a) (y a) := by
  unfold inverter
  ptime

end Time

/-! ## Polynomially many tests -/

variable {𝒜 : Attackers} {e : ℕ → Tree} {m M : ℕ → ℕ} {f : ∀ n, Str n → Str (m n)} {ι : ℕ → Type} [∀ n, Coded (ι n)]
  [∀ n, Fintype (ι n)]

/-- **Fresh bits.** With enough bits to spare, none of polynomially many efficient tests notices their replacement. -/
theorem fresh_bits (hard : 𝒜.CannotInvert f) (he : 𝒜.Knows e) (i : ∀ n, ι n → Fin (3 * n + 1))
    (D : ∀ n, ι n → (Rows n (m n) × Str (3 * n + 1)) × F2 → Law F2) (hm : PTime e m) (hM : PTime e M) (pos : ∀ n, 0 < M n)
    (hι : Listed e ι) (hi : PTime (ext e ι) fun p => i p.1 p.2)
    (hD : PSample (ext (ext e ι) fun p => (Rows p.1 (m p.1) × Str (3 * p.1 + 1)) × F2) fun p => D p.1.1 p.1.2 p.2) :
    ∀ᶠ n in atTop, ∃ k ≤ n, (1 / 2 ^ k : ℝ) ≤ 1 / M n ∧ ∀ j, freshGap (f n) k (i n j) (D n j) ≤ 3 / M n := by
  have hn := he.parameter
  obtain ⟨r, g, hr, hg, coins⟩ := hD.common (Z := fun _ _ => F2) (f := fun p : Σ n, ι n => D p.1 p.2) (by ptime)
  -- The decoder uses `2 ^ ν` points, and `2 ^ k` is larger still. Both are polynomial.
  let ν (n : ℕ) := Nat.clog 2 ((m n + n) * M n ^ 2)
  let k (n : ℕ) := Nat.clog 2 (2 * 2 ^ ν n * M n)
  have hν : PTime e ν := by unfold ν; ptime
  have few : PBound e fun n => 2 ^ ν n := by unfold ν; ptime
  have points : Listed e fun n => Str (ν n) := .words hν few
  have spare : PBound e fun n => 2 ^ k n := by unfold k; ptime
  let A (n j y) := (unif (Str (r ⟨n, j⟩))).bind fun ρ => inverter (ν n) (i n j) (fun v => g ⟨n, j⟩ v ρ) y
  have fails := (hard.sum he hι (by ptime) A (by unfold A; ptime)).poly_mul (he.polyBounded (spare.mul spare))
  filter_upwards [fails.abs_le_inv_pow 0, (negligible_div_two_pow (he.polyBounded spare)).abs_le_inv_pow 0] with n fails short
  have pos := pos n
  have large : (2 * 2 ^ ν n * M n : ℝ) ≤ 2 ^ k n := by exact_mod_cast Nat.le_pow_clog one_lt_two _
  have many : ((m n + n) * M n ^ 2 : ℝ) ≤ 2 ^ ν n := by exact_mod_cast Nat.le_pow_clog one_lt_two _
  have one : (1 : ℝ) ≤ 2 ^ ν n := one_le_pow₀ one_le_two
  replace fails := (le_abs_self _).trans fails
  replace short := (le_abs_self _).trans short
  simp only [pow_zero, div_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at fails short
  refine ⟨k n, (pow_le_pow_iff_right₀ one_lt_two).1 ((div_le_one (by positivity)).1 short),
    one_div_le_one_div_of_le (by positivity) ((le_mul_of_one_le_left (by positivity) (by linarith)).trans large), fun j => ?_⟩
  have enough : (m n + n : ℝ) ≤ 2 * (1 / M n) ^ 2 * 2 ^ ν n := by
    rw [show (2 * (1 / M n) ^ 2 * 2 ^ ν n : ℝ) = 2 * 2 ^ ν n / M n ^ 2 by field_simp, le_div_iff₀ (by positivity)]
    linarith
  have rare : 2 ^ k n * ((unif _).ex fun ρ => inversionRate (f n) (inverter (ν n) (i n j) fun v => g ⟨n, j⟩ v ρ)) ≤
      1 / 2 ^ k n := by
    rw [le_div_iff₀' (by positivity), ← mul_assoc, ← inversionRate_bind]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) fails
    exact single_le_sum (f := fun j => inversionRate (f n) (A n j)) (fun _ _ => inversionRate_nonneg _ _) (mem_univ j)
  calc _ = (unif _).ex fun ρ => freshGap (f n) (k n) (i n j) fun v => .pure (g ⟨n, j⟩ v ρ) :=
        (congrArg _ (funext (coins ⟨n, j⟩))).trans (gap_bind _ (fun ρ v => .pure (g ⟨n, j⟩ v ρ)) _ _)
    _ ≤ 1 / M n + 2 * 2 ^ ν n * (1 / 2 ^ k n + 1 / 2 ^ k n) := by
        refine (Law.ex_mono _ fun ρ => freshGap_le (f n) (by positivity) enough _ _ _).trans ?_
        simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]
        gcongr
    _ ≤ 1 / M n + 2 * 2 ^ ν n * (1 / (2 * 2 ^ ν n * M n) + 1 / (2 * 2 ^ ν n * M n)) := by gcongr
    _ = 3 / M n := by field_simp; ring

end ApproximateObfuscation.Generator
