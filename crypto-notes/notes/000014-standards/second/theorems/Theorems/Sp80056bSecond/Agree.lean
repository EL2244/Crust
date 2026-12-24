import Standards.Sp80056b
import Theorems.Fips186.Numbers
import Theorems.Rfc8017.Encryption
import Theorems.Sp800186.Auxiliary
import Theorems.Sp80056a.Formats
import Theorems.Sp80056bSecond.Mathematics
import Theorems.Sp80090b.Entropy

/-! The two texts of SP 800-56B define the same, up to the names of the errors. -/
namespace Standards.Sp80056bSecond.Agree
open Mathematics Rfc8017
set_option exponentiation.threshold 2040

/-! ## 3.2, B -/

theorem len : Sp80056b.len = len := rfl

theorem nLen (n : ℕ) : Sp80056b.nLen n = nLen n := by unfold Sp80056b.nLen Sp80056b.len ceilDiv Sp80056bSecond.nLen; omega

theorem T : Sp80056a.T = T := rfl

theorem inv (x n : ℕ) : Sp80056b.inv x n = inverse x n := by
  ext y
  rw [Sp80056b.inv, Fips186.inverse_eq_some, inverse_eq_some, Nat.mod_mul_mod]
  refine ⟨fun h => h.2.2, fun h => ⟨Nat.pos_of_ne_zero fun z => ?_, Nat.mod_lt _ (by omega), h⟩⟩
  rw [← Nat.mod_mul_mod, z] at h; simp at h

theorem BS2I (S : Bytes) (h) : Sp80056b.BS2I S h = BS2I S := by
  simp only [Sp80056b.BS2I, BS2I_eq, natOfBytesBE, natOfBytesLE, List.forIn_pure_yield_eq_foldl, natOfBitsMsb_bitsMsb,
    List.foldr_reverse, Id.run, bind_pure]
  exact congrArg (List.foldl · 0 S) (by ext; ring)

theorem I2BS (X n : ℕ) (h) : Sp80056b.I2BS X n h = I2BS n ⟨X, by rwa [pow_mul] at h⟩ := by
  rw [eq_comm, I2BS_eq_iff, BS2I_eq, Sp80056b.I2BS, Sp80056a.integerToByteString_eq]
  exact (Sec1.octetsToInteger_integerToOctets ..).symm

/-! ## C -/

theorem not_splits {n x : ℕ} (h : x = 1 ∨ x + 1 = n) (j : ℕ) : ¬Splits n (x ^ 2 ^ j % n) := fun s => by
  have one : 1 % n = 1 := by rw [← s.2.2, Nat.mod_mod]
  rcases h with rfl | rfl
  · exact s.1 (by rw [one_pow, one])
  rcases j with _ | j
  · exact s.2.1 (by simp)
  · have : x ^ 2 % (x + 1) = 1 := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by rintro rfl; simp at one)
      rw [show (x + 1) ^ 2 = 1 + (x + 1 + 1) * x by ring, Nat.add_mul_mod_self_left, one]
    exact s.1 (by rw [pow_succ', pow_mul, Nat.pow_mod, this, one_pow, one])

theorem iteration (n : Positive) {t r : ℕ} (g : ℕ) (ht : 0 < t) (hr : Odd r) :
    Sp80056b.probabilistic.iteration n t r g = root n (2 ^ t * r) g := by
  have n0 := n.2
  ext z
  have power (j) : g ^ (2 ^ j * r) % n = (g ^ r % n) ^ 2 ^ j % n := by rw [← Nat.pow_mod, ← pow_mul, mul_comm]
  simp only [root_iff hr, power, Sp80056b.probabilistic.iteration, powMod_eq]
  have lt : g ^ r % n < n := Nat.mod_lt _ n0
  generalize g ^ r % n = y at *
  split_ifs with h
  · exact iff_of_false (by rintro ⟨⟩) fun ⟨s, j, _, e⟩ => not_splits (by omega) j (e ▸ s)
  conv_rhs => rw [show t = (between 1 (t - 1)).length + 1 by simp [between]; omega]
  clear power
  have here {y k : ℕ} (lt : y < n) (h : ¬(y = 1 ∨ y = n - 1)) (e : y ^ 2 % n = 1) :
      y = z ↔ Splits n z ∧ ∃ j < k + 1, z = y ^ 2 ^ j % n := by
    refine ⟨fun e' => e' ▸ ⟨⟨by omega, by omega, sq y ▸ e⟩, 0, k.succ_pos, by simp [Nat.mod_eq_of_lt lt]⟩, ?_⟩
    rintro ⟨s, _ | j, -, rfl⟩
    · simp [Nat.mod_eq_of_lt lt]
    · rw [pow_succ', pow_mul, Nat.pow_mod] at s; exact (not_splits (.inl e) j s).elim
  have next {y k : ℕ} (lt : y < n) (e : y ^ 2 % n ≠ 1) : (Splits n z ∧ ∃ j < k + 1, z = y ^ 2 ^ j % n) ↔
      Splits n z ∧ ∃ j < k, z = (y ^ 2 % n) ^ 2 ^ j % n := by
    refine and_congr_right fun s => ?_
    rw [Nat.exists_lt_succ_left, or_iff_right fun e' => e (by simpa [e', Nat.mod_eq_of_lt lt, sq] using s.2.2)]
    simp only [pow_succ', pow_mul, ← Nat.pow_mod]
  induction between 1 (t - 1) generalizing y with
  | nil =>
    by_cases e : y ^ 2 % n = 1
    · simpa [e] using here (k := 0) lt h e
    · rw [List.length_nil, next lt e]; simp [e]
  | cons _ l ih =>
    rw [List.forIn_cons]
    split_ifs with e e'
    · exact Option.some_inj.trans (here lt h e)
    · rw [List.length_cons, next lt e]
      exact iff_of_false (by rintro ⟨⟩) fun ⟨s, j, _, x⟩ =>
        not_splits (.inr (by have : y ^ 2 % n = n - 1 := e'; omega)) j (x ▸ s)
    · rw [List.length_cons, next lt e]
      exact ih _ (Nat.mod_lt _ n0) (by omega)

theorem probabilistic (n e d : Positive) (g : ℕ → Fin n) :
    Sp80056b.probabilistic n e d g = probabilistic n e d fun i => g (1 + i) := by
  simp only [Sp80056b.probabilistic, Sp80056bSecond.probabilistic]
  generalize d.val * e.val - 1 = m
  split_ifs with odd
  · have : ∀ x, root n m x = none := fun x => Option.eq_none_iff_forall_ne_some.2 fun y h => by
      simpa using (root_iff (t := 0) (Nat.odd_iff.2 odd)).1 (by simpa using h)
    rw [List.findSome?_eq_none_iff.2 fun _ _ => this _]; rfl
  have same (x) : Sp80056b.probabilistic.iteration n (Sp800186.factorTwos m).2 (Sp800186.factorTwos m).1 x =
      root n m x := by
    rcases eq_or_ne m 0 with rfl | m0
    · have : 1 % n.val = 1 ∨ 1 % n.val = n - 1 := by
        rcases eq_or_lt_of_le (Nat.one_le_of_lt n.2) with e | lt
        · simp [← e]
        · exact .inl (Nat.mod_eq_of_lt lt)
      rw [root_zero, Sp800186.factorTwos]; simp [Sp80056b.probabilistic.iteration, powMod_eq, this]
    · have ⟨e, o⟩ := Sp800186.factorTwos_spec m0
      rw [iteration _ _ (Nat.pos_of_ne_zero fun z => by rw [z] at e; omega) (Nat.odd_iff.2 o), mul_comm, ← e]
  simp only [same, between, List.forIn_map]
  induction List.finRange 100 with
  | nil => rfl
  | cons i l ih =>
    rw [List.forIn_cons, List.findSome?_cons]
    cases root n m (g (1 + i))
    · exact ih
    · rfl

theorem deterministic (n e d : Positive) : Sp80056b.deterministic n e d = deterministic n e d := by
  have ⟨n0, one⟩ : 1 ≤ n.val ∧ 1 ≤ d.val * e.val := ⟨n.2, Nat.mul_pos d.2 e.2⟩
  have cast : ((d.val * e.val - 1) * Int.gcd (n.val - 1) (d.val * e.val - 1) : ℤ) =
      ((d.val * e.val - 1) * (n.val - 1).gcd (d.val * e.val - 1) : ℕ) := by
    rw [← Int.gcd_natCast_natCast]; push_cast [n0, one]; rfl
  simp only [Sp80056b.deterministic, Sp80056bSecond.deterministic, cast]
  generalize (d.val * e.val - 1) * (n.val - 1).gcd (d.val * e.val - 1) = a
  clear cast
  generalize n.val = n at *
  have r : ((n - (a - a / n * n) : ℕ) : ℤ) = (a / n + 1) * n - a := by
    have := Nat.div_mul_le_self a n
    have := Nat.lt_div_mul_add (a := a) n0
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have k0 : (a / n + 1 : ℤ) ≠ 0 := by positivity
  have dvd : a / n + 1 ∣ n - (a - a / n * n) ↔ (a / n + 1 : ℤ) ∣ a := by
    rw [← Int.natCast_dvd_natCast, r]; exact dvd_sub_right (Dvd.intro _ rfl)
  by_cases h : (a / n + 1 : ℤ) ∣ a
  swap
  · simp [dvd, h]
  have b : (n + 1 - a / (a / n + 1) : ℤ) = ((n - (a - a / n * n)) / (a / n + 1) + 1 : ℕ) := by
    push_cast
    rw [r, Int.sub_ediv_of_dvd _ h, Int.mul_ediv_cancel_left _ k0]; ring
  simp only [b, dvd, h, not_true, false_or, true_and]
  generalize (n - (a - a / n * n)) / (a / n + 1) + 1 = b
  by_cases le : b ^ 2 ≤ 4 * n
  · rw [if_yes le, if_no fun c => by have := c.1; zify at le; omega]
  have D : (b ^ 2 - 4 * n : ℤ) = (b ^ 2 - 4 * n : ℕ) := by rw [Nat.cast_sub (by omega)]; simp
  have : (b ^ 2 - 4 * n).sqrt ≤ b := (Nat.sqrt_le_sqrt (Nat.sub_le ..)).trans (Nat.sqrt_eq' b).le
  rw [if_no le, D, Int.toNat_natCast]
  by_cases sq : (b ^ 2 - 4 * n).sqrt ^ 2 = b ^ 2 - 4 * n
  · rw [if_no (not_not.2 sq), if_yes ⟨by omega, by exact_mod_cast sq⟩]
    congr 2; omega
  · rw [if_yes sq, if_no fun c => sq (by exact_mod_cast c.2)]

/-! ## D -/

theorem E {n : ℕ} (h : n ≠ 0) : Sp80056b.E ℝ n = E n := by
  have ⟨l, u⟩ := And.intro Real.log_two_gt_d9 Real.log_two_lt_d9
  have cbrt {x : ℝ} (hx : 0 < x) : Sp80056b.cbrt x = x ^ (1 / 3 : ℝ) := by
    change 2 ^ (Real.logb 2 x / ((3 : ℕ) : ℝ)) = _
    rw [div_eq_mul_one_div, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hx, Nat.cast_ofNat]
  have x0 : 0 < n * Real.log 2 := by positivity
  have x1 : Real.log (n * Real.log 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one x0 fun e => by
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [show n = 1 by omega] at e; norm_num at e; linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  change (((1923 : ℕ) : ℝ) / (1000 : ℕ) * Sp80056b.cbrt (n * Real.log (2 : ℕ)) *
    Sp80056b.cbrt (Real.log (n * Real.log (2 : ℕ)) ^ 2) - (469 : ℕ) / (100 : ℕ)) / Real.log (2 : ℕ) = _
  rw [Nat.cast_ofNat (n := 2), cbrt x0, cbrt (by positivity), Mathematics.E]
  norm_num

/-- The texts round a tie in opposite directions. -/
theorem estimate {n : ℕ} (h : n ≠ 0) (tie : ∀ k : ℤ, Mathematics.E n ≠ 8 * k - 4) : Sp80056b.estimate ℝ n = ES n := by
  change 8 * ⌈Sp80056b.E ℝ n / (8 : ℕ) - (1 : ℕ) / (2 : ℕ)⌉ = _
  rw [E h, ES]
  refine congrArg _ (eq_of_forall_le_iff fun k => ?_)
  rw [le_round_iff, Int.le_ceil_iff]
  push_cast
  exact ⟨fun _ => by linarith, fun h => by linarith [lt_of_le_of_ne h (tie k).symm]⟩

theorem le_ES {s : ℕ} (h : 112 ≤ s ∧ s ≤ 256) (n : ℕ) : s ≤ Sp80056b.ES ℝ n ↔ Adequate s n := by
  rw [Sp80056b.ES]
  split
  · rename_i v hv
    have : ∀ x ∈ Sp80056b.table2, x.2 = strength x.1 := by decide
    obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 hv
    have := this (n, v) (by simp [e])
    simp only [Adequate] at *; omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 19, (s + 7) / 8 = 14 + i := ⟨⟨(s + 7) / 8 - 14, by omega⟩, by simp; omega⟩
  change (s : ℤ) ≤ 8 * ⌈Sp80056b.E ℝ n / (8 : ℕ) - (1 : ℕ) / (2 : ℕ)⌉ ↔ _
  rw [Adequate, le_strength_iff h, ES, show ∀ k : ℤ, s ≤ 8 * k ↔ 14 + i ≤ k by omega,
    show ∀ k : ℤ, s ≤ 8 * k ↔ 14 + i ≤ k by omega, le_round_iff, Int.le_ceil_iff]
  push_cast
  rcases eq_or_ne n 0 with rfl | n0
  · have l := Real.log_two_gt_d9
    have : Sp80056b.E ℝ 0 < 0 := by
      refine div_neg_of_neg_of_pos ?_ (Real.log_pos (by change (1 : ℝ) < (2 : ℕ); norm_num))
      change ((1923 : ℕ) : ℝ) / (1000 : ℕ) * 2 ^ (Real.logb 2 ((0 : ℕ) * _) / _) *
        2 ^ (Real.logb 2 (Real.log ((0 : ℕ) * _) ^ 2) / _) - (469 : ℕ) / (100 : ℕ) < 0
      norm_num
    have := E_lt_of_le_one zero_le_one
    have := i.val.cast_nonneg (α := ℝ)
    constructor <;> intro <;> linarith
  · rw [E n0]
    exact ⟨fun _ => by linarith, fun _ => by linarith [lt_of_le_of_ne (by linarith) (E_ne i n).symm]⟩

theorem adequate (s n : ℕ) : Sp80056b.adequate ℝ s n ↔ (112 ≤ s ∧ s ≤ 256) ∧ Adequate s n := by
  rw [Sp80056b.adequate]
  by_cases h : 112 ≤ s ∧ s ≤ 256 <;> simp [h, ← le_ES]

theorem approved (n : ℕ) : Sp80056b.approved n ↔ ApprovedLength n := by simp [Sp80056b.approved]

/-! ## 6.2 -/

theorem inRange (e : ℕ) : Sp80056b.inRange e ↔ Exponent e := by simp [Sp80056b.inRange]

theorem apart (k p q : ℕ) : Sp80056b.apart (2 * k) p q ↔ 2 ^ (2 * k) < (2 ^ 100 * (p - q : ℤ)) ^ 2 := by
  rw [Sp80056b.apart, decide_eq_true_eq, Nat.mul_div_cancel_left _ two_pos, pow_mul', ← sq_abs (2 ^ 100 * _ : ℤ),
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, abs_mul, mul_comm |_|]
  zify; simp

theorem large (k d : ℕ) : 2 ^ (2 * k / 2) < d ↔ 2 ^ (2 * k) < d ^ 2 := by
  rw [Nat.mul_div_cancel_left _ two_pos, pow_mul', pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]

theorem sized {k : ℕ} (h : 0 < k) (p : ℕ) : 2 ^ (2 * k - 1) < p ^ 2 ∧ p < 2 ^ (2 * k / 2) ↔ Sized (2 * k) p := by
  rw [Sized, Nat.mul_div_cancel_left _ two_pos, pow_mul' 2 2 k,
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← pow_mul',
    ← Nat.two_pow_pred_mul_two (w := 2 * k) (by omega)]
  omega

theorem criteria {k : ℕ} (h : 0 < k) (e d p q : ℕ) :
    Sp80056b.criteria (2 * k) e d p q ↔ Exponent e ∧ Factors (2 * k) e p q ∧ Exponents (2 * k) e d p q := by
  simp only [Sp80056b.criteria, decide_eq_true_eq, inRange, sized h, apart, large, inv, inverse_eq_some, Factors,
    Exponents, lambda, mul_comm d]
  tauto

theorem Valid (n e d p q : ℕ) : Sp80056b.Valid n e d p q ↔ Valid n e d p q := by
  rw [Sp80056b.Valid, Sp80056bSecond.Valid, len]
  by_cases h : Sp80056bSecond.len n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, Sp80056bSecond.len n = 2 * k := ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
    rw [hk, criteria (by unfold Sp80056bSecond.len at hk; omega)]; tauto
  · tauto

/-- The keys of the first text as keys of the second. -/
abbrev pub (P : Rfc8017.PublicKey) : Sp80056bSecond.PublicKey := ⟨P.n, P.e⟩

abbrev priv : Sp80056b.PrivateKey → Sp80056bSecond.PrivateKey
  | .basic K => .basic K.n K.d
  | .primeFactor K => .primeFactor K.p K.q K.d
  | .crt K => .crt K.n K.e K.d K.p K.q K.dP K.dQ K.qInv

abbrev format : Sp80056b.PrivateKey → Format
  | .basic _ => .basic
  | .primeFactor _ => .primeFactor
  | .crt _ => .crt

theorem modulus (K : Sp80056b.PrivateKey) : K.n = (priv K).n := by cases K <;> rfl

theorem KeyPair (P p q K) : Sp80056b.KeyPair P p q K ↔
    Sp80056bSecond.Valid P.n P.e (priv K).d p q ∧ (format K).key P.e (priv K).d p q = some (priv K) := by
  have n {d} (v : Sp80056bSecond.Valid P.n P.e d p q) : p * q = P.n := v.2.2.2.2.2.1.symm
  cases K <;> simp only [Sp80056b.KeyPair, Valid, inv, Format.key, PrivateKey.d, Subtype.ext_iff, Option.map_eq_some_iff,
    Option.some.injEq, PrivateKey.basic.injEq, PrivateKey.primeFactor.injEq, PrivateKey.crt.injEq] <;> grind

/-! ## 6.3 -/

/-- A result without the name of the error. -/
def kept {α : Type} (x : Outcome α) : IfEnds (Option α) := x.run.map (·.toOption)

theorem kept_bind {α β : Type} (x : Outcome α) (f : α → Outcome β) :
    kept (x >>= f) = (kept x).bind (·.elim (some none) fun a => kept (f a)) := by
  rcases x with _ | _ | _ <;> rfl

theorem kept_lift {α : Type} (x : Except Indication α) : kept (monadLift x) = some x.toOption := rfl

theorem toOption_orElse {α : Type} (x : Option α) (e) : (orElse x e).toOption = x := by cases x <;> rfl

theorem toOption_require (p : Prop) [Decidable p] (e) : (require p e).toOption = if p then some () else none := by
  unfold require; split <;> rfl

theorem toOption_sizes (s n : ℕ) (b : Bool) :
    (sizes s n b).toOption = if Sp80056b.adequate ℝ s n ∧ b then some () else none := by
  simp only [adequate, and_assoc (c := b = true), ← sizes_eq_ok]
  cases sizes s n b <;> simp [Except.toOption]

/-- A loop that makes the same attempts, and ends only if the search does. -/
theorem eq_firstKept {α : Type} {attempt : ℕ → Outcome (Option α)} {g : ℕ → IfEnds (Option α)}
    (step : ∀ i, g i = (kept (attempt i)).bind (·.elim (some none) (·.elim (g (i + 1)) (some ∘ some))))
    (ends : ∀ i r, g i = some r → (firstKept attempt i).isSome) (i) : g i = kept (.mk (firstKept attempt i)) := by
  rcases h : firstKept attempt i with _ | r
  · exact Option.eq_none_iff_forall_ne_some.2 fun r e => by simpa [h] using ends i r e
  obtain ⟨j, hj, a, b⟩ := (firstKept_iff ..).1 h
  clear h
  induction hj using Nat.decreasingInduction with
  | self => rw [step, kept, a]; cases r <;> rfl
  | of_succ k lt ih => rw [step, kept, b k le_rfl lt]; exact ih fun m hm => b m (by omega)

theorem isSome_firstKept {α : Type} {attempt : ℕ → Outcome (Option α)} {i x} (h : kept (attempt i) = some x)
    (next : x = some none → (firstKept attempt (i + 1)).isSome) : (firstKept attempt i).isSome := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [firstKept, e]
  rcases y with _ | _ | _
  exacts [rfl, next rfl, rfl]

theorem kept_attempt (nBits source primes i) : kept (attempt nBits source primes i) =
    (source.exponent i).elim (some none) fun e => (primes i e).map (·.map fun (p, q) =>
      ((Sp80056b.inv e ((p - 1).lcm (q - 1))).filter (2 ^ nBits < · ^ 2)).map (e, ·, p, q)) := by
  simp only [attempt, inv]
  cases source.exponent i
  · rfl
  · rename_i e
    change kept (monadLift (primes i e) >>= _) = Option.map _ (primes i e)
    rcases primes i e with _ | _ | _ <;> rfl

abbrev values (v : Sp80056b.Values) : ℕ × ℕ × ℕ × ℕ := (v.e, v.d, v.p, v.q)

/-- What FIPS 186 ensures, and the texts differ without it. -/
def Invertible (e : ℕ) (primes : Sp80056b.Primes) : Prop :=
  ∀ i p q, primes i = some (some (p, q)) → (inverse e (lambda p q)).isSome

theorem invertible {n e primes} (hn : 3 ≤ n) (h : ∀ i p q, primes i = some (some (p, q)) → Factors n e p q) :
    Invertible e primes := fun i p q hp => by
  obtain ⟨a, b, -, c⟩ := h i p q hp
  have := Nat.pow_le_pow_right two_pos hn
  have ⟨a, b⟩ : 2 < p ∧ 2 < q := ⟨by nlinarith [a.1], by nlinarith [b.1]⟩
  have := Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left (p - 1) (q - 1))
  obtain ⟨d, hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime c (by unfold lambda; omega)
  exact Option.isSome_iff_exists.2 ⟨d, inverse_eq_some.2 hd⟩

theorem repeat₁ (k : ℕ) (e : Positive) {primes} (h : Invertible e primes) (j) :
    (Sp80056b.rsakpg1.repeat (2 * k) e primes j).map (·.map values) =
      kept (.mk (firstKept (attempt (2 * k) (.fixed e) fun i _ => primes i) j)) := by
  refine eq_firstKept (g := fun j => (Sp80056b.rsakpg1.repeat (2 * k) e primes j).map (·.map values)) (fun j => ?_)
    (fun j r e' => ?_) j
  · rw [Sp80056b.rsakpg1.repeat, kept_attempt]
    rcases hp : primes j with _ | _ | ⟨p, q⟩
    iterate 2 simp [Source.exponent]
    have := h j p q hp
    simp only [Source.exponent, Option.elim, Option.map_some, Option.bind_some, bind]
    split <;> rename_i hi
    · simp [← inv, lambda, hi] at this
    · split_ifs with c <;> simp at c
      · simp [hi, ← large, Option.filter, c.not_gt]
      · simp [hi, ← large, Option.filter, c]
  · obtain ⟨r, e', -⟩ := Option.map_eq_some_iff.1 e'
    refine Sp80056b.rsakpg1.repeat.partial_correctness (2 * k) e primes (motive := fun j _ =>
      (firstKept (attempt (2 * k) (.fixed e) fun i _ => primes i) j).isSome) (fun f ih j r e' => ?_) j r e'
    obtain ⟨x, hp, e'⟩ := Option.bind_eq_some_iff.1 e'
    refine isSome_firstKept (by rw [kept_attempt]; simp only [Source.exponent, Option.elim, hp]; rfl) fun z => ?_
    rcases x with _ | ⟨p, q⟩
    · cases z
    have := h j p q hp
    simp only at e'
    split at e' <;> rename_i hi
    · simp [← inv, lambda, hi] at this
    · split_ifs at e' with c
      · exact ih _ _ e'
      · simp [hi, ← large] at z c; omega

/-- The exponents of the first text as those of the second. -/
def draws {eBits : ℕ} (h : 0 < eBits) (RBG : Sp80056b.Exponents eBits) (i : ℕ) : Option (OddOfLength eBits) :=
  (RBG i).map fun ⟨e, he⟩ => ⟨e, he.1, (odd_of_length_iff h).2 he.2⟩

theorem repeat₂ (k : ℕ) {eBits} (h : 0 < eBits) (RBG : Sp80056b.Exponents eBits) (primes j) :
    (Sp80056b.rsakpg2.repeat (2 * k) RBG primes j).map (·.map values) =
      kept (.mk (firstKept (attempt (2 * k) (.random _ (draws h RBG)) fun i e => primes e i) j)) := by
  refine eq_firstKept (g := fun j => (Sp80056b.rsakpg2.repeat (2 * k) RBG primes j).map (·.map values)) (fun j => ?_)
    (fun j r e' => ?_) j
  · rw [Sp80056b.rsakpg2.repeat, kept_attempt]
    rcases he : RBG j with _ | ⟨e, _⟩
    · simp [Source.exponent, draws, he]
    rcases hp : primes e j with _ | _ | ⟨p, q⟩
    iterate 2 simp [Source.exponent, draws, he, hp]
    simp only [Source.exponent, draws, he, hp, Option.elim, Option.map_some, Option.bind_some, bind]
    split <;> rename_i hi
    · simp [hi]
    · split_ifs with c <;> simp at c
      · simp [hi, ← large, Option.filter, c.not_gt]
      · simp [hi, ← large, Option.filter, c]
  · obtain ⟨r, e', -⟩ := Option.map_eq_some_iff.1 e'
    refine Sp80056b.rsakpg2.repeat.partial_correctness (2 * k) RBG primes (motive := fun j _ =>
      (firstKept (attempt (2 * k) (.random _ (draws h RBG)) fun i e => primes e i) j).isSome) (fun f ih j r e' => ?_) j r e'
    rcases he : RBG j with _ | ⟨e, _⟩
    · exact isSome_firstKept (x := none) (by simp [kept_attempt, Source.exponent, draws, he]) nofun
    rw [he] at e'
    obtain ⟨x, hp, e'⟩ := Option.bind_eq_some_iff.1 e'
    refine isSome_firstKept (by simp only [kept_attempt, Source.exponent, draws, he, Option.map_some, Option.elim, hp]; rfl)
      fun z => ?_
    rcases x with _ | ⟨p, q⟩
    · cases z
    simp only at e'
    split at e' <;> rename_i hi
    · exact ih _ _ e'
    · split_ifs at e' with c
      · exact ih _ _ e'
      · simp [hi, ← large] at z c; omega

theorem consistent (P d m h) : Sp80056b.consistent P d m h ↔ Consistent P.n P.e d m := by
  simp only [Sp80056b.consistent, decide_eq_true_eq, Consistent, Inner, power_eq, powMod_eq]; omega

/-- The choice of `m` as a function of `n`. -/
def choice (m : Sp80056b.Choice) (n : ℕ) : ℕ := if h : 4 ≤ n then m n h else 0

theorem passes (v : Sp80056b.Values) (m) : v.passes m ↔ Consistent (v.p * v.q) v.e v.d (choice m (v.p * v.q)) := by
  rw [choice, dif_yes (Nat.mul_le_mul v.two_le.1 v.two_le.2)]
  exact consistent v.publicKey _ _ (m _ _).2

theorem generate_eq {s n source F primes m} {g : IfEnds (Option Sp80056b.Values)}
    (h : source.InRange → g.map (·.map values) = kept (.mk (firstKept (attempt n source primes)))) :
    kept (generate s n source F primes (choice m)) = if Sp80056b.adequate ℝ s n ∧ source.InRange then
      g.map (·.bind fun v => (F.key v.e v.d v.p v.q).bind fun K => if v.passes m then some (pub v.publicKey, K) else none)
    else some none := by
  rw [generate, kept_bind, kept_lift, toOption_sizes]
  split_ifs with c
  swap
  · rfl
  simp only [Option.bind_some, Option.elim, kept_bind, ← h c.2, kept_lift, toOption_orElse, toOption_require, passes]
  rcases g with _ | _ | v
  iterate 2 rfl
  simp only [Option.map_some, Option.bind_some]
  cases F.key v.e v.d v.p v.q
  · rfl
  · split_ifs <;> simp only [Option.bind_some, *]; rfl

theorem generate_refuses {s n source F primes m} (h : ¬(Sp80056b.adequate ℝ s n ∧ source.InRange)) :
    kept (generate s n source F primes m) = some none := by
  rw [generate, kept_bind, kept_lift, toOption_sizes, if_no h]; rfl

/-- The steps after the loop, in the three formats. -/
abbrev finish (m : Sp80056b.Choice) (F : Format) (v : Sp80056b.Values) :=
  (F.key v.e v.d v.p v.q).bind fun K => if v.passes m then some (pub v.publicKey, K) else none

theorem finish_eq (m) (g : IfEnds (Option Sp80056b.Values)) :
    g.map (·.bind (finish m .basic)) = ((· >>= (·.basic m)) <$> g).map (·.map fun (P, K) => (pub P, priv (.basic K))) ∧
    g.map (·.bind (finish m .primeFactor)) =
      ((· >>= (·.primeFactor m)) <$> g).map (·.map fun (P, K) => (pub P, priv (.primeFactor K))) ∧
    g.map (·.bind (finish m .crt)) = ((· >>= (·.crt m)) <$> g).map (·.map fun (P, K) => (pub P, priv (.crt K))) := by
  rcases g with _ | _ | v
  iterate 2 exact ⟨rfl, rfl, rfl⟩
  cases hi : inverse v.q v.p <;> cases hv : v.passes m <;>
    simp [finish, Format.key, Sp80056b.Values.basic, Sp80056b.Values.primeFactor, Sp80056b.Values.crt, inv, hi, hv,
      Sp80056b.Values.publicKey, Sp80056b.product]

section
variable (s k e : ℕ) {primes : Sp80056b.Primes} (h : Invertible e primes) (m : Sp80056b.Choice)
include h

theorem rsakpg1 (F) : kept (generate s (2 * k) (.fixed e) F (fun i _ => primes i) (choice m)) =
    (Sp80056b.rsakpg1 ℝ s (2 * k) e primes).map (·.bind (finish m F)) := by
  have range : (Source.fixed e).InRange = Sp80056b.inRange e := rfl
  rw [Sp80056b.rsakpg1]
  split_ifs with a r
  · rw [generate_eq fun _ => repeat₁ k ⟨e, _⟩ h 0, if_yes ⟨a, range ▸ r⟩]
  · exact generate_refuses fun c => r (range ▸ c.2)
  · exact generate_refuses fun c => a c.1

theorem rsakpg1_basic : kept (generate s (2 * k) (.fixed e) .basic (fun i _ => primes i) (choice m)) =
    (Sp80056b.rsakpg1_basic ℝ s (2 * k) e primes m).map (·.map fun (P, K) => (pub P, priv (.basic K))) :=
  (rsakpg1 s k e h m _).trans (finish_eq ..).1

theorem rsakpg1_prime_factor : kept (generate s (2 * k) (.fixed e) .primeFactor (fun i _ => primes i) (choice m)) =
    (Sp80056b.rsakpg1_prime_factor ℝ s (2 * k) e primes m).map (·.map fun (P, K) => (pub P, priv (.primeFactor K))) :=
  (rsakpg1 s k e h m _).trans (finish_eq ..).2.1

theorem rsakpg1_crt : kept (generate s (2 * k) (.fixed e) .crt (fun i _ => primes i) (choice m)) =
    (Sp80056b.rsakpg1_crt ℝ s (2 * k) e primes m).map (·.map fun (P, K) => (pub P, priv (.crt K))) :=
  (rsakpg1 s k e h m _).trans (finish_eq ..).2.2

end

section
variable (s k : ℕ) {eBits : ℕ} (h : 0 < eBits) (RBG : Sp80056b.Exponents eBits) (primes : ℕ → Sp80056b.Primes)
  (m : Sp80056b.Choice)

theorem rsakpg2 (F) : kept (generate s (2 * k) (.random _ (draws h RBG)) F (fun i e => primes e i) (choice m)) =
    (Sp80056b.rsakpg2 ℝ s (2 * k) eBits RBG primes).map (·.bind (finish m F)) := by
  rw [Sp80056b.rsakpg2]
  split_ifs with a r
  · rw [generate_eq fun _ => repeat₂ k h RBG primes 0, if_yes ⟨a, decide_eq_true r⟩]
  · exact generate_refuses fun c => r (of_decide_eq_true c.2)
  · exact generate_refuses fun c => a c.1

theorem rsakpg2_basic : kept (generate s (2 * k) (.random _ (draws h RBG)) .basic (fun i e => primes e i) (choice m)) =
    (Sp80056b.rsakpg2_basic ℝ s (2 * k) eBits RBG primes m).map (·.map fun (P, K) => (pub P, priv (.basic K))) :=
  (rsakpg2 s k h RBG primes m _).trans (finish_eq ..).1

theorem rsakpg2_prime_factor :
    kept (generate s (2 * k) (.random _ (draws h RBG)) .primeFactor (fun i e => primes e i) (choice m)) =
    (Sp80056b.rsakpg2_prime_factor ℝ s (2 * k) eBits RBG primes m).map
      (·.map fun (P, K) => (pub P, priv (.primeFactor K))) :=
  (rsakpg2 s k h RBG primes m _).trans (finish_eq ..).2.1

theorem rsakpg2_crt : kept (generate s (2 * k) (.random _ (draws h RBG)) .crt (fun i e => primes e i) (choice m)) =
    (Sp80056b.rsakpg2_crt ℝ s (2 * k) eBits RBG primes m).map (·.map fun (P, K) => (pub P, priv (.crt K))) :=
  (rsakpg2 s k h RBG primes m _).trans (finish_eq ..).2.2

end

/-! ## 6.4 -/

abbrev recovery {n : Positive} : Sp80056b.Method n → Recovery n
  | .probabilistic g => .probabilistic fun i => g (1 + i)
  | .deterministic => .deterministic

theorem RecoverPrimeFactors (n e d : Positive) (M) : Sp80056b.RecoverPrimeFactors n e d M = (recovery M).factors e d := by
  cases M
  exacts [probabilistic .., deterministic ..]

/-- Whether the pair is found valid. -/
def verdict (x : Outcome Unit) : IfEnds Bool := (kept x).map (·.isSome)

theorem step₅ {k : ℕ} (h : 0 < k) (p : ℕ) :
    (p ^ 2 < 2 * (2 ^ (2 * k / 2 - 1)) ^ 2 ∨ p > 2 ^ (2 * k / 2) - 1) ↔ ¬Sized (2 * k) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [sized_two_mul, Nat.mul_div_cancel_left _ two_pos, show 2 ^ (2 * (k + 1)) = 4 * (2 ^ k) ^ 2 by ring]
  have := Nat.two_pow_pos (k + 1)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; omega

theorem checkFactors (test) {k : ℕ} (h : 0 < k) (e d p q) : Sp80056b.checkFactors test (2 * k) e d p q =
    if Factors (2 * k) e p q then
      (test p).bind fun a => if a then (test q).map (· && Exponents (2 * k) e d p q) else some false
    else some false := by
  simp only [Sp80056b.checkFactors, step₅ h, apart, Factors, gcd_lambda_iff, large, eq_comm (a := 1),
    ← and_assoc (c := _ = 1)]
  split_ifs <;> try first | rfl | tauto
  rcases test p with _ | _ | _ <;> rcases test q with _ | _ | _ <;> rfl

theorem verdict_validate (s nBits I P K test R) : verdict (validate s nBits I P K test R) =
    if (Sp80056b.adequate ℝ s nBits ∧ I.InRange P.e) ∧ I.Met P.e K ∧ (∀ n ∈ K.moduli, n = P.n) ∧
        Sp80056b.checkLength nBits P.n then
      (K.factors P R).elim (some false) fun (p, q) =>
        (Sp80056b.checkFactors test nBits P.e K.d p q).map (· && K.Components P.e)
    else some false := by
  have length : Sp80056b.checkLength nBits P.n ↔ Sp80056bSecond.len P.n = nBits ∧ nBits % 2 = 0 := by
    simp [Sp80056b.checkLength, len, Sp80056bSecond.len]; omega
  have lift (w) : kept (monadLift (test w)) = (test w).map some := by cases test w <;> rfl
  simp only [verdict, validate, kept_bind, kept_lift, toOption_sizes, toOption_require, toOption_orElse, length,
    Option.bind_some, lift]
  by_cases a : Sp80056b.adequate ℝ s nBits ∧ I.InRange P.e
  swap
  · simp only [a, false_and, ite_false]; rfl
  by_cases c : I.Met P.e K ∧ (∀ n ∈ K.moduli, n = P.n) ∧ Sp80056bSecond.len P.n = nBits ∧ nBits % 2 = 0
  swap
  · simp only [a, c, and_false, ite_false]; rfl
  rw [if_yes a, if_yes c, if_yes ⟨a, c⟩]
  rcases K.factors P R with _ | ⟨p, q⟩
  · rfl
  obtain ⟨k, rfl⟩ : ∃ k, nBits = 2 * k := ⟨nBits / 2, by omega⟩
  simp only [Option.elim, checkFactors test (k := k) (by have := c.2.2.1; unfold Sp80056bSecond.len at this; omega)]
  by_cases f : Factors (2 * k) P.e p q
  swap
  · simp only [if_no f]; rfl
  simp only [if_yes f]
  rcases test p with _ | _ | _ <;> rcases test q with _ | _ | _ <;> try rfl
  exact congrArg some (Bool.eq_iff_iff.2 (by
    simp only [Option.isSome_ite, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]))

section
variable (test : Fips186.Test) (s nBits x : ℕ) (P : Rfc8017.PublicKey)

theorem revalidate (I K R m h) :
    Sp80056b.revalidate P (priv K).d m (verdict (validate s nBits I (pub P) (priv K) test R)) h =
      verdict (revalidate s nBits I (pub P) (priv K) test m R) := by
  simp only [Sp80056b.revalidate, consistent, verdict, Sp80056bSecond.revalidate, kept_bind, kept_lift,
    toOption_require]
  split_ifs <;> rfl

theorem basic (K : Sp80056b.Basic) (M) (I : Intended) :
    verdict (validate s nBits I (pub P) (priv (.basic K)) test (recovery M)) =
      if (Sp80056b.adequate ℝ s nBits ∧ I.InRange P.e) ∧ I.Met P.e (priv (.basic K)) then K.check test nBits P M
      else some false := by
  simp only [verdict_validate, Sp80056b.Basic.check, PrivateKey.moduli, PrivateKey.factors, PrivateKey.Components,
    PrivateKey.d, RecoverPrimeFactors, List.forall_mem_singleton, Subtype.val_inj, Bool.and_true, Option.map_id',
    eq_comm (a := K.n)]
  rcases (recovery M).factors P.e K.d with _ | ⟨p, q⟩ <;> simp only [Option.filter] <;>
    split_ifs <;> first | rfl | tauto | simp_all

theorem primeFactor (K : Sp80056b.PrimeFactor) (I : Intended) :
    verdict (validate s nBits I (pub P) (priv (.primeFactor K)) test) =
      if (Sp80056b.adequate ℝ s nBits ∧ I.InRange P.e) ∧ I.Met P.e (priv (.primeFactor K)) then K.check test nBits P
      else some false := by
  simp only [verdict_validate, Sp80056b.PrimeFactor.check, PrivateKey.moduli, PrivateKey.factors, PrivateKey.Components,
    PrivateKey.d, List.forall_mem_singleton, Bool.and_true, Option.map_id', eq_comm (b := P.n.val)]
  split_ifs <;> first | rfl | tauto

theorem crt (K : Sp80056b.CRT) (I : Intended) :
    verdict (validate s nBits I (pub P) (priv (.crt K)) test) =
      if (Sp80056b.adequate ℝ s nBits ∧ I.InRange P.e) ∧ I.Met P.e (priv (.crt K)) then K.check test nBits P.e P
      else some false := by
  simp only [verdict_validate, Sp80056b.CRT.check, PrivateKey.moduli, PrivateKey.factors, PrivateKey.Components,
    PrivateKey.d, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, eq_comm (b := P.n.val),
    Subtype.val_inj, eq_comm (a := 1), ProperInverse]
  split_ifs <;> try first | rfl | tauto
  simp only [Option.elim]
  rcases Sp80056b.checkFactors test nBits P.e K.d K.p K.q with _ | _ | _
  iterate 2 rfl
  exact congrArg some (by simp only [Bool.true_and, decide_eq_decide]; tauto)

/-- Compares the steps 1 and 2. -/
local macro "steps" : tactic => `(tactic| (
  simp only [Intended.InRange, Intended.Met, inRange, len, decide_eq_true_eq, Subtype.val_inj, and_true]
  split_ifs <;> first | rfl | tauto | omega | grind))

theorem rsakpv1_basic (K M) : Sp80056b.rsakpv1_basic ℝ test s nBits x P K M =
    verdict (validate s nBits (.value x) (pub P) (priv (.basic K)) test (recovery M)) := by
  rw [basic, Sp80056b.rsakpv1_basic]; steps

theorem rsakpv1_prime_factor (K) : Sp80056b.rsakpv1_prime_factor ℝ test s nBits x P K =
    verdict (validate s nBits (.value x) (pub P) (priv (.primeFactor K)) test) := by
  rw [primeFactor, Sp80056b.rsakpv1_prime_factor]; steps

theorem rsakpv1_crt (K) : Sp80056b.rsakpv1_crt ℝ test s nBits x P K =
    verdict (validate s nBits (.value x) (pub P) (priv (.crt K)) test) := by
  rw [crt, Sp80056b.rsakpv1_crt]; steps

theorem rsakpv2_basic (K M) : Sp80056b.rsakpv2_basic ℝ test s nBits x P K M =
    verdict (validate s nBits (.length x) (pub P) (priv (.basic K)) test (recovery M)) := by
  rw [basic, Sp80056b.rsakpv2_basic]; steps

theorem rsakpv2_prime_factor (K) : Sp80056b.rsakpv2_prime_factor ℝ test s nBits x P K =
    verdict (validate s nBits (.length x) (pub P) (priv (.primeFactor K)) test) := by
  rw [primeFactor, Sp80056b.rsakpv2_prime_factor]; steps

theorem rsakpv2_crt (K) : Sp80056b.rsakpv2_crt ℝ test s nBits x P K =
    verdict (validate s nBits (.length x) (pub P) (priv (.crt K)) test) := by
  rw [crt, Sp80056b.rsakpv2_crt]; steps

theorem basic_pkv (K M) : Sp80056b.basic_pkv ℝ test s nBits P K M =
    verdict (validate s nBits .unknown (pub P) (priv (.basic K)) test (recovery M)) := by
  rw [basic, Sp80056b.basic_pkv]; steps

theorem prime_factor_pkv (K) : Sp80056b.prime_factor_pkv ℝ test s nBits P K =
    verdict (validate s nBits .unknown (pub P) (priv (.primeFactor K)) test) := by
  rw [primeFactor, Sp80056b.prime_factor_pkv]; steps

theorem crt_pkv (K) : Sp80056b.crt_pkv ℝ test s nBits P K =
    verdict (validate s nBits .unknown (pub P) (priv (.crt K)) test) := by
  rw [crt, Sp80056b.crt_pkv]; steps

end

/-! ## 7 -/

/-- A number or a string without its bound or length. -/
abbrev number {n : ℕ} (x : Option (Fin n)) : Option ℕ := x.map (·.val)
abbrev string {α : Type} {n : ℕ} (x : Option (Vector α n)) : Option (List α) := x.map (·.toList)

theorem inner (n m : ℕ) : 1 < m ∧ m < n - 1 ↔ Inner n m := by unfold Inner; omega

theorem RSAEP (P m) : Sp80056b.RSAEP P m = (RSAEP (pub P) m).toOption := by
  simp only [Sp80056b.RSAEP, Sp80056bSecond.RSAEP, inner]
  split_ifs <;> rfl

theorem RSADP (K c) : number (Sp80056b.RSADP K c) = number (RSADP (priv K) c).toOption := by
  rw [Sp80056bSecond.RSADP]
  rcases K with K | K | K <;> simp only [Sp80056b.RSADP, Sp80056b.Basic.RSADP, Sp80056b.PrimeFactor.RSADP,
    Sp80056b.CRT.RSADP, inner] <;> split_ifs <;> try first | rfl | contradiction
  simp only [number, Except.toOption, Option.map_some, power_eq, powMod_eq, coe_mod]
  rfl

theorem onStrings {n n' : ℕ} (h : n = n') {x : Option (Fin n)} {f : ℕ → Except Indication (Fin n')} {X : Bytes}
    (e : number x = number (f (Sp80056bSecond.BS2I X)).toOption) :
    string (x.bind fun c : Fin n => some (Sp80056b.I2BS c _ (Sp80056b.lt_nLen c))) = string (onStrings f X).toOption := by
  subst h
  rw [Option.map_injective Fin.val_injective e, Sp80056bSecond.onStrings]
  cases f _
  · rfl
  · simp only [Except.toOption, Except.map, Option.map_some, Option.bind_some, I2BS, Option.some.injEq]
    congr!; exact funext nLen

/-- The outputs of the generator, with the length in the form of the second text. -/
def strings {n : ℕ} (random : ℕ → RBG (Sp80056b.nLen n)) (i : ℕ) : RBG (Sp80056bSecond.nLen n) :=
  (random i).map (·.cast (nLen n))

abbrev both {n : ℕ} (x : Vector Byte n × Vector Byte n) : Bytes × Bytes := (x.1, x.2)

theorem GENERATE (P random) : (Sp80056b.RSASVE.GENERATE P random).map (·.map both) =
    (kept (RSASVE.GENERATE (pub P) (strings random))).map (·.map both) := by
  let attempt (i) : Outcome _ := do
    let Z ← orElse (strings random i) .randomBitsFailure
    return (Sp80056bSecond.onStrings (Sp80056bSecond.RSAEP (pub P)) Z).toOption.map (Z, ·)
  have C (Z : Bytes) := onStrings rfl (X := Z) (congrArg number (RSAEP P _))
  have step (i) : kept (attempt i) = some ((random i).map fun Z : Vector _ _ =>
      (Sp80056bSecond.onStrings (Sp80056bSecond.RSAEP (pub P)) Z).toOption.map (Z.cast (nLen _), ·)) := by
    simp only [attempt, strings]; cases random i <;> rfl
  have refuses (Z : Bytes) : (Sp80056bSecond.onStrings (Sp80056bSecond.RSAEP (pub P)) Z).toOption = none ↔
      ¬(1 < Sp80056bSecond.BS2I Z ∧ Sp80056bSecond.BS2I Z < P.n - 1) := by
    have := C Z
    rw [Sp80056b.RSAEP] at this
    split_ifs at this with c <;> cases h : (Sp80056bSecond.onStrings _ Z).toOption <;> simp_all
  have loop := eq_firstKept (attempt := attempt) (g := fun i => (Sp80056b.RSASVE.GENERATE.loop P.n random i).map
    (·.bind fun Z => (Sp80056bSecond.onStrings (Sp80056bSecond.RSAEP (pub P)) Z).toOption.map (Z.cast (nLen _), ·)))
    (fun i => ?_) (fun i r e => ?_) 0
  · rw [show kept (RSASVE.GENERATE (pub P) (strings random)) = _ from loop.symm, Sp80056b.RSASVE.GENERATE]
    rcases Sp80056b.RSASVE.GENERATE.loop P.n random 0 with _ | _ | Z
    iterate 2 rfl
    have := C Z
    simp only [BS2I, bind, Option.bind_some, Option.map_some]
    cases h₁ : Sp80056b.RSAEP P _ <;> cases h₂ : (Sp80056bSecond.onStrings _ Z.toList).toOption <;>
      simp_all [both, Vector.toList_cast]
  · rw [Sp80056b.RSASVE.GENERATE.loop, step]
    rcases random i with _ | Z
    · rfl
    simp only [BS2I, ← refuses, Option.map_some, Option.bind_some, Option.elim]
    cases h : (Sp80056bSecond.onStrings _ Z.toList).toOption <;> simp [h]
  · obtain ⟨r, e, -⟩ := Option.map_eq_some_iff.1 e
    refine Sp80056b.RSASVE.GENERATE.loop.partial_correctness P.n random (motive := fun i _ => (firstKept attempt i).isSome)
      (fun f ih i r e => isSome_firstKept (step i) fun z => ?_) i r e
    rcases h : random i with _ | Z <;> simp only [h] at e z
    · cases z
    · rw [BS2I, if_yes ((refuses Z).1 (by simpa using z))] at e
      exact ih _ _ e

theorem RECOVER (K C) : string (Sp80056b.RSASVE.RECOVER K C) = string (RSASVE.RECOVER (priv K) C).toOption := by
  simp only [Sp80056b.RSASVE.RECOVER, RSASVE.RECOVER, ← modulus, ← nLen, ne_eq, dite_not, BS2I]
  split_ifs
  · have := onStrings (modulus K) (X := C) (RSADP K _)
    cases h : Sp80056bSecond.onStrings (Sp80056bSecond.RSADP (priv K)) C <;> rw [h] at this <;> exact this
  · rfl

/-- The first text takes the greatest `max_hash_inputLen`. -/
abbrev masking (hash : Hash) : Masking := ⟨hash, hash.max - 1, by have := hash.sizes; omega⟩

theorem MGF (hash seed k) : Sp80056b.MGF hash seed k = (MGF (masking hash) seed k).toOption := by
  have L := hash.sizes
  have : NeZero hash.L := ⟨by omega⟩
  have T (n hn) : (0 < n → seed.length + 4 < hash.max) → ∃ T, Sp80056b.MGF.T hash seed n hn = some T ∧
      ∀ i (hi : i < hash.L * n) c l b,
        T[i] = (hash.hash (seed ++ (Sp80056bSecond.I2BS 4 ⟨i / hash.L, c⟩).toList) l)[i % hash.L]'b := by
    induction n with
    | zero => exact fun _ => ⟨_, rfl, by omega⟩
    | succ n ih =>
      intro s
      obtain ⟨T, e, hT⟩ := ih (by omega) (by omega)
      refine ⟨_, by rw [Sp80056b.MGF.T, e]; exact dif_no (by simp; omega) .., fun i hi c l b => ?_⟩
      rw [Vector.getElem_append]
      split
      · apply hT
      · obtain ⟨j, rfl⟩ : ∃ j, i = hash.L * n + j := Nat.exists_eq_add_of_le (by omega)
        have lt : j < hash.L := by rw [Nat.mul_succ] at hi; omega
        have ⟨e, e'⟩ : (hash.L * n + j) / hash.L = n ∧ (hash.L * n + j) % hash.L = j := by
          rw [Nat.mul_add_div L.1, Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; simp
        simp only [I2BS, e, e', Nat.add_sub_cancel_left]
  have long (n hn) (z : n ≠ 0) (s : ¬seed.length + 4 < hash.max) : Sp80056b.MGF.T hash seed n hn = none := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    simp [Sp80056b.MGF.T, s]
  have zero : ceilDiv k hash.L = 0 ↔ k = 0 := ⟨fun z => by simpa [z] using le_ceilDiv_mul k hash.L,
    fun z => Nat.le_zero.1 (ceilDiv_le (by omega))⟩
  by_cases c : k ≤ 256 ^ 4 * hash.L ∧ seed.length ≤ hash.max - 1 ∧ (0 < k → seed.length + 4 ≤ hash.max - 1)
  swap
  · rw [show Sp80056bSecond.MGF (masking hash) seed k = .error _ from dif_no c .., Sp80056b.MGF]
    split_ifs <;> try rfl
    rw [long _ _ (by omega) (by omega)]; rfl
  · obtain ⟨mask, hm⟩ : ∃ mask, Sp80056bSecond.MGF (masking hash) seed k = .ok mask := ⟨_, dif_yes c ..⟩
    have g := getElem_MGF hm
    obtain ⟨T, e, hT⟩ := T (ceilDiv k hash.L) (ceilDiv_le (by omega)) (by omega)
    rw [hm, Sp80056b.MGF, dif_no (by omega), if_no (by omega), e]
    refine congrArg some (Vector.ext fun i hi => ?_)
    have : i / hash.L < 256 ^ 4 := (Nat.div_lt_iff_lt_mul L.1).2 (by omega)
    rw [g i hi this (by simp; omega) (Nat.mod_lt _ L.1), getElem_first, Vector.getElem_toList, hT]

theorem toOption_bind {α β : Type} (x : Except Indication α) (f : α → Except Indication β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl

theorem masked {hash seed seed' k k'} {X : Vector Byte k} {X' : Vector Byte k'} (s : seed = seed')
    (e : X.toList = X'.toList) {β β' γ : Type} {φ : β → γ} {ψ : β' → γ} {f g}
    (h : ∀ m Y, (X ^^^ m).toList = Y.toList → (f m).map φ = (g Y).toOption.map ψ) :
    (Sp80056b.MGF hash seed k >>= f).map φ = (masked (masking hash) seed' X' >>= g).toOption.map ψ := by
  obtain rfl : k = k' := by simpa using congrArg List.length e
  obtain rfl := Vector.toList_inj.1 e
  rw [MGF, Sp80056bSecond.masked, s]
  cases Sp80056bSecond.MGF ..
  exacts [rfl, h _ _ rfl]

theorem ENCRYPT (H hash P K A seed h) : string (Sp80056b.RSA_OAEP.ENCRYPT H hash P K A seed h) =
    string (OAEP.ENCRYPT H (masking hash) (pub P) K A seed h).toOption := by
  have ⟨e, L⟩ := And.intro (nLen P.n) H.sizes.1
  simp only [Sp80056b.RSA_OAEP.ENCRYPT, OAEP.ENCRYPT]
  split_ifs <;> try first | rfl | omega
  rcases seed with _ | seed
  · rfl
  refine masked rfl ?_ fun m DB hDB => masked hDB rfl fun m' S hS => ?_
  · simp only [octets, dataBlock, toList_first, Vector.toList_mk]
    rw [List.take_of_length_le (by simp; omega)]
    simp; omega
  · refine onStrings rfl ?_
    rw [RSAEP, BS2I, ← hS, ← hDB]; rfl

theorem carried {HA DB K : Bytes} :
    carried HA DB = some K ↔ DB.take HA.length = HA ∧ (DB.drop HA.length).dropWhile (· = 0) = 1 :: K := by
  rw [carried_iff, dropWhile_zero]
  exact ⟨fun ⟨i, e⟩ => ⟨by simp [e], i, by simp [e]⟩,
    fun ⟨e, i, e'⟩ => ⟨i, by rw [List.append_assoc, ← e']; exact (List.take_append_drop ..).symm.trans (by rw [e])⟩⟩

theorem DECRYPT (H hash K C A h h') : Sp80056b.RSA_OAEP.DECRYPT H hash K C A h =
    (OAEP.DECRYPT H (masking hash) (priv K) C A h').toOption := by
  have ⟨e, L⟩ := And.intro ((nLen K.n).trans (congrArg _ (modulus K))) H.sizes.1
  have on := onStrings (modulus K) (X := C) (RSADP K _)
  simp only [Sp80056b.RSA_OAEP.DECRYPT, OAEP.DECRYPT, BS2I, ne_eq, dite_not]
  rw [toOption_bind, toOption_require]
  by_cases c : C.length = Sp80056b.nLen K.n
  swap
  · rw [dif_no c, if_no (e ▸ c)]; rfl
  rw [dif_yes c, if_yes (c.trans e), Option.bind_some, toOption_bind]
  rcases h₁ : Sp80056b.RSADP K (Sp80056bSecond.BS2I C) with _ | em <;>
    rcases h₂ : Sp80056bSecond.onStrings (Sp80056bSecond.RSADP (priv K)) C with _ | EM <;>
    rw [h₁, h₂] at on <;> try cases on
  · split_ifs <;> rfl
  rw [if_no (not_not.2 (by
    by_contra z; rcases K with K | K | K <;>
      simp_all [Sp80056b.RSADP, Sp80056b.Basic.RSADP, Sp80056b.PrimeFactor.RSADP, Sp80056b.CRT.RSADP]))]
  have on : (Sp80056b.I2BS em _ (Sp80056b.lt_nLen em)).toList = EM.toList := Option.some.inj on
  have two := h.2.1
  have Y : (Sp80056b.I2BS em _ (Sp80056b.lt_nLen em))[0] = EM[0] :=
    List.getElem_of_eq on (i := 0) (by simp; omega)
  rw [Option.bind_eq_bind, Option.bind_some]
  obtain ⟨EM', hE⟩ : ∃ x, Sp80056b.I2BS em _ (Sp80056b.lt_nLen em) = x := ⟨_, rfl⟩
  simp only [hE] at on Y ⊢
  have db : (octets (Sp80056b.nLen K.n - H.L - 1) (EM'.toList.drop (1 + H.L))).toList =
      (first (Sp80056bSecond.nLen (priv K).n - (H.L + 1)) (EM.toList.drop (H.L + 1))).toList := by
    rw [toList_first, List.take_of_length_le (by simp), ← on, add_comm H.L]; rfl
  refine Option.map_injective Function.injective_id (masked db (X := first H.L (EM'.toList.drop 1))
    (X' := first H.L EM.toList.tail) (by simp only [toList_first, on, List.drop_one])
    fun m S hS => masked hS db fun m' DB hDB => ?_)
  obtain ⟨D, hD⟩ : ∃ x, octets (Sp80056b.nLen K.n - H.L - 1) (EM'.toList.drop (1 + H.L)) ^^^ m' = x := ⟨_, rfl⟩
  simp only [hD] at hDB ⊢
  ext K'
  simp only [Option.map_id, id, toOption_orElse, Option.filter_eq_some_iff, carried, Y, ← Vector.toList_inj,
    toList_first, hDB, octets, Vector.toList_mk, Vector.length_toList, ite_true, ite_self, decide_eq_true_eq]
  generalize (DB.toList.drop H.L).dropWhile _ = X
  by_cases EM[0] = 0 <;> by_cases DB.toList.take H.L = (H.hash A h'.1).toList <;> simp only [*, not_true, not_false_iff,
    ite_true, ite_false, true_and, and_true, false_and, and_false, reduceCtorEq]
  split <;> simp_all

/-! ## 5 -/

/-- A derivation of the second text that computes what `KDM` computes. -/
def Derives {L : ℕ} (D : Derivation) (KDM : Sp80056a.KeyDerivation L) : Prop :=
  ∀ Z, string (KDM Z) = Sp80056bSecond.KDM Z D

theorem oneStep {L} (A : Sp80056c.Auxiliary L) (x) : Derives (.oneStep A x) (Sp80056a.oneStep A x) := fun _ => rfl

theorem twoStep (E o) {mode} (e : Sp80056c.Expansion mode) (salt) :
    Derives (.twoStep E o e salt) (Sp80056a.twoStep E o e salt) := fun _ => rfl

abbrev counted (x : Sp80056a.Counted) : Counted := ⟨x.w, x.Data, x.fits⟩

abbrev item : Sp80056a.Item → Item
  | .fixed x => .inl x
  | .counted x => .inr (counted x)

theorem subfield (x : List Sp80056a.Item) : subfield (x.map item) = x.flatMap (·.bits) := by
  rw [Sp80056bSecond.subfield, List.flatMap_map]; congr; ext1 x; cases x <;> rfl

theorem concatenation (c : Sp80056a.Concatenation) (h₁ h₂ h₃) : c.FixedInfo =
    concatenation ⟨c.AlgorithmID.map item, h₁⟩ ⟨c.PartyUInfo.map item, h₂⟩ ⟨c.PartyVInfo.map item, h₃⟩
      (c.SuppPubInfo.map counted) (c.SuppPrivInfo.map counted) := by
  simp only [Sp80056a.Concatenation.FixedInfo, ← subfield, Sp80056bSecond.concatenation, Sp80056bSecond.subfield,
    List.flatMap_append, List.map_append, List.flatMap_map, List.append_assoc]
  rfl

theorem asn1 : @Sp80056a.ASN1.FixedInfo = fun a u v pub priv => asn1 a u v pub priv := rfl

/-- An algorithm of Table 1 in the two texts, with keys of `k` bytes. -/
inductive Same : Algorithm → {k : ℕ} → Sp80056a.MACAlgorithm (8 * k) → Prop
  | HMAC (hash k h) : Same (.HMAC hash) (Sp80056a.HMAC hash (8 * k) h)
  | KMAC (v k L S h) : Same (.KMAC v L S) (Sp80056a.KMAC v (8 * k) L S h)
  | AES_128_CMAC : Same .AES_128_CMAC (k := 16) Sp80056a.AES_128_CMAC
  | AES_192_CMAC : Same .AES_192_CMAC (k := 24) Sp80056a.AES_192_CMAC
  | AES_256_CMAC : Same .AES_256_CMAC (k := 32) Sp80056a.AES_256_CMAC

section
variable {A : Algorithm} {k : ℕ} {M : Sp80056a.MACAlgorithm (8 * k)} (same : Same A M)
include same

theorem Approved (s t : ℕ) : A.Approved s (8 * k) t ↔ M.supports s ∧ 64 ≤ t ∧ t ≤ M.MacOutputBits := by
  cases same
  case HMAC hash h =>
    have : 8 * hash.L < 2 ^ 2040 := by
      have := hash.sizes.1
      exact lt_of_le_of_lt (show _ ≤ 2 ^ 9 by simp at this; omega) (Nat.pow_lt_pow_right one_lt_two (by decide))
    simp only [Algorithm.Approved, Algorithm.greatest, Algorithm.Permits, Sp80056a.HMAC, Sp80056a.supports,
      decide_eq_true_eq, Algorithm.MacOutputBits]
    omega
  case KMAC v L S h =>
    have := Nat.lt_of_le_sub_one (Nat.two_pow_pos _) h.2.1
    cases v <;> simp only [Algorithm.Approved, Algorithm.greatest, Algorithm.Permits, Sp80056a.KMAC, Sp80056a.supports,
      decide_eq_true_eq, Algorithm.MacOutputBits] <;> omega
  all_goals
    have : 128 < 2 ^ 2040 := Nat.pow_lt_pow_right (a := 2) (m := 7) one_lt_two (by decide)
    simp only [Algorithm.Approved, Algorithm.greatest, Algorithm.Permits, Sp80056a.AES_128_CMAC, Sp80056a.AES_192_CMAC,
      Sp80056a.AES_256_CMAC, Sp80056a.CMAC, Sp80056a.supports, decide_eq_true_eq, Algorithm.MacOutputBits, decide_true]
    simp [and_assoc]

theorem MAC (K : Vector Bool (8 * k)) (X h) : string (A.MAC (bytesOfBitsMsb K) X) = some (M.MAC K X h).toList := by
  have e := bitsOfBytesMsb_bytesOfBitsMsb K
  cases same
  case HMAC hash hk =>
    have := Nat.pow_le_pow_right two_pos hash.sizes.2.2.1
    have := hash.room
    have := h _ rfl
    rw [Algorithm.MAC, dif_yes (by simp; omega)]
    simp only [Sp80056c.bits, e]; rfl
  case KMAC v L S hk =>
    have : 2 ^ 10 ≤ 2 ^ 2040 := Nat.pow_le_pow_right two_pos (by decide)
    rw [Algorithm.MAC, dif_yes (by simp only [Vector.length_toList]; omega)]
    simp only [Sp80056c.bits, e]; rfl
  all_goals
    rw [Algorithm.MAC, CMAC, dif_yes (by simp)]
    rw [show first _ (bytesOfBitsMsb K).toList = bytesOfBitsMsb K from Vector.toList_inj.1 (by simp)]; rfl

theorem MacTag (t) (K : Vector Bool (8 * k)) (X h h') :
    macTag A t (bytesOfBitsMsb K) X h' = some (Sp80056a.MacTag M t K X h).toList := by
  have := MAC same K X h.2.2
  rw [Sp80056a.MacTag_eq, macTag]
  cases hm : A.MAC (bytesOfBitsMsb K) X <;> simp_all [toList_T]

end

section
variable (C : Confirmation) {M : Sp80056a.MACAlgorithm (8 * C.MacKeyLen)} (same : Same C.algorithm M) {L : ℕ}
  (DKM : Vector Bool (8 * C.MacKeyLen + L)) (EphemData : Party → Bytes) (P : Party)
include same

theorem provide (h) : C.MacTag ⟨DKM, EphemData⟩ P =
    .ok (Sp80056b.provide M (8 * C.MacTagLen) DKM (C.MacData ⟨DKM, EphemData⟩ P) h).toList := by
  rw [Confirmation.MacTag, Confirmation.parts, dif_yes (by simp)]
  exact congrArg (orElse · .macError) (MacTag same _ _ _ h _)

theorem receive (hP : C.direction.Provides P.other) (tag h) : (C.KeyData ⟨DKM, EphemData⟩ P (some tag)).toOption =
    string (Sp80056b.receive M (8 * C.MacTagLen) DKM (C.MacData ⟨DKM, EphemData⟩ P.other) tag h) := by
  rw [Confirmation.KeyData, Confirmation.sent, if_yes hP, provide C same _ _ _ h, Confirmation.parts, dif_yes (by simp)]
  simp only [Sp80056a.receive, Sp80056a.provide, Sp80056a.verifyMacTag, toOption_bind, toOption_require]
  simp only [Except.map, Except.toOption, Option.bind_some, Option.some.injEq, decide_eq_true_eq, eq_comm (a := tag)]
  split_ifs
  · simp [pure, Except.pure, Sp80056a.parse, LSB, List.take_of_length_le]
  · rfl

end

theorem message : (Direction.unilateral .U).message .U = Sp80056a.KC_1_U ∧
    (Direction.unilateral .V).message .V = Sp80056a.KC_1_V ∧ Direction.bilateral.message .U = Sp80056a.KC_2_U ∧
    Direction.bilateral.message .V = Sp80056a.KC_2_V := by decide +kernel

section
variable (C : Confirmation) (K : Bits) (x y : Bytes)

theorem MacData (E : Established) (P h) : C.MacData E P = Sp80056b.MacData (C.direction.message P) (C.ID P)
    (C.ID P.other) (E.EphemData P) (E.EphemData P.other) (C.Text P) h := MacData_eq ..

/-- With `x` the message of U and `y` that of V. In KAS2 the first text also has the recipient named. -/
theorem MacDataV (h : C.direction = .unilateral .V) : have named := C.named .V (by rw [h]; rfl)
    C.MacData ⟨K, Party.U.assign x y⟩ .V = Sp80056b.KAS1.MacDataV (C.ID .U) (C.ID .V) y x (C.Text .V) named ∧
    (∀ both, C.MacData ⟨K, Party.U.assign x y⟩ .V =
      Sp80056b.KAS2.unilateralV (C.ID .U) (C.ID .V) x y (C.Text .V) both) ∧
    C.MacData ⟨K, Party.U.assign x []⟩ .V = Sp80056b.KTS_OAEP.MacDataV (C.ID .U) (C.ID .V) x (C.Text .V) named := by
  simp only [MacData_eq, h, message]; exact ⟨rfl, fun _ => rfl, rfl⟩

theorem MacDataU (h : C.direction = .unilateral .U) (both) :
    C.MacData ⟨K, Party.U.assign x y⟩ .U = Sp80056b.KAS2.unilateralU (C.ID .U) (C.ID .V) x y (C.Text .U) both := by
  simp only [MacData_eq, h, message]; rfl

theorem bilateral (h : C.direction = .bilateral) :
    have both := And.intro (C.named .U (by rw [h]; rfl)) (C.named .V (by rw [h]; rfl))
    C.MacData ⟨K, Party.U.assign x y⟩ .V = Sp80056b.KAS2.bilateralV (C.ID .U) (C.ID .V) x y (C.Text .V) both ∧
    C.MacData ⟨K, Party.U.assign x y⟩ .U = Sp80056b.KAS2.bilateralU (C.ID .U) (C.ID .V) x y (C.Text .U) both := by
  simp only [MacData_eq, h, message]; exact ⟨rfl, rfl⟩

end

/-! ## 8, 9 -/

/-- What a party holds at the end, from its own message, the other party's and the keying material. -/
abbrev held {n L : ℕ} (P : Party) (theirs : Bytes) (x : Vector Byte n × Vector Bool L) : Established :=
  ⟨x.2, if P = .U then Party.U.assign x.1 theirs else Party.U.assign theirs x.1⟩

theorem encapsulated (P random) : kept (Share.encapsulated (pub P) (strings random)) =
    (Sp80056b.RSASVE.GENERATE P random).map (·.map fun (Z, C) => ⟨Z, C⟩) := by
  have := congrArg (Option.map (Option.map fun x : Bytes × Bytes => Share.mk x.1 x.2)) (GENERATE P random)
  rw [Share.encapsulated, kept_bind]
  rcases h : kept (RSASVE.GENERATE (pub P) (strings random)) with _ | _ | _ <;>
    rcases h' : Sp80056b.RSASVE.GENERATE P random with _ | _ | _ <;> simp_all
  rfl

theorem recovered (K C) : (Share.recovered (priv K) C).toOption =
    (Sp80056b.RSASVE.RECOVER K C).map fun Z => ⟨Z, C⟩ := by
  have := congrArg (Option.map fun Z : Bytes => Share.mk Z C) (RECOVER K C)
  rw [Option.map_map, Option.map_map] at this
  refine Eq.trans ?_ this.symm
  rw [Share.recovered]; cases RSASVE.RECOVER (priv K) C <;> rfl

section
variable {L : ℕ} {assemble : Assembly} {KDM : Bytes → Bytes → Sp80056a.KeyDerivation L}
  (h : ∀ x y, Derives (assemble (Party.U.assign x y)) (KDM x y))
include h

theorem derive (U V : Share) : (derive assemble U V).toOption =
    (KDM U.message V.message (U.secret ++ V.secret)).map fun K => ⟨K, Party.U.assign U.message V.message⟩ := by
  rw [Sp80056bSecond.derive, ← h]; cases KDM .. <;> rfl

theorem KAS1.U (P random NV) : kept (KAS1.U assemble (pub P) (strings random) NV) =
    (Sp80056b.KAS1.U KDM P random NV).map (·.bind fun x => NV.map (held .U · x)) := by
  simp only [Sp80056bSecond.KAS1.U, Sp80056b.KAS1.U, kept_bind, encapsulated, kept_lift, toOption_orElse, derive h]
  rcases Sp80056b.RSASVE.GENERATE P random with _ | _ | ⟨Z, C⟩ <;> rcases NV with _ | N <;> try rfl
  simp only [Share.nonce, List.append_nil, Option.map_some, Option.bind_some, Option.elim, bind]
  cases KDM .. <;> rfl

theorem KAS1.V (K C NV) : (KAS1.V assemble (priv K) C NV).toOption =
    (Sp80056b.KAS1.V KDM K C NV).map fun x => ⟨x, Party.U.assign C NV⟩ := by
  simp only [Sp80056bSecond.KAS1.V, Sp80056b.KAS1.V, toOption_bind, recovered, derive h]
  cases Sp80056b.RSASVE.RECOVER K C <;> simp [Share.nonce]

theorem KAS2.U (K P random CV) : kept (KAS2.U assemble (priv K) (pub P) (strings random) CV) =
    (Sp80056b.KAS2.U KDM K P random CV).map (·.bind fun x => CV.map (held .U · x)) := by
  simp only [Sp80056bSecond.KAS2.U, Sp80056b.KAS2.U, kept_bind, encapsulated, kept_lift, toOption_orElse, derive h,
    recovered]
  rcases Sp80056b.RSASVE.GENERATE P random with _ | _ | ⟨Z, C⟩ <;> rcases CV with _ | C' <;> try rfl
  simp only [Option.map_some, Option.bind_some, Option.elim, bind]
  cases Sp80056b.RSASVE.RECOVER K C'
  · rfl
  simp only [Option.map_some, Option.bind_some, Vector.toList_append]
  cases KDM .. <;> rfl

theorem KAS2.V (K P random CU) : kept (KAS2.V assemble (priv K) (pub P) (strings random) CU) =
    (Sp80056b.KAS2.V KDM K P random CU).map (·.map (held .V CU)) := by
  simp only [Sp80056bSecond.KAS2.V, Sp80056b.KAS2.V, kept_bind, encapsulated, kept_lift, derive h, recovered]
  rcases Sp80056b.RSASVE.RECOVER K CU with _ | Z' <;> rcases Sp80056b.RSASVE.GENERATE P random with _ | _ | ⟨Z, C⟩ <;>
    try rfl
  simp only [Option.map_some, Option.bind_some, Option.elim, bind, Vector.toList_append]
  cases KDM .. <;> rfl

end

theorem KTS_OAEP.U (H hash P K A seed h) : (KTS_OAEP.U H (masking hash) (pub P) K A seed h).toOption =
    (Sp80056b.KTS_OAEP.U H hash P K A seed h).map fun C => ⟨Sp80056c.bits K, Party.U.assign C []⟩ := by
  have := congrArg (Option.map fun C : Bytes => Established.mk (Sp80056c.bits K) (Party.U.assign C []))
    (ENCRYPT H hash P K A seed h)
  rw [Option.map_map, Option.map_map] at this
  refine Eq.trans ?_ this.symm
  rw [Sp80056bSecond.KTS_OAEP.U]; cases OAEP.ENCRYPT .. <;> rfl

theorem KTS_OAEP.V (H hash K C A h h') : (KTS_OAEP.V H (masking hash) (priv K) C A h').toOption =
    (Sp80056b.KTS_OAEP.V H hash K C A h).map fun K => ⟨Sp80056c.bits K, Party.U.assign C []⟩ := by
  rw [Sp80056b.KTS_OAEP.V, DECRYPT (h' := h'), Sp80056bSecond.KTS_OAEP.V]; cases OAEP.DECRYPT .. <;> rfl

theorem keyingMaterial (k K h) : (Sp80056b.KTS_OAEP.keyingMaterial k K h).toList = Sp80056c.bits K := by
  rw [Sp80056b.KTS_OAEP.keyingMaterial, toList_first, List.take_of_length_le (by simp; omega)]

end Standards.Sp80056bSecond.Agree
