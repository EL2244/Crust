import Theorems.Fips186.Numbers

/-! B.6 and B.10: the constructed numbers are prime, by Pocklington's criterion, and have the stated sizes. -/
namespace Standards.Fips186
open Rfc8017 (Positive)

/-- B.6, step 31, and B.10, step 19.6: Pocklington's criterion. Modulo a prime factor `r` of `c` the number `z` has
the order `q`, so `q < r`. -/
theorem pocklington {c q z : ℕ} (hq : q.Prime) (h1 : 1 < c) (hc : c < (q + 1) ^ 2)
    (hg : Int.gcd (z - 1) c = 1) (hz : z ^ q % c = 1) : c.Prime := by
  by_contra hn
  have hr := Nat.minFac_prime (n := c) (by omega)
  have hle := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_dvd c
  generalize c.minFac = r at *
  have := Fact.mk hr
  have := Fact.mk hq
  have e : (z : ZMod r) ^ q = 1 := by
    have : z ^ q ≡ 1 [MOD c] := hz.trans (Nat.mod_eq_of_lt h1).symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).2 (this.of_dvd hd)
  have ne : (z : ZMod r) ≠ 1 := fun e => by
    have : (r : ℤ) ∣ z - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp [e])
    exact hr.one_lt.ne' (Nat.dvd_one.1 (hg ▸ Int.dvd_gcd this (by exact_mod_cast hd)))
  have z0 : (z : ZMod r) ≠ 0 := fun h => by simp [h, hq.ne_zero] at e
  have := Nat.le_of_dvd (by have := hr.one_lt; omega) (orderOf_eq_prime e ne ▸ ZMod.orderOf_dvd_card_sub_one z0)
  have := Nat.pow_le_pow_left (show q + 1 ≤ r by have := hr.one_lt; omega) 2
  omega

private theorem ceilDiv_mul_lt (m n : ℕ) [NeZero n] : ceilDiv m n * n < m + n := by
  have := Nat.div_mul_le_self (m + (n - 1)) n; have := NeZero.pos n; unfold ceilDiv; omega

private theorem len_eq {a n : ℕ} (hn : 0 < n) : len a = n ↔ 2 ^ (n - 1) ≤ a ∧ a < 2 ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact len_eq_succ

private theorem two_pow_pred {n : ℕ} (hn : 0 < n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hn]

/-- A number of at most `L` bits is less than the square of a number of `⌈L / 2⌉ + 1` bits. -/
private theorem lt_sq {L c q : ℕ} (hq : len q = ceilDiv L 2 + 1) (hc : c < 2 ^ L) : c < (q + 1) ^ 2 := by
  have := Nat.pow_le_pow_left (len_eq_succ.1 hq).1 2
  have := Nat.pow_le_pow_right (n := 2) (by omega) (le_ceilDiv_mul L 2)
  have := Nat.pow_le_pow_left (Nat.le_add_right q 1) 2
  rw [← pow_mul] at *; omega

variable (H : HashFunction) {seedlen : ℕ} [Takes H seedlen]

/-! ## B.6 -/

/-- B.6, step 16: the subtraction is exact. -/
theorem iterations_eq {length : ℕ} (h : 0 < length) : iterations H length + 1 = ⌈(length / H.hashlen : ℚ)⌉₊ := by
  have : NeZero H.hashlen := ⟨by have := H.sizes; bound⟩
  have := le_ceilDiv_mul length H.hashlen
  rw [← ceilDiv_eq, iterations, Nat.sub_add_cancel]
  exact Nat.pos_of_ne_zero fun e => by simp [e] at this; omega

/-- B.6, steps 18 and 19. -/
theorem hashSum_eq (seed : BitVec seedlen) (iterations : ℕ) : hashSum H seed iterations =
    ∑ i ∈ Finset.range (iterations + 1), bitStringToInteger (Hash H (seed + .ofNat _ i)) * 2 ^ (i * H.hashlen) := by
  simp only [hashSum, List.forIn_pure_yield_eq_foldl, Id.run_pure, bind_pure]
  generalize hg : (fun i => bitStringToInteger (Hash H (seed + .ofNat _ i)) * 2 ^ (i * H.hashlen)) = g
  simp only [congrFun hg]
  exact foldl_between (fun k s => s = ∑ i ∈ Finset.range k, g i) (fun x i => x + g i) (by omega) rfl
    fun i _ s e => by rw [Finset.sum_range_succ, e]

/-- B.6, steps 22 to 24 and 33: the bound `2^(length - 1) ≤ 2 t c₀` holds after step 22 and again after step 33.
Under it the candidate `c` has `length` bits, so the divisor `c - 3` in step 29 is positive. -/
theorem ST_Random_Prime.candidate {length : ℕ} {c₀ : Positive} (h : 33 ≤ length) (h₀ : len c₀ = ceilDiv length 2 + 1) :
    (∀ x ≥ 2 ^ (length - 1), 2 ^ (length - 1) ≤ 2 * ceilDiv x (2 * c₀) * c₀) ∧
    ∀ t : ℕ, 2 ^ (length - 1) ≤ 2 * t * c₀ →
      let t := if 2 * t * c₀ + 1 > 2 ^ length then ceilDiv (2 ^ (length - 1)) (2 * c₀) else t
      len (2 * t * c₀ + 1) = length ∧ 3 < 2 * t * c₀ + 1 ∧ 2 ^ (length - 1) ≤ 2 * (t + 1) * c₀ := by
  have low (x) (hx : x ≥ 2 ^ (length - 1)) : 2 ^ (length - 1) ≤ 2 * ceilDiv x (2 * c₀) * c₀ := by
    have := le_ceilDiv_mul x (2 * c₀); linarith
  refine ⟨low, fun t ht => ?_⟩
  intro t'
  have := two_pow_pred (n := length) (by omega)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ length - 1 by omega)
  have : 2 ^ (length - 1) ≤ 2 * t' * c₀ ∧ 2 * t' * c₀ + 1 ≤ 2 ^ length := by
    unfold t'; split
    · have := ceilDiv_mul_lt (2 ^ (length - 1)) (2 * c₀)
      have := (len_eq_succ.1 h₀).2
      have := Nat.pow_le_pow_right (n := 2) (by omega)
        (show ceilDiv length 2 + 1 + 1 ≤ length - 1 by unfold ceilDiv; omega)
      exact ⟨low _ le_rfl, by rw [pow_succ] at this; linarith⟩
    · omega
  rw [len_eq (by omega), mul_assoc 2 t', mul_assoc 2 (t' + 1), add_mul] at *; omega

private theorem short_spec {length : ℕ} (h : 2 ≤ length) (seed : BitVec seedlen) (n : ℕ) {r : Prime seedlen}
    (e : ST_Random_Prime.short H length seed n = some r) : r.1.val.Prime ∧ r.1.val % 2 = 1 ∧ len r.1 = length := by
  fun_induction ST_Random_Prime.short H length seed n with
  | case1 seed n c₁ c₂ c₃ _ _ h =>
    cases e
    have := two_pow_pred (n := length) (by omega)
    have := two_pow_pred (n := length - 1) (by omega)
    have := Nat.mod_lt c₁ (Nat.two_pow_pos (length - 1))
    have := Nat.two_pow_pos (length - 1 - 1)
    dsimp +zetaDelta only at *
    exact ⟨(trialDivision_iff (by omega)).1 h, by omega, (len_eq (by omega)).2 (by omega)⟩
  | case2 => cases e
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih e

private theorem long_spec {length : ℕ} {c₀ : Positive} (h : 33 ≤ length) (h₀ : len c₀ = ceilDiv length 2 + 1)
    (hp : c₀.val.Prime) (old t : ℕ) (seed : BitVec seedlen) (n : ℕ) (ht : 2 ^ (length - 1) ≤ 2 * t * c₀)
    {r : Prime seedlen} (e : ST_Random_Prime.long H length c₀ old t seed n = some r) :
    r.1.val.Prime ∧ r.1.val % 2 = 1 ∧ len r.1 = length ∧ c₀.val ∣ r.1 - 1 := by
  fun_induction ST_Random_Prime.long H length c₀ old t seed n with
  | case1 t seed n _ t' c _ _ _ a z h' =>
    cases e
    obtain ⟨h1, h2, -⟩ := (ST_Random_Prime.candidate h h₀).2 t ht
    rw [powMod_eq] at h'
    refine ⟨pocklington hp (lt_trans (by omega) h2) (lt_sq h₀ (h1 ▸ lt_two_pow_len _)) h'.1.symm h'.2.symm,
      ?_, h1, Dvd.intro_left _ rfl⟩
    simp [c, mul_assoc, Nat.add_mod]
  | case2 => cases e
  | case3 t _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih ((ST_Random_Prime.candidate h h₀).2 t ht).2.2 e

/-- B.6: a returned number is an odd prime of the requested length. From 33 bits on, its predecessor has a prime
factor of `⌈length / 2⌉ + 1` bits. -/
theorem ST_Random_Prime_success {length : ℕ} {seed prime_seed : BitVec seedlen} {prime : Positive} {counter : ℕ}
    (h : ST_Random_Prime H length seed = some (prime, prime_seed, counter)) :
    prime.val.Prime ∧ prime.val % 2 = 1 ∧ len prime = length ∧
      (33 ≤ length → ∃ c₀, c₀.Prime ∧ len c₀ = ceilDiv length 2 + 1 ∧ c₀ ∣ prime - 1) := by
  induction length using Nat.strong_induction_on generalizing prime prime_seed counter with | _ length ih
  rw [ST_Random_Prime] at h
  split at h
  · cases h
  split at h
  · have := short_spec H (by omega) _ _ h; exact ⟨this.1, this.2.1, this.2.2, by omega⟩
  obtain ⟨⟨c₀, s, n⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hp, -, h₀, -⟩ := ih _ (by unfold ceilDiv; omega) e
  have := long_spec H (by omega) h₀ hp _ _ _ _ ((ST_Random_Prime.candidate (by omega) h₀).1 _ (Nat.le_add_right ..)) h
  exact ⟨this.1, this.2.1, this.2.2.1, fun _ => ⟨c₀, hp, h₀, this.2.2.2⟩⟩

/-! ## B.10 -/

namespace Provable_Prime_Construction

/-- B.10, step 13: the subtraction is exact and the divisor is positive. -/
theorem floorRoot_lt {L : ℕ} (h : 0 < L) : floorRoot L < 2 ^ L := by
  have := Nat.two_pow_pos (L - 1)
  rw [floorRoot, Nat.sqrt_lt', two_pow_pred h]; nlinarith

/-- B.10, step 14: after step 7 the value `y` exists, and it is the one that the text describes. -/
theorem exists_y {a : ℕ} {p₂ : Positive} (h : a.gcd p₂ = 1) :
    ∃ y, (if p₂.val = 1 then some 1 else inverse (a % p₂) p₂) = some y ∧
      ∀ y', y' = y ↔ 1 ≤ y' ∧ y' ≤ p₂ ∧ y' * a ≡ 1 [MOD p₂] := by
  split
  next e => exact ⟨1, rfl, fun y => by simp [e, Nat.modEq_one]; omega⟩
  have h1 : 1 < p₂.val := by omega
  obtain ⟨y, hy, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime h h1
  have e' : y * a ≡ 1 [MOD p₂] := by rw [mul_comm]; exact e.trans (Nat.mod_eq_of_lt h1).symm
  have pos {u v : ℕ} (e : u * v % p₂ = 1) : 0 < v % p₂ :=
    Nat.pos_of_ne_zero fun z => by rw [Nat.mul_mod, z] at e; simp at e
  refine ⟨y, inverse_eq_some.2 ⟨pos (mul_comm a y ▸ e), Nat.mod_lt _ p₂.2, hy, by simpa using e⟩, fun y' => ⟨?_, ?_⟩⟩
  · rintro rfl; exact ⟨by have := pos e; rw [Nat.mod_eq_of_lt hy] at this; omega, hy.le, e'⟩
  · rintro ⟨-, h2, h3⟩
    have := pos (v := y') (by rw [mul_comm]; exact Eq.trans h3 (Nat.mod_eq_of_lt h1))
    exact ((h3.trans e'.symm).cancel_right_of_coprime (Nat.gcd_comm .. ▸ h)).eq_of_lt_of_lt
      (h2.lt_of_ne fun e => by simp [e] at this) hy

/-- B.10: acceptable lengths meet the bound `N₁ + N₂ ≤ L - ⌈L / 2⌉ - 4` that the algorithm requires. -/
theorem acceptable_bound {L N₁ N₂ : ℕ} (h : acceptable L N₁ N₂) : N₁ + N₂ + ceilDiv L 2 + 4 ≤ L := by
  simp only [acceptable, TableA1] at h
  unfold ceilDiv
  split_ifs at h <;> simp at * <;> omega

private theorem floorRoot_le {L : ℕ} (h : 2 ≤ L) : 2 ^ (L - 1) ≤ floorRoot L ∧ floorRoot L < 3 * 2 ^ (L - 2) := by
  have := Nat.two_pow_pos (L - 2)
  rw [floorRoot, Nat.le_sqrt', Nat.sqrt_lt', two_pow_pred (n := L - 1) (by omega), show L - 1 - 1 = L - 2 by omega]
  constructor <;> nlinarith

private theorem step_lt {p₀ p₁ p₂ : ℕ} : 2 * p₀ * p₁ * p₂ < 2 ^ (len p₀ + len p₁ + len p₂ + 1) := by
  have := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (lt_two_pow_len p₀) (lt_two_pow_len p₁)) (lt_two_pow_len p₂)
  simp only [pow_succ, pow_add]; linarith

/-- B.10, steps 15 to 17 and 21: the bound `2 y p₀ p₁ + ⌊√2 · 2^(L - 1)⌋ ≤ 2 t p₀ p₁ p₂` holds after step 15 and
again after step 21. Under it the subtraction `t p₂ - y` is exact, the candidate `p` is in the range, and the
divisor `p - 3` in step 19.4 is positive. -/
theorem candidate {L y : ℕ} {p₀ p₁ p₂ : Positive} (h₀ : len p₀ = ceilDiv L 2 + 1)
    (h : len p₁ + len p₂ + ceilDiv L 2 + 4 ≤ L) :
    let Bound (t : ℕ) := 2 * y * p₀ * p₁ + floorRoot L ≤ 2 * t * p₀ * p₁ * p₂
    (∀ x ≥ floorRoot L, Bound (ceilDiv (2 * y * p₀ * p₁ + x) (2 * p₀ * p₁ * p₂))) ∧
    ∀ t, Bound t →
      let t := if 2 * (t * p₂ - y) * p₀ * p₁ + 1 > 2 ^ L then
        ceilDiv (2 * y * p₀ * p₁ + floorRoot L) (2 * p₀ * p₁ * p₂) else t
      let p := 2 * (t * p₂ - y) * p₀ * p₁ + 1
      y ≤ t * p₂ ∧ InRange L p ∧ 3 < p ∧ Bound (t + 1) := by
  intro Bound
  have low (x) (hx : x ≥ floorRoot L) : Bound (ceilDiv (2 * y * p₀ * p₁ + x) (2 * p₀ * p₁ * p₂)) := by
    have := le_ceilDiv_mul (2 * y * p₀ * p₁ + x) (2 * p₀ * p₁ * p₂); unfold Bound; linarith
  have exact {t} (ht : Bound t) : y ≤ t * p₂ ∧ 2 * (t * p₂ - y) * p₀ * p₁ + 2 * y * p₀ * p₁ = 2 * t * p₀ * p₁ * p₂ := by
    have : y ≤ t * p₂ := Nat.le_of_mul_le_mul_right (c := 2 * p₀ * p₁) (by unfold Bound at ht; linarith)
      (by have := p₀.2; have := p₁.2; positivity)
    exact ⟨this, by zify [this]; ring⟩
  refine ⟨low, fun t ht => ?_⟩
  intro t' p
  have ⟨_, _⟩ := floorRoot_le (L := L) (by omega)
  have := two_pow_pred (n := L) (by omega)
  have := two_pow_pred (n := L - 1) (by omega)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ L - 1 by omega)
  have ⟨hb, _⟩ : Bound t' ∧ p ≤ 2 ^ L := by
    unfold p t'; split
    · have := ceilDiv_mul_lt (2 * y * p₀ * p₁ + floorRoot L) (2 * p₀ * p₁ * p₂)
      have := step_lt (p₀ := p₀) (p₁ := p₁) (p₂ := p₂)
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show len p₀ + len p₁ + len p₂ + 1 ≤ L - 2 by omega)
      have := (exact (low _ le_rfl)).2
      rw [show L - 1 - 1 = L - 2 by omega] at *
      exact ⟨low _ le_rfl, by linarith⟩
    · exact ⟨ht, by omega⟩
  have ⟨_, _⟩ := exact hb
  have : p = 2 * ((t' * p₂ - y) * p₀ * p₁) + 1 := by ring
  have : floorRoot L < p := by unfold Bound at hb; omega
  exact ⟨‹_›, ⟨‹_›, by omega⟩, by omega, hb.trans (by gcongr; omega)⟩

private theorem search_spec {L e y : ℕ} {p₀ p₁ p₂ : Positive} (h₀ : len p₀ = ceilDiv L 2 + 1)
    (h : len p₁ + len p₂ + ceilDiv L 2 + 4 ≤ L) (hp : p₀.val.Prime) (hy : y * (p₀ * p₁) ≡ 1 [MOD p₂])
    (t : ℕ) (seed : BitVec seedlen) (n : ℕ) (ht : 2 * y * p₀ * p₁ + floorRoot L ≤ 2 * t * p₀ * p₁ * p₂)
    {r : ℕ × BitVec seedlen} (hr : search H L e p₀ p₁ p₂ y t seed n = some r) :
    r.1.Prime ∧ InRange L r.1 ∧ (r.1 - 1).gcd e = 1 ∧ p₀.val * p₁ ∣ r.1 - 1 ∧ p₂.val ∣ r.1 + 1 := by
  induction k : 5 * L - n using Nat.strong_induction_on generalizing t seed n with | _ k ih
  obtain ⟨h1, h2, h3, h4⟩ := (candidate h₀ h).2 t ht
  rw [search] at hr
  simp only [Id.run, pure, powMod_eq] at hr
  generalize (if 2 * (t * p₂ - y) * p₀ * p₁ + 1 > 2 ^ L then _ else t) = t' at *
  split_ifs at hr with a b c d
  · cases hr
    refine ⟨pocklington hp (by omega) (lt_sq h₀ (by have := Nat.two_pow_pos L; have := h2.2; omega)) b.1.symm
      b.2.symm, h2, a, ⟨2 * (t' * p₂ - y), by simp; ring⟩, ?_⟩
    obtain ⟨c, hc⟩ := hy.dvd
    refine Int.natCast_dvd_natCast.1 ⟨2 * (t' * p₀ * p₁ + c), ?_⟩
    push_cast [h1] at *; linear_combination 2 * hc
  · exact ih _ (by omega) _ _ _ h4 hr rfl
  · exact ih _ (by omega) _ _ _ h4 hr rfl

private theorem auxiliary_spec {N : ℕ} {seed : BitVec seedlen} {r} (h : auxiliary H N seed = some r) :
    len r.1 = N ∧ if N = 1 then r.1.val = 1 else r.1.val.Prime ∧ r.1.val % 2 = 1 := by
  unfold auxiliary at h
  split
  next e => rw [if_yes e] at h; cases h; exact ⟨e.symm, rfl⟩
  next e =>
    rw [if_no e] at h
    obtain ⟨⟨p, s, n⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have := ST_Random_Prime_success H e
    exact ⟨this.2.2.1, this.1, this.2.1⟩

/-- B.10: what the text says of the output. -/
structure Output (L N₁ N₂ e p p₁ p₂ : ℕ) : Prop where
  prime : p.Prime
  range : InRange L p
  coprime : (p - 1).gcd e = 1
  dvd₁ : p₁ ∣ p - 1
  dvd₂ : p₂ ∣ p + 1
  len₁ : len p₁ = N₁
  len₂ : len p₂ = N₂
  prime₁ : if N₁ = 1 then p₁ = 1 else p₁.Prime ∧ p₁ % 2 = 1
  prime₂ : if N₂ = 1 then p₂ = 1 else p₂.Prime ∧ p₂ % 2 = 1
  /-- `p - 1` has a prime factor `p₀` of slightly more than half the length, and so has `p₀ - 1`. -/
  large : ∃ p₀, p₀.Prime ∧ len p₀ = ceilDiv L 2 + 1 ∧ p₀ ∣ p - 1 ∧
    (33 ≤ len p₀ → ∃ c₀, c₀.Prime ∧ len c₀ = ceilDiv (len p₀) 2 + 1 ∧ c₀ ∣ p₀ - 1)

/-- B.10, from step 2, under the bound that the algorithm requires. -/
theorem construct_success {L N₁ N₂ e p p₁ p₂ : ℕ} {firstseed pseed : BitVec seedlen}
    (bound : N₁ + N₂ + ceilDiv L 2 + 4 ≤ L) (h : construct H L N₁ N₂ firstseed e = some (p, p₁, p₂, pseed)) :
    Output L N₁ N₂ e p p₁ p₂ := by
  obtain ⟨⟨p₁, _⟩, e₁, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨p₂, _⟩, e₂, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨p₀, _, _⟩, e₀, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨y, hy, spec⟩ := exists_y (a := p₀ * p₁) (p₂ := p₂) (by omega)
  have ⟨l₁, a₁⟩ := auxiliary_spec H e₁
  have ⟨l₂, a₂⟩ := auxiliary_spec H e₂
  have ⟨hp, _, l₀, large⟩ := ST_Random_Prime_success H e₀
  dsimp only at l₁ l₂
  rw [← apply_ite (fun o : Option ℕ => o >>= _), hy] at h
  obtain ⟨r, er, h⟩ := Option.bind_eq_some_iff.1 (show search .. >>= _ = _ from h)
  cases h
  have b : len p₁ + len p₂ + ceilDiv L 2 + 4 ≤ L := by omega
  have ⟨s1, s2, s3, s4, s5⟩ :=
    search_spec H l₀ b hp ((spec y).1 rfl).2.2 _ _ _ ((candidate l₀ b).1 _ (Nat.le_add_right ..)) er
  exact ⟨s1, s2, s3, (dvd_mul_left ..).trans s4, s5, l₁, l₂, a₁, a₂,
    p₀, hp, l₀, (dvd_mul_right ..).trans s4, l₀ ▸ large⟩

end Provable_Prime_Construction

open Provable_Prime_Construction in
/-- B.10. -/
theorem Provable_Prime_Construction_success {L N₁ N₂ e p p₁ p₂ : ℕ} {firstseed pseed : BitVec seedlen}
    (h : Provable_Prime_Construction H L N₁ N₂ firstseed e = some (p, p₁, p₂, pseed)) :
    Output L N₁ N₂ e p p₁ p₂ := by
  unfold Provable_Prime_Construction at h
  split at h
  · cases h
  · exact construct_success H (acceptable_bound (by simp_all)) h

end Standards.Fips186
