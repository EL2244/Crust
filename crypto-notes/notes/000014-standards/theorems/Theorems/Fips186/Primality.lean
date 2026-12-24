import Theorems.Fips186.Lucas

/-! FIPS 186-5, B.3.1, B.3.2 and B.3: the Miller-Rabin tests, alone and with the options. -/
namespace Standards.Fips186
open Sp800186 (factorTwos)
variable {w a m b : ℕ}

/-! ## Steps 1 to 4.2 -/

private theorem greatest (odd : m % 2 = 1) : IsGreatest {c | 2 ^ c ∣ 2 ^ a * m} a := by
  refine ⟨Dvd.intro _ rfl, fun c hc => by_contra fun lt => ?_⟩
  have := (pow_dvd_pow 2 (Nat.succ_le_of_lt (not_le.1 lt))).trans hc
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at this
  omega

/-- B.3.1, B.3.2, steps 1 and 2: `a` is the largest integer such that `2^a` divides `k = w - 1`, and `m` is odd. -/
theorem factorTwos_largest {k : ℕ} (h : k ≠ 0) : let a := (factorTwos k).2
    IsGreatest {a | 2 ^ a ∣ k} a ∧ k = 2 ^ a * (k / 2 ^ a) ∧ Odd (k / 2 ^ a) := by
  obtain ⟨e, odd⟩ := factorTwos_eq h
  generalize (factorTwos k).1 = m at *; generalize (factorTwos k).2 = a at *
  subst e; intro a
  exact ⟨greatest odd, by simp [a], by simpa [a] using Nat.odd_iff.2 odd⟩

private theorem steps (e : w - 1 = 2 ^ a * m) (hm : Odd m) :
    (factorTwos (w - 1)).2 = a ∧ (w - 1) / 2 ^ a = m := by
  have := hm.pos
  exact ⟨(factorTwos_largest (by rw [e]; positivity)).1.unique (e ▸ greatest (Nat.odd_iff.1 hm)), by simp [e]⟩

/-- B.3.1, B.3.2, steps 4.1 and 4.2: the base is the value of the first string from the `j`-th on that lies strictly
between `1` and `w - 1`, and the steps do not end if there is none. -/
theorem base_eq_some (DRBG : Bases w) (j next : ℕ) : base w DRBG j = some (b, next) ↔
    ∃ n, next = j + n + 1 ∧ b = bitStringToInteger (DRBG (j + n)) ∧ (1 < b ∧ b < w - 1) ∧
      ∀ i < n, ¬(1 < bitStringToInteger (DRBG (j + i)) ∧ bitStringToInteger (DRBG (j + i)) < w - 1) := by
  constructor
  · refine base.partial_correctness w DRBG (fun j r => ∃ n, r.2 = j + n + 1 ∧
      r.1 = bitStringToInteger (DRBG (j + n)) ∧ (1 < r.1 ∧ r.1 < w - 1) ∧ ∀ i < n,
      ¬(1 < bitStringToInteger (DRBG (j + i)) ∧ bitStringToInteger (DRBG (j + i)) < w - 1)) ?_ j (b, next)
    intro _ ih j r h
    dsimp only at h
    split at h
    · obtain ⟨n, e1, e2, hb, hn⟩ := ih _ _ h
      refine ⟨n + 1, by omega, by rw [e2, add_assoc, add_comm 1], hb, fun | 0, _ => by simp; omega | i + 1, hi => ?_⟩
      rw [add_comm i, ← add_assoc]; exact hn i (by omega)
    · cases h; exact ⟨0, rfl, rfl, by dsimp only; omega, nofun⟩
  · rintro ⟨n, rfl, rfl, hb, hn⟩
    induction n generalizing j with
    | zero => rw [base]; exact if_no (by simp at *; omega) ..
    | succ n ih =>
      have := hn 0 (by omega)
      rw [base, if_yes (by simp at *; omega), add_comm n, ← add_assoc] at *
      exact ih _ hb fun i hi => by rw [add_assoc, add_comm 1]; exact hn _ (by omega)

/-! ## B.3.1 -/

private theorem eq_one_iff (hw : 1 < w) (x : ℕ) : x % w = 1 ↔ (x : ZMod w) = 1 := by
  rw [← Nat.cast_one (R := ZMod w), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw]

private theorem eq_neg_one_iff (hw : 1 < w) (x : ℕ) : x % w = w - 1 ↔ (x : ZMod w) = -1 := by
  rw [show (-1 : ZMod w) = (w - 1 : ℕ) by simp [hw.le], ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (a := w - 1) (by omega)]

private theorem square (x k : ℕ) : (x ^ k % w) ^ 2 % w = x ^ (2 * k) % w := by
  rw [← Nat.pow_mod, ← pow_mul, mul_comm]

/-- B.3.1, steps 4.3 to 4.7: the round passes if and only if `w` is a strong probable prime to the base `b`. -/
theorem MillerRabin.round_iff [NeZero w] (hw : 1 < w) (ha : 0 < a) : round w a m b ↔
    (b : ZMod w) ^ m = 1 ∨ ∃ j < a, (b : ZMod w) ^ (2 ^ j * m) = -1 := by
  have loop {α : Type} (l : List α) (k : ℕ) (h : b ^ k % w ≠ w - 1) :
      (forIn (m := Id) l ((none : Option Bool), b ^ k % w) fun _ s =>
        if s.2 ^ 2 % w = w - 1 then pure (.done (some true, s.2 ^ 2 % w))
        else if s.2 ^ 2 % w = 1 then pure (.done (none, s.2 ^ 2 % w)) else pure (.yield (none, s.2 ^ 2 % w))).run.1 =
      if ∃ j < l.length + 1, b ^ (2 ^ j * k) % w = w - 1 then some true else none := by
    induction l generalizing k with
    | nil => simp [h]
    | cons _ l ih =>
      simp only [List.forIn_cons, square, List.length_cons, Nat.exists_lt_succ_left (n := l.length + 1)]
      simp only [pow_zero, one_mul, h, false_or, pow_succ 2, mul_assoc]
      split
      · next h' => rw [if_yes ⟨0, by omega, by simpa⟩]; rfl
      split
      · next h' h1 =>
        rw [if_no]; · rfl
        rintro ⟨j, -, e⟩
        rw [mul_comm, pow_mul, Nat.pow_mod, h1] at e
        simp [Nat.mod_eq_of_lt hw] at e; omega
      · exact ih _ ‹_›
  simp only [← Nat.cast_pow, ← eq_one_iff hw, ← eq_neg_one_iff hw]
  unfold round; simp only [powMod_eq]
  split
  · next h => simpa using h.imp_right fun h => ⟨0, ha, by simpa⟩
  · next h =>
    simp only [Id.run_bind, loop _ _ (not_or.1 h).2, (not_or.1 h).1, false_or]
    rw [show (between 1 (a - 1)).length + 1 = a by simp [between]; omega]
    split <;> simp_all

/-- B.3.1: a prime passes every round. -/
theorem MillerRabin.round_prime [NeZero w] (hw : w.Prime) (e : w - 1 = 2 ^ a * m) (ha : 0 < a) (hb : ¬w ∣ b) :
    round w a m b := by
  have := Fact.mk hw
  have key (x : ZMod w) (a : ℕ) (h : x ^ 2 ^ a = 1) : x = 1 ∨ ∃ j < a, x ^ 2 ^ j = -1 := by
    induction a with
    | zero => exact .inl (by simpa using h)
    | succ a ih =>
      rw [pow_succ, pow_mul, sq, mul_self_eq_one_iff] at h
      exact h.elim (fun h => (ih h).imp_right fun ⟨j, hj, e⟩ => ⟨j, by omega, e⟩) fun h => .inr ⟨a, by omega, h⟩
  simp only [round_iff hw.one_lt ha, mul_comm _ m, pow_mul]
  exact key _ _ (by rw [← pow_mul, mul_comm, ← e, ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff ..).1 hb)])

/-- B.3.1: a composite number can pass a round: `2047 = 23 * 89` passes with the base `2`, and not with `3`. -/
theorem MillerRabin.round_2047 : round 2047 1 1023 2 ∧ ¬round 2047 1 1023 3 := by decide +kernel

/-- B.3.1, B.3.2: the values of the first `n` strings that step 4.2 keeps. -/
def bases (DRBG : Bases w) (n : ℕ) : List ℕ :=
  ((List.range n).map fun j => bitStringToInteger (DRBG j)).filter fun b => 1 < b ∧ b < w - 1

private def basesFrom (DRBG : Bases w) (j n : ℕ) : List ℕ :=
  ((List.range' j n).map fun j => bitStringToInteger (DRBG j)).filter fun b => 1 < b ∧ b < w - 1

/-- Step 4 of both tests, where `f b` is the result of a round and `ok` the result that continues. -/
private def rounds {σ : Type} [DecidableEq σ] (DRBG : Bases w) (f : ℕ → σ) (ok : σ) : ℕ → ℕ → IfEnds σ
  | 0, _ => some ok
  | k + 1, j => (base w DRBG j).bind fun r => if f r.1 = ok then rounds DRBG f ok k r.2 else some (f r.1)

private theorem rounds_eq_some {σ : Type} [DecidableEq σ] (DRBG : Bases w) (f : ℕ → σ) (ok s : σ) (k j : ℕ) :
    rounds DRBG f ok k j = some s ↔ ∃ n, (basesFrom DRBG j n).length ≤ k ∧
      (((basesFrom DRBG j n).map f).find? (· ≠ ok) = some s ∨
        (basesFrom DRBG j n).length = k ∧ (∀ b ∈ basesFrom DRBG j n, f b = ok) ∧ s = ok) := by
  have A (j r) (h : base w DRBG j = some r) : ∀ t, ∃ n, basesFrom DRBG j n = r.1 :: basesFrom DRBG r.2 t := by
    refine base.partial_correctness w DRBG
      (fun j r => ∀ t, ∃ n, basesFrom DRBG j n = r.1 :: basesFrom DRBG r.2 t) ?_ j r h
    intro _ ih j r h t
    dsimp only at h
    split at h
    · obtain ⟨n, e⟩ := ih _ _ h t
      exact ⟨n + 1, e ▸ List.filter_cons_of_neg (by simp; omega)⟩
    · cases h; exact ⟨t + 1, List.filter_cons_of_pos (by simp; omega)⟩
  have B (n j b T) (h : basesFrom DRBG j n = b :: T) :
      ∃ j' t, base w DRBG j = some (b, j') ∧ T = basesFrom DRBG j' t := by
    induction n generalizing j with
    | zero => cases h
    | succ n ih =>
      rw [base]; split
      · exact ih _ (h ▸ (List.filter_cons_of_neg (by simp; omega)).symm)
      · cases h.symm.trans (List.filter_cons_of_pos (by simp; omega)); exact ⟨_, n, rfl, rfl⟩
  induction k generalizing j with
  | zero =>
    exact ⟨fun h => ⟨0, by cases h; simp [basesFrom]⟩, fun ⟨n, h0, h⟩ => by simp_all [rounds]⟩
  | succ k ih =>
    rw [rounds, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      split at h
      · obtain ⟨t, h⟩ := (ih _).1 h
        obtain ⟨n, e⟩ := A j r hr t
        exact ⟨n, by simp_all⟩
      · obtain ⟨n, e⟩ := A j r hr 0
        exact ⟨n, by simp_all [show basesFrom DRBG r.2 0 = [] from rfl]⟩
    · rintro ⟨n, h0, h⟩
      cases e : basesFrom DRBG j n with
      | nil => simp [e] at h
      | cons b T =>
        obtain ⟨j', t, hb, rfl⟩ := B _ _ _ _ e
        refine ⟨_, hb, ?_⟩
        split
        · exact (ih _).2 ⟨t, by simp_all⟩
        · simp_all

private theorem loop_eq_rounds {σ α : Type} [DecidableEq σ] (DRBG : Bases w) (f : ℕ → σ) (ok : σ) (l : List α) (j k : ℕ)
    (hk : l.length = k)
    (body : α → Option σ × ℕ → Option (ForInStep (Option σ × ℕ))) (after : Option σ × ℕ → Option σ)
    (h : ∀ x s, body x s = (base w DRBG s.2).bind fun r =>
      if f r.1 = ok then some (.yield (none, r.2)) else some (.done (some (f r.1), r.2)))
    (h' : ∀ s, after s = some (s.1.getD ok)) :
    forIn l (none, j) body >>= after = rounds DRBG f ok k j := by
  subst hk
  induction l generalizing j with
  | nil => simp [h', rounds]
  | cons _ l ih =>
    simp only [List.forIn_cons, h, List.length_cons, rounds, bind_assoc]
    cases base w DRBG j with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]; split
      · exact ih _
      · exact h' _

variable {iterations : ℕ} {DRBG : Bases w} (odd : w % 2 = 1)

private theorem MillerRabin_eq [NeZero w] : MillerRabin w iterations DRBG odd = rounds DRBG
    (MillerRabin.round w (factorTwos (w - 1)).2 ((w - 1) / 2 ^ (factorTwos (w - 1)).2) ·) true iterations 0 := by
  refine loop_eq_rounds DRBG _ _ _ _ _ (by simp [between]) _ _ (fun _ s => ?_) (by rintro ⟨_ | _, _⟩ <;> rfl)
  refine congrArg (Option.bind _) (funext fun r => ?_)
  dsimp only; split <;> simp_all

private theorem EnhancedMillerRabin_eq [NeZero w] : EnhancedMillerRabin w iterations DRBG odd = rounds DRBG
    (EnhancedMillerRabin.round w (factorTwos (w - 1)).2 ((w - 1) / 2 ^ (factorTwos (w - 1)).2) ·) .probablyPrime
    iterations 0 := by
  refine loop_eq_rounds DRBG _ _ _ _ _ (by simp [between]) _ _ (fun _ s => ?_) (by rintro ⟨_ | _, _⟩ <;> rfl)
  refine congrArg (Option.bind _) (funext fun r => ?_)
  dsimp only; split <;> simp_all

private theorem basesFrom_zero (n : ℕ) : basesFrom DRBG 0 n = bases DRBG n := by
  rw [basesFrom, bases, List.range_eq_range']

private theorem mem_bases {n : ℕ} (h : b ∈ bases DRBG n) : 1 < b ∧ b < w - 1 := by
  simpa using (List.mem_filter.1 h).2

/-- B.3.1: the result is PROBABLY PRIME if and only if there are `iterations` bases and the first so many pass. -/
theorem MillerRabin_eq_true [NeZero w] (e : w - 1 = 2 ^ a * m) (hm : Odd m) :
    MillerRabin w iterations DRBG odd = some true ↔
      ∃ n, (bases DRBG n).length = iterations ∧ ∀ b ∈ bases DRBG n, MillerRabin.round w a m b := by
  simp only [MillerRabin_eq, rounds_eq_some, steps e hm, basesFrom_zero]
  refine exists_congr fun n => ⟨fun ⟨_, h⟩ => h.elim (fun h => ?_) (by simp +contextual), by simp +contextual⟩
  simpa using List.find?_some h

/-- B.3.1: the result is COMPOSITE if and only if one of the first `iterations` bases fails. -/
theorem MillerRabin_eq_false [NeZero w] (e : w - 1 = 2 ^ a * m) (hm : Odd m) :
    MillerRabin w iterations DRBG odd = some false ↔
      ∃ n, (bases DRBG n).length ≤ iterations ∧ ∃ b ∈ bases DRBG n, ¬MillerRabin.round w a m b := by
  simp only [MillerRabin_eq, rounds_eq_some, steps e hm, basesFrom_zero]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  cases h : ((bases DRBG n).map (MillerRabin.round w a m ·)).find? (· ≠ true) with
  | none => simpa using h
  | some s =>
    have := List.find?_some h; have := List.mem_of_find?_eq_some h
    simp_all

/-- B.3.1, B.3.2: for `w = 1` and `w = 3` no string passes step 4.2, so that the tests do not end. -/
theorem never_ends (hw : w ≤ 3) (h : 0 < iterations) :
    MillerRabin w iterations DRBG odd = none ∧ EnhancedMillerRabin w iterations DRBG odd = none := by
  have : NeZero w := ⟨by omega⟩
  have : base w DRBG 0 = none := Option.eq_none_iff_forall_ne_some.2 fun (b, n) h => by
    have := (base_eq_some ..).1 h; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 h
  simp [MillerRabin_eq, EnhancedMillerRabin_eq, rounds, this]

private theorem split_pred (odd : w % 2 = 1) (hw : 1 < w) : ∃ a m, w - 1 = 2 ^ a * m ∧ Odd m ∧ 0 < a := by
  obtain ⟨h, e, hm⟩ := factorTwos_largest (k := w - 1) (by omega)
  exact ⟨_, _, e, hm, h.2 (show 2 ^ 1 ∣ w - 1 by omega)⟩

/-- B.3.1: a prime is never COMPOSITE, and it is PROBABLY PRIME as soon as there are enough bases. -/
theorem MillerRabin_prime (hw : w.Prime) : MillerRabin w iterations DRBG odd ≠ some false ∧
    (MillerRabin w iterations DRBG odd = some true ↔ ∃ n, (bases DRBG n).length = iterations) := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨a, m, e, hm, ha⟩ := split_pred odd hw.one_lt
  have pass (n b) (h : b ∈ bases DRBG n) : MillerRabin.round w a m b :=
    have := mem_bases h
    MillerRabin.round_prime hw e ha (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [Ne, MillerRabin_eq_false odd e hm, MillerRabin_eq_true odd e hm]
  exact ⟨fun ⟨n, _, b, h, no⟩ => no (pass n b h), exists_congr fun n => and_iff_left (pass n)⟩

/-! ## B.3.2 -/

namespace EnhancedMillerRabin

/-- B.3.2, steps 4.12 to 4.14. -/
def verdict (w x : ℕ) : Status :=
  if Int.gcd (x - 1) w > 1 then .compositeWithFactor (Int.gcd (x - 1) w) else .compositeNotPrimePower

private theorem round_cases [NeZero w] (hw : 1 < w) (ha : 0 < a) (hb : ¬b.gcd w > 1) :
    (∃ j < a, b ^ (2 ^ j * m) % w = w - 1 ∨ j = 0 ∧ b ^ m % w = 1) ∧ round w a m b = .probablyPrime ∨
    (∀ j < a, b ^ (2 ^ j * m) % w ≠ w - 1) ∧ b ^ m % w ≠ 1 ∧ ∃ j ≤ a, let x := b ^ (2 ^ j * m) % w
      x ≠ 1 ∧ (j < a → x ^ 2 % w = 1) ∧ round w a m b = verdict w x := by
  have loop {α : Type} (l : List α) (k x : ℕ) (h : b ^ k % w ≠ w - 1) (h1 : b ^ k % w ≠ 1) :
      let s := (forIn (m := Id) l ((none : Option Status), b ^ k % w, x) fun _ s =>
        if s.2.1 ^ 2 % w = w - 1 then pure (.done (some .probablyPrime, s.2.1 ^ 2 % w, s.2.1))
        else if s.2.1 ^ 2 % w = 1 then pure (.done (none, s.2.1 ^ 2 % w, s.2.1))
        else pure (.yield (none, s.2.1 ^ 2 % w, s.2.1))).run
      (∃ j < l.length + 1, b ^ (2 ^ j * k) % w = w - 1) ∧ s.1 = some .probablyPrime ∨
      (∀ j < l.length + 1, b ^ (2 ^ j * k) % w ≠ w - 1) ∧ s.1 = none ∧
        (s.2.1 = b ^ (2 ^ l.length * k) % w ∧ s.2.1 ≠ 1 ∨
          s.2.1 = 1 ∧ ∃ j < l.length, s.2.2 = b ^ (2 ^ j * k) % w ∧ s.2.2 ≠ 1 ∧ s.2.2 ^ 2 % w = 1) := by
    induction l generalizing k x with
    | nil => simp [h, h1]
    | cons _ l ih =>
      simp only [List.forIn_cons, square, List.length_cons, Nat.exists_lt_succ_left (n := l.length + 1),
        Nat.forall_lt_succ_left (n := l.length + 1)]
      simp only [pow_zero, one_mul, h, false_or, pow_succ 2, mul_assoc, Ne, not_false_eq_true, true_and]
      split
      · next h' => exact .inl ⟨⟨0, by omega, by simpa⟩, rfl⟩
      split
      · next h' h2 =>
        refine .inr ⟨fun j _ e => ?_, rfl, .inr ⟨h2, 0, by omega, by simp, h1, (square ..).trans h2⟩⟩
        rw [mul_comm, pow_mul, Nat.pow_mod, h2] at e
        simp [Nat.mod_eq_of_lt hw] at e; omega
      · refine (ih _ (b ^ k % w) ‹_› ‹_›).imp_right (.imp_right (.imp_right (.imp_right (.imp_right ?_))))
        exact fun ⟨j, hj, e⟩ => ⟨j + 1, by omega, by rwa [pow_succ, mul_assoc]⟩
  unfold round; simp only [powMod_eq, hb, ↓reduceIte]
  split
  · next h => exact .inl ⟨⟨0, ha, by simpa [or_comm] using h⟩, rfl⟩
  · next h =>
    have := loop (between 1 (a - 1)) m (b ^ m % w) (not_or.1 h).2 (not_or.1 h).1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 ha
    rw [show (between 1 (a + 1 - 1)).length = a by simp [between]] at this
    simp only [Id.run_bind] at *
    generalize (forIn (m := Id) (between 1 (a + 1 - 1)) _ _).run = s at this ⊢
    obtain ⟨⟨j, hj, e⟩, e'⟩ | ⟨no, e', h'⟩ := this
    · exact .inl ⟨⟨j, hj, .inl e⟩, by rw [e']; rfl⟩
    refine .inr ⟨no, (not_or.1 h).1, ?_⟩
    rw [e']; dsimp only
    obtain ⟨e, h1⟩ | ⟨h1, j, hj, e, h2, h3⟩ := h'
    · rw [if_yes h1]; split
      · next h2 =>
        refine ⟨a + 1, le_rfl, ?_⟩
        rw [pow_succ', mul_assoc, ← square, ← e]
        exact ⟨h2, by omega, by unfold verdict; split <;> rfl⟩
      · next h2 => exact ⟨a, by omega, e ▸ ⟨h1, fun _ => not_not.1 h2, by unfold verdict; split <;> rfl⟩⟩
    · rw [if_no (not_not.2 h1)]
      exact ⟨j, by omega, e ▸ ⟨h2, fun _ => h3, by unfold verdict; split <;> rfl⟩⟩

private theorem verdict_ne (x : ℕ) : verdict w x ≠ .probablyPrime := by unfold verdict; split <;> nofun

variable [NeZero w]

private theorem round_of_gcd (h : b.gcd w > 1) : round w a m b = .compositeWithFactor (b.gcd w) := by
  unfold round; exact if_yes h ..

/-- B.3.2: a round reaches step 4.15 if and only if the round of B.3.1 with the same base reaches step 4.7. -/
theorem round_iff (hw : 1 < w) (ha : 0 < a) (hm : 0 < m) :
    round w a m b = .probablyPrime ↔ MillerRabin.round w a m b := by
  rw [MillerRabin.round_iff hw ha]
  by_cases hb : b.gcd w > 1
  · refine iff_of_false (by simp [round_of_gcd hb]) fun h => ?_
    have : IsUnit (b : ZMod w) := h.elim (fun h => .of_pow_eq_one h hm.ne') fun ⟨j, _, h⟩ =>
      (isUnit_pow_iff (by positivity)).1 (h ▸ isUnit_one.neg)
    have := (ZMod.isUnit_iff_coprime ..).1 this
    omega
  · simp only [← Nat.cast_pow, ← eq_one_iff hw, ← eq_neg_one_iff hw]
    obtain ⟨⟨j, hj, h⟩, e⟩ | ⟨no, h1, j, -, -, -, e⟩ := round_cases (m := m) hw ha hb
    · exact iff_of_true e (h.elim (fun h => .inr ⟨j, hj, h⟩) fun h => .inl h.2)
    · exact iff_of_false (e ▸ verdict_ne _) (not_or.2 ⟨h1, fun ⟨j, hj, h⟩ => no j hj h⟩)

/-- B.3.2: the value `x` at step 4.12, which is reached from step 4.7.4, from 4.10 or from 4.11. The second and third
cases are the comments at 4.8 and 4.11. -/
theorem round_eq_verdict (hw : 1 < w) (e : w - 1 = 2 ^ a * m) (ha : 0 < a) (hb : b.gcd w = 1)
    (fails : round w a m b ≠ .probablyPrime) : ∃ x, round w a m b = verdict w x ∧ x ≠ 1 ∧
      ((∃ j, j + 1 < a ∧ x = b ^ (2 ^ j * m) % w) ∧ x ≠ w - 1 ∧ x ^ 2 % w = 1 ∨
        x = b ^ ((w - 1) / 2) % w ∧ x ≠ w - 1 ∧ x ^ 2 % w = 1 ∨
        x = b ^ (w - 1) % w) := by
  obtain ⟨no, -, j, hj, h1, h2, h⟩ := (round_cases (m := m) hw ha (by omega)).resolve_left fun h => fails h.2
  refine ⟨_, h, h1, ?_⟩
  obtain lt | rfl | gt := lt_trichotomy (j + 1) a
  · exact .inl ⟨⟨j, lt, rfl⟩, no j (by omega), h2 (by omega)⟩
  · exact .inr (.inl ⟨by rw [e, pow_succ', mul_assoc]; simp, no j (by omega), h2 (by omega)⟩)
  · exact .inr (.inr (by rw [e, show j = a by omega]))

/-- B.3.2, steps 4.4 and 4.13: a returned `g` is a factor of `w` other than `1` and `w`. -/
theorem round_factor {g : ℕ} (e : w - 1 = 2 ^ a * m) (ha : 0 < a) (hb : 1 < b ∧ b < w - 1)
    (h : round w a m b = .compositeWithFactor g) : g ∣ w ∧ 1 < g ∧ g < w := by
  by_cases hg : b.gcd w > 1
  · cases (round_of_gcd hg).symm.trans h
    exact ⟨Nat.gcd_dvd_right .., hg, (Nat.gcd_le_left _ (by omega)).trans_lt (by omega)⟩
  have := Nat.gcd_pos_of_pos_left w (show 0 < b by omega)
  obtain ⟨x, hx, h1, h2⟩ := round_eq_verdict (b := b) (by omega) e ha (by omega) (by simp [h])
  have lt : x < w := by
    obtain ⟨⟨_, _, rfl⟩, _⟩ | ⟨rfl, _⟩ | rfl := h2 <;> exact Nat.mod_lt _ (by omega)
  rw [h, verdict] at hx
  split at hx <;> cases hx
  exact ⟨Nat.gcd_dvd_right .., ‹_›, (Nat.gcd_le_left _ (by omega)).trans_lt (by omega)⟩

/-- B.3.2, step 4.14: `w` is not a power of a prime, and the step is reached from step 4.11 only. -/
theorem round_notPrimePower (hw : 1 < w) (e : w - 1 = 2 ^ a * m) (ha : 0 < a)
    (h : round w a m b = .compositeNotPrimePower) : ¬IsPrimePow w ∧ b ^ (w - 1) % w ≠ 1 := by
  have hb : b.gcd w = 1 := by
    have := Nat.gcd_pos_of_pos_right b (show 0 < w by omega)
    by_contra; rw [round_of_gcd (by omega)] at h; cases h
  obtain ⟨x, hx, h1, h2⟩ := round_eq_verdict hw e ha hb (by simp [h])
  rw [h, verdict] at hx
  split at hx; · cases hx
  have cop : IsCoprime (w : ℤ) (x - 1) := by
    have := Int.gcd_pos_of_ne_zero_right (x - 1 : ℤ) (show (w : ℤ) ≠ 0 by omega)
    rw [isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]; omega
  have root (lt : x < w) (ne : x ≠ w - 1) (sq : x ^ 2 % w = 1) : False := by
    have : (w : ℤ) ∣ (x - 1) * (x + 1) := ⟨(x ^ 2 / w : ℕ), by
      have := Nat.div_add_mod (x ^ 2) w; rw [sq] at this; zify at this ⊢; linear_combination -this⟩
    have := Int.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_left this)
    clear h2; omega
  obtain ⟨⟨_, _, rfl⟩, h2⟩ | ⟨rfl, h2⟩ | rfl := h2
  iterate 2 exact (root (Nat.mod_lt _ (by omega)) h2.1 h2.2).elim
  refine ⟨fun pp => ?_, h1⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 pp
  have d := dvd_pow_self p hk.ne'
  have : b ^ (p ^ k - 1) % p ^ k ≡ 1 [MOD p] := by
    obtain ⟨c, hc⟩ : p - 1 ∣ p ^ k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 k
    refine ((Nat.mod_modEq ..).of_dvd d).trans ?_
    simpa [hc, pow_mul] using (Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.Coprime.of_dvd_right d hb)).pow c
  exact (Nat.prime_iff_prime_int.1 hp).not_isUnit
    (cop.isUnit_of_dvd' (by exact_mod_cast d) (by simpa using this.symm.dvd))

end EnhancedMillerRabin

open EnhancedMillerRabin

/-- B.3.2: a result other than PROBABLY PRIME is that of the first base that fails, among the first `iterations`. -/
theorem EnhancedMillerRabin_eq_some [NeZero w] (e : w - 1 = 2 ^ a * m) (hm : Odd m) {s : Status}
    (hs : s ≠ .probablyPrime) : EnhancedMillerRabin w iterations DRBG odd = some s ↔
      ∃ n, (bases DRBG n).length ≤ iterations ∧
        ((bases DRBG n).map (round w a m ·)).find? (· ≠ .probablyPrime) = some s := by
  simp only [EnhancedMillerRabin_eq, rounds_eq_some, steps e hm, basesFrom_zero, hs, and_false, or_false]

/-- B.3.2 and B.3.1, on the same strings, end together and agree on PROBABLY PRIME. -/
theorem EnhancedMillerRabin_agrees : (decide <| · = .probablyPrime) <$> EnhancedMillerRabin w iterations DRBG odd =
    MillerRabin w iterations DRBG odd := by
  have : NeZero w := ⟨by omega⟩
  rw [MillerRabin_eq, EnhancedMillerRabin_eq]
  generalize 0 = j
  induction iterations generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [rounds]
    cases h : base w DRBG j with
    | none => rfl
    | some r =>
      have hw : 1 < w := by have := (base_eq_some ..).1 h; omega
      obtain ⟨a, m, e, hm, ha⟩ := split_pred odd hw
      simp only [steps e hm, Option.bind_some, round_iff hw ha hm.pos] at *
      split
      · exact ih _
      · simp_all [round_iff hw ha hm.pos]

private theorem exists_round {s : Status} (hs : s ≠ .probablyPrime)
    (h : EnhancedMillerRabin w iterations DRBG odd = some s) : ∃ (_ : NeZero w) (a m b : ℕ),
      w - 1 = 2 ^ a * m ∧ 0 < a ∧ (1 < b ∧ b < w - 1) ∧ round w a m b = s := by
  have : NeZero w := ⟨by omega⟩
  rw [EnhancedMillerRabin_eq, rounds_eq_some] at h
  obtain ⟨n, -, h | h⟩ := h
  · obtain ⟨b, hb, h⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    have hb := mem_bases (basesFrom_zero n ▸ hb)
    obtain ⟨a, m, e, hm, ha⟩ := split_pred odd (by omega)
    exact ⟨this, a, m, b, e, ha, hb, by simpa only [steps e hm] using h⟩
  · exact absurd h.2.2 hs

/-- B.3.2: PROVABLY COMPOSITE WITH FACTOR comes with a factor of `w` other than `1` and `w`. -/
theorem EnhancedMillerRabin_factor {g : ℕ}
    (h : EnhancedMillerRabin w iterations DRBG odd = some (.compositeWithFactor g)) :
    g ∣ w ∧ 1 < g ∧ g < w :=
  have ⟨_, _, _, _, e, ha, hb, h⟩ := exists_round odd (by simp) h
  round_factor e ha hb h

/-- B.3.2: PROVABLY COMPOSITE AND NOT A POWER OF A PRIME is said of such numbers only. -/
theorem EnhancedMillerRabin_notPrimePower
    (h : EnhancedMillerRabin w iterations DRBG odd = some .compositeNotPrimePower) :
    1 < w ∧ ¬w.Prime ∧ ¬IsPrimePow w :=
  have ⟨_, _, _, _, e, ha, hb, h⟩ := exists_round odd (by simp) h
  have h := (round_notPrimePower (by omega) e ha h).1
  ⟨by omega, mt Nat.Prime.isPrimePow h, h⟩

/-- B.3.2: each status occurs, and a factor is found at step 4.4 and after each of the steps 4.7.4, 4.10 and 4.11. -/
theorem EnhancedMillerRabin.round_examples :
    round 13 2 3 2 = .probablyPrime ∧ round 35 1 17 2 = .compositeNotPrimePower ∧
    round 15 1 7 6 = .compositeWithFactor 3 ∧ round 561 4 35 2 = .compositeWithFactor 33 ∧
    round 15 1 7 4 = .compositeWithFactor 3 ∧ round 9 3 1 2 = .compositeWithFactor 3 := by decide +kernel

/-! ## B.3 -/

/-- B.3: the options add conditions to B.3.1, and the choice between B.3.1 and B.3.2 changes nothing. -/
theorem Testing.test_eq (T : Testing) (DRBG : (w : ℕ) → Bases w) : T.test DRBG w =
    if ∃ L ∈ T.limit, ∃ p ≤ L.val, p.Prime ∧ p ∣ w ∧ p ≠ w then some false
    else (· && (!T.lucas || Lucas w)) <$> MillerRabin w T.iterations (DRBG w) := by
  have table (L : ℕ) : (∃ p ∈ primesUpTo L, p.val ∣ w ∧ p.val ≠ w) ↔ ∃ p ≤ L, p.Prime ∧ p ∣ w ∧ p ≠ w := by
    simp only [mem_primesUpTo]
    exact ⟨fun ⟨p, h, h'⟩ => ⟨p, h.1, h.2, h'⟩, fun ⟨p, h, hp, h'⟩ => ⟨⟨p, hp.pos⟩, ⟨h, hp⟩, h'⟩⟩
  simp only [test, odd, table, ← EnhancedMillerRabin_agrees odd]
  cases T.limit <;> cases T.enhanced <;> simp [EnhancedMillerRabin_agrees odd, Option.map_eq_bind]

/-- B.3: the primes that can be refused are 2, and 5 and 11 with the Lucas test. -/
theorem Testing.test_prime (T : Testing) (DRBG : (w : ℕ) → Bases w) (hw : w.Prime) (h : T.test DRBG w = some false) :
    w = 2 ∨ T.lucas ∧ (w = 5 ∨ w = 11) := by
  refine hw.eq_two_or_odd.imp_right fun odd => ?_
  rw [test_eq odd, if_no fun ⟨_, _, p, _, hp, d, ne⟩ => ne ((Nat.prime_dvd_prime_iff_eq hp hw).1 d)] at h
  obtain ⟨s, e, h⟩ := Option.map_eq_some_iff.1 h
  have := (MillerRabin_prime (iterations := T.iterations) (DRBG := DRBG w) odd hw).1
  have := Lucas_prime hw odd
  cases s <;> grind

/-- B.3: even numbers are refused. -/
theorem Testing.test_even (T : Testing) (DRBG : (w : ℕ) → Bases w) (h : w % 2 = 0) : T.test DRBG w = some false := by
  simp [test, h]

end Standards.Fips186
