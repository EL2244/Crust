import ShiftConjugacy.Equivalences
import ShiftConjugacy.Periods.ClosedPaths
/-!
# Periodic orbits

The traces of the powers of A determine the orbit counts, so shift equivalent matrices have the same ones. An infinite
mixing shift has orbits of every large length.
-/
namespace ShiftConjugacy
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {k c : ℕ}

/-! ## Counting orbits -/

/-- There are finitely many points of each least period. -/
theorem Periods.exists_finset (A : Matrix ι ι ℕ) (hk : 0 < k) :
    ∃ s : Finset (ℤ → Edge ι), ∀ x, x ∈ edgeShift A ∧ leastPeriod x = k ↔ x ∈ s := by
  obtain ⟨s, hs, -⟩ := count_periodic A hk
  refine ⟨{x ∈ s | leastPeriod x = k}, fun x => ?_⟩
  rw [mem_filter, hs, periodic_natCast_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.dvd⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The division in the definition of `orbitCount` is exact. -/
theorem card_leastPeriod (A : Matrix ι ι ℕ) (hk : 0 < k) :
    Nat.card {x // x ∈ edgeShift A ∧ leastPeriod x = k} = k * orbitCount A k := by
  obtain ⟨s, hs⟩ := Periods.exists_finset A hk
  refine (Nat.mul_div_cancel' ?_).symm
  simp only [hs, Nat.card_eq_finsetCard]
  exact Periods.dvd_card hk s (fun x h => ((hs x).2 h).2) fun x h a =>
    (hs _).1 ⟨shift_mem ((hs x).2 h).1 a, (Periods.leastPeriod_shift a x).trans ((hs x).2 h).2⟩

theorem orbitCount_pos (A : Matrix ι ι ℕ) (hk : 0 < k) : 0 < orbitCount A k ↔ ∃ x ∈ edgeShift A, leastPeriod x = k := by
  obtain ⟨s, hs⟩ := Periods.exists_finset A hk
  rw [← Nat.mul_pos_iff_of_pos_left hk, ← card_leastPeriod A hk]
  simp only [hs, Nat.card_eq_finsetCard, card_pos, Finset.Nonempty]

/-- tr A^k = ∑ d o_d over the divisors d of k. -/
theorem trace_pow (hA : Nonneg A) (hk : 0 < k) : (A ^ k).trace = (∑ d ∈ k.divisors, d * orbits A d : ℕ) := by
  obtain ⟨A, rfl⟩ := hA.exists_nat
  obtain ⟨s, hs, card⟩ := Periods.count_periodic A hk
  simp only [Periods.periodic_natCast_iff] at hs
  have cast : (toInt A ^ k).trace = ((A ^ k).trace : ℕ) := by simp [← toInt_pow, trace]
  rw [cast, ← card, Nat.cast_inj, card_eq_sum_card_fiberwise (f := leastPeriod) (t := k.divisors)
    fun x hx => Nat.mem_divisors.2 ⟨((hs x).1 hx).2, hk.ne'⟩]
  refine sum_congr rfl fun d hd => ?_
  rw [orbits_toInt, ← card_leastPeriod A (Nat.pos_of_mem_divisors hd)]
  exact (Nat.subtype_card _ fun x => by have := Nat.dvd_of_mem_divisors hd; aesop).symm

/-- Fermat's little theorem for traces. -/
theorem Periods.trace_pow_prime (A : Matrix ι ι ℤ) {p : ℕ} (hp : p.Prime) : (p : ℤ) ∣ (A ^ p).trace - A.trace := by
  have := Fact.mk hp
  have fermat := ZMod.trace_pow_card (A.map (Int.castRingHom (ZMod p)))
  rw [ZMod.pow_card, ← Matrix.map_pow, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace] at fermat
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 fermat.symm

/-- **Shift equivalent matrices have the same traces.** They agree for exponents beyond the lag. The others are
congruent to these modulo large primes. -/
theorem IsEquivalence.trace_eq (h : IsEquivalence A B R) (hk : 0 < k) : (A ^ k).trace = (B ^ k).trace := by
  obtain ⟨S, l, h⟩ := h
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (l + ((A ^ k).trace - (B ^ k).trace).natAbs + 1)
  have beyond : ((A ^ k) ^ p).trace = ((B ^ k) ^ p).trace := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' (show l ≤ k * p from le_trans (by omega) (Nat.le_mul_of_pos_left p hk))
    rw [← pow_mul, ← pow_mul, e, pow_add A, ← h.RS, ← Matrix.mul_assoc, pow_intertwine h.AR, trace_mul_comm,
      ← Matrix.mul_assoc, h.SR, ← pow_add, add_comm]
  have := dvd_sub (Periods.trace_pow_prime (B ^ k) hp) (Periods.trace_pow_prime (A ^ k) hp)
  rw [beyond, sub_sub_sub_cancel_left] at this
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega))

/-- The orbit counts and the traces determine each other. -/
theorem orbits_eq_iff_traces (hA : Nonneg A) (hB : Nonneg B) :
    orbits A = orbits B ↔ ∀ k, 0 < k → (A ^ k).trace = (B ^ k).trace := by
  refine ⟨fun h k hk => by rw [trace_pow hA hk, trace_pow hB hk, h], fun h => funext fun k => ?_⟩
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [orbits, orbitCount]
  have := h k hk
  rw [trace_pow hA hk, trace_pow hB hk, Nat.cast_inj, ← Nat.cons_self_properDivisors hk.ne', sum_cons, sum_cons,
    sum_congr rfl fun d hd => by rw [ih d (Nat.mem_properDivisors.1 hd).2]] at this
  exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel this)

theorem IsEquivalence.orbits_eq (h : IsEquivalence A B R) (hA : Nonneg A) (hB : Nonneg B) : orbits A = orbits B :=
  (orbits_eq_iff_traces hA hB).2 fun _ => h.trace_eq

/-! ## Mixing shifts -/

theorem Periods.length_pos [Nonempty ι] (h : ∀ i j, 2 ≤ (A ^ c) i j) : 0 < c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Nat.pos_of_ne_zero fun e => ?_
  simpa [e] using h i i

/-- The number of paths doubles at least every `c` steps. -/
theorem Periods.many_paths [Nonempty ι] (hA : Nonneg A) (h : ∀ i j, 2 ≤ (A ^ c) i j) (a : ℕ) (hk : c * (a + 1) ≤ k)
    (i j : ι) : 2 ^ (a + 1) ≤ (A ^ k) i j := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    induction a with
    | zero => simpa using h i j
    | succ a ih =>
      rw [mul_add_one c (a + 1), pow_add A, pow_succ]
      exact (mul_le_mul ih (h j j) zero_le_two (hA.pow _ i j)).trans ((hA.pow _).le_mul (hA.pow _) i j j)
  | succ k _ ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (length_pos h)
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero
      (show (A * A ^ c) i i ≠ 0 by rw [← pow_succ']; exact (two_pos.trans_le (h i i)).ne')
    have edge : 1 ≤ A i l := (hA i l).lt_of_ne' (left_ne_zero_of_mul hl)
    rw [pow_succ' A]
    exact ((ih l).trans (le_mul_of_one_le_left (hA.pow k l j) edge)).trans (hA.le_mul (hA.pow k) i l j)

/-- Doubling every `c` steps passes k + 2 within k/2 steps, once `k` is large. -/
theorem Periods.exists_doublings (hc : 0 < c) (hk : 100 * (c + 1) ^ 2 ≤ k) :
    ∃ a, 2 * c * (a + 1) ≤ k ∧ k + 2 ≤ 2 ^ (a + 1) := by
  have big : 4 * c + 4 ≤ k / (2 * c) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have square : ∀ b, 4 ≤ b → b * b ≤ 2 ^ b := Nat.le_induction le_rfl fun b hb ih => by rw [pow_succ]; nlinarith
  have low := Nat.mul_div_le k (2 * c)
  have high := Nat.lt_mul_div_succ k (show 0 < 2 * c by omega)
  generalize k / (2 * c) = b at *
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
  exact ⟨a, low, le_trans (by nlinarith) (square _ (by omega))⟩

/-- So the closed paths of length `k` far outnumber those of any length up to k/2. -/
theorem Periods.trace_growth [Nonempty ι] (hA : Nonneg A) (h : ∀ i j, 2 ≤ (A ^ c) i j) (hk : 100 * (c + 1) ^ 2 ≤ k)
    {d : ℕ} (hd : 2 * d ≤ k) : (k + 2) * (A ^ d).trace ≤ (A ^ k).trace := by
  obtain ⟨a, short, large⟩ := exists_doublings (length_pos h) hk
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ k by omega)
  rw [trace, mul_sum, pow_add A e]
  refine sum_le_sum fun i _ =>
    le_trans (mul_le_mul_of_nonneg_right ?_ (hA.pow d i i)) ((hA.pow e).le_mul (hA.pow d) i i i)
  exact le_trans (by exact_mod_cast large) (many_paths hA h a (by nlinarith) i i)

/-- If the period `k` is missing, every closed path of length `k` repeats a shorter one. -/
theorem Periods.trace_le_of_missing (hA : Nonneg A) (hk : 0 < k) (missing : orbits A k = 0) :
    (A ^ k).trace ≤ ∑ d ∈ k.properDivisors, (A ^ d).trace := by
  rw [trace_pow hA hk, ← Nat.cons_self_properDivisors hk.ne', sum_cons, missing, mul_zero, zero_add, Nat.cast_sum]
  refine sum_le_sum fun d hd => ?_
  have pos := Nat.pos_of_mem_properDivisors hd
  rw [trace_pow hA pos, ← Nat.cons_self_properDivisors pos.ne', sum_cons]
  omega

/-- **A mixing shift has every period beyond an explicit bound.** There are too many closed paths of length `k` for all
of them to repeat shorter ones. -/
theorem orbits_pos_of_two_paths [Nonempty ι] (hA : Nonneg A) (h : ∀ i j, 2 ≤ (A ^ c) i j) (hk : 100 * (c + 1) ^ 2 ≤ k) :
    0 < orbits A k := by
  have some : 0 < (A ^ k).trace := by
    refine lt_of_lt_of_le (mul_pos (by omega) ?_) (Periods.trace_growth hA h hk (d := 0) k.zero_le)
    rw [pow_zero, trace_one]
    exact Int.natCast_pos.2 Fintype.card_pos
  refine Nat.pos_of_ne_zero fun missing => ?_
  have short (d) (hd : d ∈ k.properDivisors) : 2 * d ≤ k :=
    (Nat.mul_le_mul_right d (Nat.one_lt_div_of_mem_properDivisors hd)).trans (k.div_mul_le_self d)
  have few : (k + 2) * (A ^ k).trace ≤ k * (A ^ k).trace := calc
    _ ≤ (k + 2) * ∑ d ∈ k.properDivisors, (A ^ d).trace :=
      mul_le_mul_of_nonneg_left (Periods.trace_le_of_missing hA (lt_of_lt_of_le (by positivity) hk) missing) (by omega)
    _ ≤ #k.properDivisors • (A ^ k).trace := by
      rw [mul_sum]
      exact sum_le_card_nsmul _ _ _ fun d hd => Periods.trace_growth hA h hk (short d hd)
    _ ≤ k * (A ^ k).trace := by
      rw [nsmul_eq_mul]
      gcongr
      exact (card_le_card Nat.properDivisors_subset_divisors).trans k.card_divisors_le_self
  linarith

theorem Mixing.eventually_orbits_pos (h : Mixing A) : ∃ q, ∀ k, q ≤ k → 0 < orbits A k :=
  let ⟨hA, _, _, h⟩ := h; ⟨_, fun _ => orbits_pos_of_two_paths hA h⟩

theorem infinite_of_long_orbits {A : Matrix ι ι ℕ} (q : ℕ) (h : ∀ k, q ≤ k → 0 < orbitCount A k) :
    (edgeShift A).Infinite :=
  .of_image leastPeriod ((Set.Ioi_infinite q).mono fun k (hk : q < k) => (orbitCount_pos A hk.pos).1 (h k hk.le))

omit [Fintype ι] [DecidableEq ι] in
/-- With one vertex and at most one loop, there is at most one point. -/
theorem two_le_of_infinite [Subsingleton ι] {A : Matrix ι ι ℕ} (infinite : (edgeShift A).Infinite) (i j : ι) :
    2 ≤ A i j := by
  refine by_contra fun h =>
    infinite ((Set.finite_singleton fun _ => (⟨i, j, 0⟩ : Edge ι)).subset fun y hy => funext fun s => ?_)
  have := (hy s).1
  rw [Subsingleton.elim (y s).src i, Subsingleton.elim (y s).tgt j] at this
  exact Edge.ext (Subsingleton.elim ..) (Subsingleton.elim ..) (show (y s).num = 0 by omega)

/-- With two vertices to pass through, there are two paths of twice the length. -/
theorem Primitive.mixing [Nontrivial ι] {A : Matrix ι ι ℕ} (h : Primitive A) : Mixing (toInt A) := by
  obtain ⟨k, _, pos⟩ := primitive_iff.1 h
  obtain ⟨u, v, ne⟩ := exists_pair_ne ι
  refine ⟨nonneg_toInt A, ⟨u⟩, k + k, fun i j => ?_⟩
  rw [← toInt_pow, toInt_apply, pow_add, Matrix.mul_apply]
  exact Int.ofNat_le.2 <| le_trans (Nat.add_le_add (Nat.mul_pos (pos i u) (pos u j)) (Nat.mul_pos (pos i v) (pos v j)))
    ((sum_pair (f := fun l => (A ^ k) i l * (A ^ k) l j) ne).ge.trans (sum_le_sum_of_subset (subset_univ _)))

/-- The form of mixing that the proofs use is the one in the statements. -/
theorem mixing_toInt (A : Matrix ι ι ℕ) : Mixing (toInt A) ↔ InfiniteMixing A := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.eventually_orbits_pos
    obtain ⟨-, _, k, two⟩ := h
    refine ⟨primitive_iff.2 ⟨k, Periods.length_pos two, fun i j => ?_⟩, infinite_of_long_orbits q hq⟩
    have := two i j
    rw [← toInt_pow, toInt_apply] at this
    omega
  · rintro ⟨primitive, infinite⟩
    obtain ⟨x, -⟩ := infinite.nonempty
    obtain _ | _ := subsingleton_or_nontrivial ι
    · exact ⟨nonneg_toInt A, ⟨(x 0).src⟩, 1, fun i j => by
        rw [pow_one]; exact Int.ofNat_le.2 (two_le_of_infinite infinite i j)⟩
    · exact primitive.mixing

end ShiftConjugacy
