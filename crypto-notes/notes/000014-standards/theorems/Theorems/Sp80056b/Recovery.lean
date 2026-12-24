import Standards.Sp80056b
import Theorems.Fips186.Numbers

/-! SP 800-56B, Appendix C: both methods recover the prime factors, and what they return is a factorization. -/
namespace Standards.Sp80056b
open Finset
open Rfc8017 (Positive)
open Sp800186 (factorTwos)
variable {p q t r g y : ℕ}

/-! ## C.1 -/

section
variable {n e d : Positive} {p' q' : ℕ}

/-- C.1, step 2. -/
theorem factorTwos_even {m : ℕ} (h0 : m ≠ 0) (even : m % 2 ≠ 1) : let (r, t) := factorTwos m
    m = 2 ^ t * r ∧ IsGreatest {r | Odd r ∧ r ∣ m} r ∧ 1 ≤ t := by
  have ⟨e, odd⟩ := Fips186.factorTwos_eq h0
  generalize factorTwos m = x at *
  obtain ⟨r, t⟩ := x
  subst e
  refine ⟨rfl, ⟨⟨Nat.odd_iff.2 odd, Dvd.intro_left _ rfl⟩, fun s ⟨hs, h⟩ => ?_⟩, Nat.pos_of_ne_zero ?_⟩
  · exact Nat.le_of_dvd (by dsimp only at odd; omega)
      ((hs.coprime_two_right.pow_right t).dvd_of_dvd_mul_left h)
  · rintro rfl; simp [odd] at even

namespace probabilistic

private theorem square (x k n : ℕ) : (x ^ k % n) ^ 2 % n = x ^ (2 * k) % n := by
  rw [← Nat.pow_mod, ← pow_mul, mul_comm]

private theorem neg_one_sq : (n - 1) ^ 2 % n.val = 1 % n := by
  obtain ⟨_ | _ | n, h⟩ := n
  · omega
  · simp
  · exact (show (n + 1) ^ 2 = 1 + n * (n + 2) by ring) ▸ Nat.add_mul_mod_self_right ..

/-- After `±1` the powers are `±1`. -/
private theorem later {k : ℕ} (h : g ^ k % n = 1 ∨ g ^ k % n = n - 1) (i : ℕ) :
    g ^ (2 ^ i * k) % n = 1 ∨ g ^ (2 ^ i * k) % n = n - 1 := by
  obtain _ | i := i
  · simpa using h
  have : g ^ (2 * k) % n = 1 % n := by rcases h with h | h <;> rw [← square, h] <;> simp [neg_one_sq]
  rw [pow_succ, mul_assoc, mul_comm, pow_mul, Nat.pow_mod, this, ← Nat.pow_mod, one_pow]
  rcases (Nat.succ_le_of_lt n.2).eq_or_lt with h | h
  · simp [← h]
  · exact .inl (Nat.mod_eq_of_lt h)

/-- C.1, steps 3b to 3g: the iteration goes to step 5 with a square root of 1 other than `±1` among the powers
`g^(2^i r)`. -/
theorem iteration_eq_some : iteration n t r g = some y ↔
    ∃ i < max t 1, y = g ^ (2 ^ i * r) % n ∧ y ≠ 1 ∧ y ≠ n - 1 ∧ y ^ 2 % n = 1 := by
  have loop {α : Type} (l : List α) (k : ℕ) (h : ¬(g ^ k % n = 1 ∨ g ^ k % n = n - 1)) :
      let s := (forIn (m := Id) l ((none : Option (Option ℕ)), g ^ k % n) fun _ s =>
        if s.2 ^ 2 % n = 1 then pure (.done (some (some s.2), s.2))
        else if s.2 ^ 2 % n = n - 1 then pure (.done (some none, s.2)) else pure (.yield (none, s.2 ^ 2 % n))).run
      s.1.getD (if s.2 ^ 2 % n = 1 then some s.2 else none) = some y ↔
        ∃ i < l.length + 1, y = g ^ (2 ^ i * k) % n ∧ y ≠ 1 ∧ y ≠ n - 1 ∧ y ^ 2 % n = 1 := by
    induction l generalizing k with
    | nil => simp; grind
    | cons _ l ih =>
      simp only [List.forIn_cons, List.length_cons, Nat.exists_lt_succ_left (n := l.length + 1)]
      simp only [pow_zero, one_mul, pow_succ 2, mul_assoc]
      have := later (g := g) (n := n) (k := 2 * k)
      rw [← square] at this
      split
      · simp; grind
      split
      · simp; grind
      · have := ih (2 * k)
        rw [← square] at this
        exact (this (by grind)).trans (by grind)
  unfold iteration; simp only [powMod_eq]
  split
  · next h => have := later h; simp; grind
  · next h =>
    rw [← show (between 1 (t - 1)).length + 1 = max t 1 by simp [between]; omega]
    refine .trans ?_ (loop _ _ h)
    simp only [Id.run_bind]
    split <;> simp [*]

private theorem iteration_zero : iteration n t 0 g = none := Option.eq_none_iff_forall_ne_some.2 fun y h => by
  obtain ⟨i, -, e, h1, h2, -⟩ := iteration_eq_some.1 h
  have := later (g := g) (n := n) (k := 0) (by rcases n with ⟨_ | _ | _, _⟩ <;> simp at *) i
  simp only [mul_zero] at *; omega

/-- C.1, step 3a: only a `g` prime to `n` can lead to step 5. -/
theorem coprime_of_iteration (h : iteration n t r g = some y) : g.Coprime n := by
  have : r ≠ 0 := by rintro rfl; simp [iteration_zero] at h
  obtain ⟨i, -, rfl, -, -, h⟩ := iteration_eq_some.1 h
  rw [square] at h
  exact (Nat.coprime_pow_left_iff (n := 2 * (2 ^ i * r)) (by positivity) ..).1
    (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h]; simp)

/-- C.1, step 5: the value `y` reveals a proper factor. -/
theorem gcd_of_iteration (h : iteration n t r g = some y) : 1 < (y - 1).gcd n ∧ (y - 1).gcd n < n := by
  obtain ⟨i, -, e, h1, h2, h⟩ := iteration_eq_some.1 h
  have : y < n := e ▸ Nat.mod_lt _ n.2
  have : y ≠ 0 := by rintro rfl; simp at h
  have := Nat.gcd_le_left (m := y - 1) n (by omega)
  have := Nat.gcd_pos_of_pos_right (y - 1) n.2
  refine ⟨by_contra fun co => ?_, by omega⟩
  have dvd : n.val ∣ (y + 1) * (y - 1) := by
    rw [← Nat.sq_sub_sq, one_pow]; exact h ▸ Nat.dvd_sub_mod _
  have := Nat.le_of_dvd y.succ_pos ((show (y - 1).Coprime n by unfold Nat.Coprime; omega).symm.dvd_of_dvd_mul_right dvd)
  omega

/-- The units modulo `u v` for which no power is a square root of 1 other than `±1` have one power `±1` in common, so
a unit whose power is `-1` modulo `u` and `1` modulo `v` takes them to the others. -/
private theorem exists_shift {u v : ℕ} (co : u.Coprime v) (hu : 2 < u) (hv : 2 < v) (hr : Odd r)
    (one : ∀ x : (ZMod (u * v))ˣ, x ^ (2 ^ t * r) = 1) (Root : (ZMod (u * v))ˣ → Prop)
    (root : ∀ x, Root x ↔ ∃ i < t, let z := x ^ (2 ^ i * r); z ≠ 1 ∧ z ≠ -1 ∧ z ^ 2 = 1) :
    ∃ s, ∀ x, ¬Root x → Root (x * s) := by
  classical
  have := Fact.mk hu; have := Fact.mk hv
  let P (j : ℕ) := ∃ x : (ZMod (u * v))ˣ, x ^ (2 ^ j * r) = -1
  obtain ⟨w, hw⟩ : P (Nat.findGreatest P t) := Nat.findGreatest_spec t.zero_le ⟨-1, by simp [hr.neg_one_pow]⟩
  have largest (j) (hj : j ≤ t) : P j → j ≤ Nat.findGreatest P t := Nat.le_findGreatest hj
  generalize Nat.findGreatest P t = k at *
  have sign (x) (hx : ¬Root x) : x ^ (2 ^ k * r) = 1 ∨ x ^ (2 ^ k * r) = -1 := by
    have (j) (hj : j ≤ t) (h : x ^ (2 ^ j * r) = 1) : x ^ r = 1 ∨ ∃ i ≤ t, x ^ (2 ^ i * r) = -1 := by
      induction j with
      | zero => exact .inl (by simpa using h)
      | succ j ih =>
        by_contra no
        exact hx ((root x).2 ⟨j, hj, fun e => no (ih (by omega) e), fun e => no (.inr ⟨j, by omega, e⟩),
          by rw [← h, ← pow_mul, pow_succ, mul_right_comm]⟩)
    rcases this t le_rfl (one x) with h | ⟨j, hj, h⟩
    · exact .inl (by rw [pow_mul', h, one_pow])
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (largest j hj ⟨x, h⟩)
      rw [pow_add, mul_right_comm, pow_mul, h]; exact neg_one_pow_eq_or ..
  let c := ZMod.chineseRemainder co
  have pow (j : ℕ) : c (c.symm ((c w).1, 1) ^ j) = ((c (w ^ j)).1, 1) := by simp
  have hw' : (w : ZMod (u * v)) ^ (2 ^ k * r) = -1 := by simpa using Units.ext_iff.1 hw
  have := hr.pos
  refine ⟨.ofPowEqOne (c.symm ((c w).1, 1)) (2 ^ k * r * 2) (c.injective ?_) (by positivity), fun x hx => ?_⟩
  · rw [pow, pow_mul, hw']; simp [Prod.ext_iff]
  by_contra hs
  have := sign _ hs
  rcases sign x hx with h | h <;> simp only [mul_pow, h, Units.ext_iff] at this <;>
    rcases this with e | e <;> replace e := congrArg c e <;>
    simp [-map_pow, pow, hw', Prod.ext_iff, ZMod.neg_one_ne_one, ZMod.neg_one_ne_one.symm] at e

/-- C.1, Note 1: under the assumptions, for distinct odd primes and `de > 1`, step 1 passes and at least half of the
`φ(n)` values `g` prime to `n` lead to step 5. -/
theorem totient_le (hp : p.Prime) (hq : q.Prime) (odd : Odd p ∧ Odd q) (ne : p ≠ q) (hn : n = p * q)
    (h1 : 1 < d.val * e.val) (h : d * e ≡ 1 [MOD (p - 1).lcm (q - 1)]) :
    let m := d.val * e.val - 1; let (r, t) := factorTwos m
    m % 2 ≠ 1 ∧ n.val.totient ≤ 2 * #{g ∈ range n | (iteration n t r g).isSome} := by
  classical
  have dvd := (Nat.modEq_iff_dvd' h1.le).1 h.symm
  have even : (d.val * e.val - 1) % 2 ≠ 1 := by
    obtain ⟨c, hc⟩ := odd.1
    have := ((show 2 ∣ p - 1 by omega).trans (Nat.dvd_lcm_left ..)).trans dvd
    omega
  have := factorTwos_even (by omega) even
  refine ⟨even, ?_⟩
  generalize factorTwos _ = x at *
  obtain ⟨r, t⟩ := x
  obtain ⟨hm, ⟨⟨hr, -⟩, -⟩, ht⟩ := this
  obtain ⟨n, pos⟩ := n
  obtain rfl : n = p * q := hn
  have : NeZero (p * q) := ⟨pos.ne'⟩
  have := Fact.mk hp; have := Fact.mk hq
  have two {p : ℕ} (hp : p.Prime) (odd : Odd p) : 2 < p := by have := hp.two_le; obtain ⟨_, _⟩ := odd; omega
  have co := (Nat.coprime_primes hp hq).2 ne
  have one (x : (ZMod (p * q))ˣ) : x ^ (2 ^ t * r) = 1 := by
    have fermat {p m : ℕ} [Fact p.Prime] {z : ZMod p} (hz : IsUnit z) (h : p - 1 ∣ m) : z ^ m = 1 := by
      obtain ⟨c, rfl⟩ := h; rw [pow_mul, ZMod.pow_card_sub_one_eq_one hz.ne_zero, one_pow]
    have ⟨h1, h2⟩ := Prod.isUnit_iff.1 (x.isUnit.map (ZMod.chineseRemainder co))
    refine Units.ext ((ZMod.chineseRemainder co).injective ?_)
    rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one]
    rw [hm, Nat.lcm_dvd_iff] at dvd
    exact Prod.ext (fermat h1 dvd.1) (fermat h2 dvd.2)
  have big : 1 < p * q := Nat.one_lt_mul_iff.2 ⟨hp.pos, hq.pos, .inl hp.one_lt⟩
  have eq1 (x : ℕ) : x % (p * q) = 1 ↔ (x : ZMod (p * q)) = 1 := by
    rw [← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt big]
  have eq2 (x : ℕ) : x % (p * q) = p * q - 1 ↔ (x : ZMod (p * q)) = -1 := by
    rw [show (-1 : ZMod (p * q)) = (p * q - 1 : ℕ) by rw [Nat.cast_pred pos]; simp, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (a := p * q - 1) (by omega)]
  let Root (x : (ZMod (p * q))ˣ) : Prop := (iteration ⟨p * q, pos⟩ t r x.val.val).isSome
  obtain ⟨s, hs⟩ := exists_shift co (two hp odd.1) (two hq odd.2) hr one Root fun x => by
    simp only [Root, Option.isSome_iff_exists, iteration_eq_some, max_eq_left ht]
    rw [exists_comm]
    simp [← Nat.pow_mod, eq1, eq2, Units.ext_iff]
  have : #{x | Root x} + #{x | ¬Root x} = #univ := card_filter_add_card_filter_not _
  have := card_le_card_of_injOn (s := {x | ¬Root x}) (t := {x | Root x}) (· * s) (by simpa [Set.MapsTo] using hs)
    (mul_left_injective s).injOn
  have := card_le_card_of_injOn (s := {x | Root x})
    (t := {g ∈ range (p * q) | (iteration ⟨p * q, pos⟩ t r g).isSome}) (·.val.val)
    (fun x hx => by simpa [ZMod.val_lt, Root] using hx) ((ZMod.val_injective _).comp Units.val_injective).injOn
  rw [← ZMod.card_units_eq_totient, ← card_univ]
  dsimp only; omega

/-- C.1, Note 1: among all `g` of step 3a the fraction can be below one half. For `n = 21` and `e = d = 5`, which
meet the assumptions, it is 6 of 21, and the bound of `totient_le` is attained. -/
theorem totient_le_21 : 5 * 5 ≡ 1 [MOD (7 - 1).lcm (3 - 1)] ∧ factorTwos (5 * 5 - 1) = (3, 3) ∧
    #{g ∈ range 21 | (iteration ⟨21, by decide⟩ 3 3 g).isSome} = 6 ∧ Nat.totient 21 = 12 := by
  decide +kernel

end probabilistic
open probabilistic

variable {g : ℕ → Fin n}

/-- C.1: steps 5 and 6 apply to the `y` of the first iteration that finds one. -/
theorem probabilistic_findSome : let m := d.val * e.val - 1; let (r, t) := factorTwos m
    probabilistic n e d g = if m % 2 = 1 then none else
      ((List.range' 1 100).findSome? fun i => iteration n t r (g i)).map fun y =>
        ((y - 1).gcd n, n.val / (y - 1).gcd n) := by
  have (b : ℕ) : List.range' 1 b = (between 1 b).map (·.val) :=
    List.ext_getElem (by simp [between]) (by simp [between])
  unfold probabilistic
  dsimp only
  split
  · rfl
  rw [this, List.findSome?_map]
  generalize between 1 100 = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.forIn_cons, List.findSome?_cons]
    rcases h : iteration n _ _ (g i) with _ | y <;> simp_all

/-- C.1: a returned pair is a factorization with both factors above 1, whether or not the assumptions hold. -/
theorem probabilistic_sound (h : probabilistic n e d g = some (p, q)) : p * q = n ∧ 1 < p ∧ 1 < q := by
  rw [probabilistic_findSome] at h
  split at h; · cases h
  obtain ⟨y, hy, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨i, -, hy⟩ := List.exists_of_findSome?_eq_some hy
  have ⟨h1, h2⟩ := gcd_of_iteration hy
  have := Nat.mul_div_cancel' (Nat.gcd_dvd_right (y - 1) n)
  exact ⟨this, h1, by_contra fun h => by nlinarith⟩

/-- C.1 and Note 3: a returned pair is the pair of prime factors, in either order. -/
theorem probabilistic_eq (hp : p.Prime) (hq : q.Prime) (hn : n = p * q) (h : probabilistic n e d g = some (p', q')) :
    (p', q') = (p, q) ∨ (p', q') = (q, p) := by
  have ⟨e, h1, h2⟩ := probabilistic_sound h
  rw [hn] at e
  rcases hp.dvd_mul.1 (e ▸ dvd_mul_right p q) with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [mul_assoc, Nat.mul_right_inj hp.ne_zero] at e
    obtain rfl := (hq.eq_one_or_self_of_dvd _ (Dvd.intro_left _ e)).resolve_left h2.ne'
    simp [(Nat.mul_eq_right hq.ne_zero).1 e]
  · rw [mul_left_comm, Nat.mul_right_inj hp.ne_zero] at e
    obtain rfl := (hq.eq_one_or_self_of_dvd _ (Dvd.intro _ e)).resolve_left h1.ne'
    simp [(Nat.mul_eq_left hq.ne_zero).1 e]

/-- C.1, step 4: the factors are not found if `m` is odd or no iteration goes to step 5. -/
theorem probabilistic_eq_none_iff : let m := d.val * e.val - 1; let (r, t) := factorTwos m
    probabilistic n e d g = none ↔ m % 2 = 1 ∨ ∀ i ∈ Icc 1 100, iteration n t r (g i) = none := by
  dsimp only
  rw [probabilistic_findSome]
  split
  · simp [*]
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff, List.mem_range'_1, mem_Icc, Nat.lt_one_add_iff, *,
    false_or]

/-- C.1, Note 1: of the `n^100` choices of the values `g`, at most the share `(1 - φ(n) / 2n)^100` miss the factors. -/
theorem probabilistic_misses (hp : p.Prime) (hq : q.Prime) (odd : Odd p ∧ Odd q) (ne : p ≠ q) (hn : n = p * q)
    (h1 : 1 < d.val * e.val) (h : d * e ≡ 1 [MOD (p - 1).lcm (q - 1)]) :
    2 ^ 100 * #{g : Fin 100 → Fin n | probabilistic n e d (g <| .ofNat 100 ·) = none} ≤
      (2 * n - n.val.totient) ^ 100 := by
  have ⟨even, half⟩ := totient_le hp hq odd ne hn h1 h
  have none_iff (g : ℕ → Fin n) : probabilistic n e d g = none ↔ _ ∨ ∀ i ∈ Icc 1 100,
    iteration n (factorTwos _).2 (factorTwos _).1 (g i) = none := probabilistic_eq_none_iff
  simp only [none_iff, even, false_or]
  generalize factorTwos _ = x at *
  have all (g : Fin 100 → Fin n) : (∀ i ∈ Icc 1 100, iteration n x.2 x.1 (g (.ofNat 100 i)) = none) ↔
      g ∈ Fintype.piFinset fun _ => ({a | iteration n x.2 x.1 a = none} : Finset (Fin n)) := by
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    refine ⟨fun h i => ?_, fun h i _ => h _⟩
    by_cases z : i = 0
    · exact z ▸ h 100 (by simp)
    · simpa using h i (by simp; omega)
  have count : #{a : Fin n | iteration n x.2 x.1 a = none} + #{g ∈ range n | (iteration n x.2 x.1 g).isSome} = n := by
    rw [card_filter, Fin.sum_univ_eq_sum_range (fun a => if iteration n x.2 x.1 a = none then 1 else 0), card_filter,
      ← sum_add_distrib, sum_congr rfl (g := fun _ => 1) fun a _ => by cases iteration n x.2 x.1 a <;> rfl]
    simp
  simp only [all, filter_mem_eq_inter, univ_inter, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

/-- C.1: the assumptions allow `d = e = 1`, for which the factors are not found. -/
theorem probabilistic_one : probabilistic n ⟨1, one_pos⟩ ⟨1, one_pos⟩ g = none :=
  probabilistic_eq_none_iff.2 (.inr fun i _ => by rw [factorTwos]; exact iteration_zero)

/-- C.1: the assumptions also allow equal primes and the prime 2, as in `n = 9` and `n = 10` with `e = d = 3`, where
no `g` finds the factors. -/
theorem probabilistic_9_10 : (∀ g, probabilistic ⟨3 * 3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ g = none) ∧
    ∀ g, probabilistic ⟨5 * 2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ g = none := by
  constructor <;> intro g <;> refine probabilistic_eq_none_iff.2 (.inr fun i _ => ?_) <;>
    generalize g i = x <;> revert x <;> decide +kernel

/-- C.1, Note 3: both orders occur. -/
theorem probabilistic_21 :
    probabilistic ⟨21, by decide⟩ ⟨5, by decide⟩ ⟨5, by decide⟩ (fun _ => 2) = some (7, 3) ∧
    probabilistic ⟨21, by decide⟩ ⟨5, by decide⟩ ⟨5, by decide⟩ (fun _ => 10) = some (3, 7) := by
  decide +kernel

end

/-! ## C.2

`λ(n)` is `(p - 1).lcm (q - 1)`, and the general assumption `e² ≤ n / (p + q - 1)` is `e² (p + q - 1) ≤ n`. -/

section
variable {n e d l u : ℕ}

/-- C.2, step 2. -/
theorem deterministic.step2 (a : ℕ) (n : Positive) : let m := a / n; let r := a - m * n
    a = m * n + r ∧ r < n := by
  have := Nat.div_add_mod' a n; have := Nat.mod_lt a n.2
  dsimp only; omega

/-- C.2, step 5: after steps 3 and 4 `b - Υ` is positive and both halves are integers. -/
theorem deterministic.step5 {b Υ : ℕ} (hn : 0 < n) (h : Υ ^ 2 + 4 * n = b ^ 2) : Υ < b ∧ 2 ∣ b + Υ ∧ 2 ∣ b - Υ := by
  have := lt_of_pow_lt_pow_left₀ 2 b.zero_le (show Υ ^ 2 < b ^ 2 by omega)
  have parity (x : ℕ) : x ^ 2 % 2 = x % 2 := by rcases x.mod_two_eq_zero_or_one with h | h <;> simp [Nat.pow_mod, h]
  have := parity b; have := parity Υ
  omega

/-- C.2, Equation 1. -/
theorem equation1 (p q : ℕ) : (p - 1) * (q - 1) = (p - 1).lcm (q - 1) * (p - 1).gcd (q - 1) :=
  (Nat.lcm_mul_gcd ..).symm

/-- C.2, Lemma 1. -/
theorem lemma1 (hp : 0 < p) (hq : 0 < q) : (p - 1).gcd (q - 1) = (p * q - 1).gcd ((p - 1).lcm (q - 1)) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'
  rw [show (x + 1) * (y + 1) - 1 = x + y + x * y by simp [add_mul, mul_add]; omega]
  simp only [Nat.add_sub_cancel]
  rw [← Nat.gcd_mul_lcm x y, Nat.gcd_add_mul_right_left]
  obtain ⟨g, hg⟩ : ∃ g, g = x.gcd y := ⟨_, rfl⟩
  rcases g.eq_zero_or_pos with rfl | pos
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.1 hg.symm; rfl
  obtain ⟨x, y, co, hx, hy⟩ := Nat.exists_coprime x y
  rw [← hg] at hx hy ⊢
  rw [hx, hy, ← add_mul, Nat.lcm_mul_right, Nat.gcd_mul_right, co.lcm_eq_mul,
    Nat.Coprime.mul_right (by simpa using co.symm) (by simpa using co), one_mul]

/-- C.2, Equation 2. -/
theorem equation2 (hp : 0 < p) (hq : 0 < q) :
    (p - 1) * (q - 1) = (p - 1).lcm (q - 1) * (p * q - 1).gcd ((p - 1).lcm (q - 1)) := by
  rw [← lemma1 hp hq, equation1]

/-- C.2, Equation 3, with any `l` for `λ(n)`. -/
theorem equation3 (he : 1 < e) (hd : 0 < d) (h : d * e ≡ 1 [MOD l]) : ∃ u, 0 < u ∧ d * e - 1 = u * l ∧
    (d * e - 1) * (n - 1).gcd (d * e - 1) = u * l * (n - 1).gcd (u * l) := by
  have := Nat.le_mul_of_pos_left e hd
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  exact ⟨u, Nat.pos_of_ne_zero (by rintro rfl; omega), by rw [hu, mul_comm], by rw [hu, mul_comm l]⟩

private theorem gcd_eq (n l u : ℕ) : n.gcd (u * l) = n.gcd (u * l) / n.gcd l * n.gcd l :=
  (Nat.div_mul_cancel (Nat.gcd_dvd_gcd_mul_left_right ..)).symm

/-- C.2, Lemma 2, with any `l` for `λ(n)`. -/
theorem lemma2 (hd : d < l) (hu : 0 < u) (h : d * e - 1 = u * l) :
    let v := (n - 1).gcd (u * l) / (n - 1).gcd l
    1 ≤ v ∧ v ≤ u ∧ u < e := by
  intro v
  have hl : 0 < l := by omega
  have pos := Nat.gcd_pos_of_pos_right (n - 1) hl
  have := Nat.mul_pos hu hl
  refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ this) (Nat.gcd_dvd_gcd_mul_left_right ..)) pos,
    Nat.div_le_of_le_mul (Nat.le_of_dvd (Nat.mul_pos pos hu) ?_), Nat.lt_of_mul_lt_mul_right (a := l) ?_⟩
  · rw [← Nat.gcd_mul_right, mul_comm l]; exact Nat.gcd_dvd_gcd_mul_right_left ..
  · have := Nat.mul_le_mul_right e hd.le; rw [mul_comm e]; omega

/-- C.2, Equation 4. -/
theorem equation4 (hp : 0 < p) (hq : 0 < q) (h : d * e - 1 = u * (p - 1).lcm (q - 1)) :
    let n := p * q; let a := (d * e - 1) * (n - 1).gcd (d * e - 1)
    let v := (n - 1).gcd (u * (p - 1).lcm (q - 1)) / (n - 1).gcd ((p - 1).lcm (q - 1))
    a = u * v * ((p - 1) * (q - 1)) := by
  intro n a v
  rw [equation2 hp hq]; unfold a; rw [h, gcd_eq]; ring

/-- C.2, Equation 5. -/
theorem equation5 (hp : 0 < p) (hq : 0 < q) (h : d * e - 1 = u * (p - 1).lcm (q - 1)) :
    let n := p * q; let a := (d * e - 1) * (n - 1).gcd (d * e - 1)
    let v := (n - 1).gcd (u * (p - 1).lcm (q - 1)) / (n - 1).gcd ((p - 1).lcm (q - 1))
    (a : ℤ) = u * v * n - u * v * (p + q - 1) ∧ (a : ℤ) = (u * v - 1) * n + (n - u * v * (p + q - 1)) := by
  intro n a v
  rw [show a = u * v * _ from equation4 hp hq h]
  simp only [n, Nat.cast_mul, Nat.cast_pred hp, Nat.cast_pred hq]
  constructor <;> ring

/-- C.2, Lemma 3, under the conditions of the note that follows it. -/
theorem lemma3 (hd : d < (p - 1).lcm (q - 1)) (hu : 0 < u) (h : d * e - 1 = u * (p - 1).lcm (q - 1))
    (he : e ^ 2 * (p + q - 1) ≤ n) :
    let v := (n - 1).gcd (u * (p - 1).lcm (q - 1)) / (n - 1).gcd ((p - 1).lcm (q - 1))
    (0 : ℤ) ≤ n - u * v * (p + q - 1) ∧ (n - u * v * (p + q - 1) : ℤ) < n := by
  intro v
  obtain ⟨h1, h2, h3⟩ : 1 ≤ v ∧ v ≤ u ∧ _ := lemma2 hd hu h
  have : (p - 1).lcm (q - 1) ≠ 0 := by omega
  have : 1 < p + q := by simp at this; omega
  have := (Nat.mul_le_mul_right (p + q - 1) (Nat.mul_le_mul h3.le (h2.trans h3.le))).trans (sq e ▸ he)
  have := Nat.mul_pos (Nat.mul_pos hu h1) (show 0 < p + q - 1 by omega)
  zify [show 1 ≤ p + q by omega] at *
  omega

/-- C.2, note on the assumptions: 2 and 3 imply the general one. The bounds on `p` and `q` are squared. -/
theorem general_of_bounds (hn : 2048 ≤ len n) (hp : p ^ 2 < 2 ^ len n) (hq : q ^ 2 < 2 ^ len n)
    (he : 2 ^ 16 < e ∧ e < 2 ^ 256) : 1 < e ^ 2 ∧ e ^ 2 * (p + q - 1) ≤ n := by
  refine ⟨Nat.one_lt_pow two_ne_zero (by omega), (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_⟩
  have : n ≠ 0 := by rintro rfl; simp [len] at hn
  have low := Nat.pow_le_pow_left (Nat.log2_self_le this) 2
  obtain ⟨k, hk⟩ : ∃ k, n.log2 = 1027 + k := Nat.exists_eq_add_of_le (by unfold len at hn; omega)
  have sum : (p + q - 1) ^ 2 ≤ 4 * 2 ^ len n :=
    (Nat.pow_le_pow_left (Nat.sub_le ..) 2).trans (by nlinarith [sq_nonneg (p - q : ℤ)])
  calc _ = e ^ 4 * (p + q - 1) ^ 2 := by ring
    _ ≤ (2 ^ 256) ^ 4 * (2 ^ 2 * 2 ^ len n) := Nat.mul_le_mul (Nat.pow_le_pow_left he.2.le 4) sum
    _ ≤ (2 ^ n.log2) ^ 2 := by
      simp only [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by unfold len; omega)
    _ ≤ _ := low

/-- C.2, note on the assumptions: the general one holds if `e²` is at most half of the smaller factor. -/
theorem general_of_half (h : 2 * e ^ 2 ≤ min p q) : e ^ 2 * (p + q - 1) ≤ p * q := by
  have := Nat.mul_le_mul_left (e ^ 2) (Nat.sub_le (p + q) 1)
  rcases le_total p q with h' | h' <;> simp only [h', min_eq_left, min_eq_right] at h <;> nlinarith

/-- C.2, note on the assumptions: so it is for a key pair of 6.2.1 with more than 1026 bits. -/
theorem Valid.half (h : Valid n e d p q) (hn : 1026 < len n) : 1 < e ^ 2 ∧ 2 * e ^ 2 ≤ min p q := by
  simp only [Valid, criteria, inRange, decide_eq_true_eq] at h
  obtain ⟨-, ⟨-, h1, h2⟩, ⟨hp, -⟩, ⟨hq, -⟩, -⟩ := h
  have bound {x : ℕ} (hx : 2 ^ (len n - 1) < x ^ 2) : 2 * e ^ 2 ≤ x := (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
    calc _ ≤ (2 * (2 ^ 256) ^ 2) ^ 2 := by gcongr
      _ ≤ 2 ^ (len n - 1) := by
        rw [← pow_mul 2, ← pow_succ', ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
      _ ≤ _ := hx.le
  exact ⟨Nat.one_lt_pow two_ne_zero (by omega), le_min (bound hp) (bound hq)⟩

end

variable {n e d : Positive}

/-- C.2: the result is the factorization `n = pq` with `p > q` and `a = (m + 1)(p - 1)(q - 1)`, if there is one. -/
theorem deterministic_eq_some : let a := (d.val * e.val - 1) * (n.val - 1).gcd (d.val * e.val - 1)
    deterministic n e d = some (p, q) ↔ p * q = n ∧ q < p ∧ a = (a / n + 1) * ((p - 1) * (q - 1)) := by
  intro a
  have ⟨ha, hr⟩ := deterministic.step2 a n
  unfold deterministic
  dsimp only
  generalize a / n = m at *
  generalize a - m * n = r at *
  have key {p q : ℕ} (h : p * q = n) : a = (m + 1) * ((p - 1) * (q - 1)) ↔ n - r = (m + 1) * (p + q - 1) := by
    have hp : 0 < p := Nat.pos_of_mul_pos_right (h ▸ n.2)
    have hq : 0 < q := Nat.pos_of_mul_pos_left (h ▸ n.2)
    zify [hp, hq, hr.le, show 1 ≤ p + q by omega] at ha h ⊢
    rw [ha, ← h]; constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h
    split at h; · cases h
    split at h; · cases h
    rename_i h3 h4
    obtain ⟨⟨c, hc⟩, h3⟩ : m + 1 ∣ n - r ∧ _ := by simpa using h3
    rw [hc, Nat.mul_div_cancel_left _ m.succ_pos] at h h3 h4
    generalize Nat.sqrt _ = Υ at *
    have sq : Υ ^ 2 + 4 * n = (c + 1) ^ 2 := by omega
    have ⟨_, _, _⟩ := deterministic.step5 n.2 sq
    have : Υ ≠ 0 := by rintro rfl; omega
    obtain ⟨rfl, e⟩ : p = q + Υ ∧ c + 1 = 2 * q + Υ := by simp at h; omega
    have : (q + Υ) * q = n := by rw [e] at sq; nlinarith
    exact ⟨this, by omega, (key this).2 (by rw [hc]; congr 1; omega)⟩
  · rintro ⟨h, lt, e⟩
    obtain ⟨Υ, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    have sq : (q + Υ + q) ^ 2 = Υ ^ 2 + 4 * n := by rw [← h]; ring
    have := Nat.pow_pos (n := 2) (show 0 < Υ by omega)
    rw [(key h).1 e, Nat.mul_div_cancel_left _ m.succ_pos, Nat.sub_add_cancel (by omega), sq, Nat.add_sub_cancel,
      Nat.sqrt_eq', if_no (by simp; omega), if_no (by simp)]
    congr 2 <;> omega

/-- C.2: a returned pair is a factorization with `p > q`, whether or not the assumptions hold. -/
theorem deterministic_sound (h : deterministic n e d = some (p, q)) : p * q = n ∧ q < p :=
  ⟨(deterministic_eq_some.1 h).1, (deterministic_eq_some.1 h).2.1⟩

/-- C.2, correctness under the general assumptions, where the factors need not be prime nor `e` odd. -/
theorem deterministic_eq (hn : n = p * q) (lt : q < p) (he : 1 < e.val ∧ e.val ^ 2 * (p + q - 1) ≤ n)
    (hd : d < (p - 1).lcm (q - 1)) (h : d * e ≡ 1 [MOD (p - 1).lcm (q - 1)]) : deterministic n e d = some (p, q) := by
  have hq : 0 < q := Nat.pos_of_mul_pos_left (hn ▸ n.2)
  obtain ⟨u, hu, h, -⟩ := equation3 (n := n) he.1 d.2 h
  have ⟨l1, l2⟩ := lemma3 hd hu h he.2
  have e4 := equation4 (by omega) hq h
  have e5 := (equation5 (by omega) hq h).2
  refine deterministic_eq_some.2 ⟨hn.symm, lt, ?_⟩
  simp only [← hn] at e4 e5
  generalize _ / Nat.gcd _ _ = v at *
  generalize _ * Nat.gcd _ _ = a at *
  have : (a / n : ℤ) = u * v - 1 := by
    rw [e5, add_comm, Int.add_mul_ediv_right _ _ (by have := n.2; omega), Int.ediv_eq_zero_of_lt l1 l2, zero_add]
  rw [show a / n + 1 = u * v by zify; omega, ← e4]

/-- C.2, correctness under the assumptions as the text lists them. -/
theorem deterministic_of_permitted (h : deterministic.PermittedInput n e d p q)
    (he : deterministic.PermittedSizes n e p q ∨ deterministic.PermittedExponent n e p q) :
    deterministic n e d = some (p, q) := by
  obtain ⟨⟨hn, -, -, lt⟩, hd, h⟩ := h
  have ⟨h1, h2⟩ := he.elim (fun ⟨⟨hp, hq, hn⟩, _, he⟩ => general_of_bounds hn hp hq he) (·.2)
  exact deterministic_eq hn lt ⟨(Nat.one_lt_pow_iff two_ne_zero).1 h1, h2⟩ hd
    (Nat.modEq_iff_dvd.2 (by simpa [Rfc8017.Congruent] using h)).symm

/-- C.2, Note 3: a key pair of 6.2.1 with more than 1026 bits gives its larger factor first. -/
theorem Valid.deterministic_eq (h : Valid n e d p q) (hn : 1026 < len n) :
    deterministic n e d = some (max p q, min p q) := by
  have ⟨h1, h2⟩ := h.half hn
  have he := general_of_half h2
  simp only [Valid, criteria, inv, Fips186.inverse_eq_some, decide_eq_true_eq] at h
  obtain ⟨⟨hn, ne, -⟩, -, -, -, -, -, -, -, -, hd, h⟩ := h
  have h : d * e ≡ 1 [MOD (p - 1).lcm (q - 1)] := by
    rw [Nat.ModEq, mul_comm, ← Nat.mod_mul_mod, h, Nat.mod_eq_of_lt (by have := d.2; omega)]
  have h1 := (Nat.one_lt_pow_iff two_ne_zero).1 h1
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [max_eq_right lt.le, min_eq_left lt.le]
    exact Sp80056b.deterministic_eq (hn.trans (mul_comm ..)) lt ⟨h1, by rwa [hn, add_comm]⟩ (Nat.lcm_comm .. ▸ hd)
      (Nat.lcm_comm .. ▸ h)
  · rw [max_eq_left lt.le, min_eq_right lt.le]
    exact Sp80056b.deterministic_eq hn lt ⟨h1, hn ▸ he⟩ hd h

/-- C.2: the general assumptions hold for `n = 391`, `e = 3` and `d = 59`. -/
theorem deterministic_391 : deterministic ⟨391, by decide⟩ ⟨3, by decide⟩ ⟨59, by decide⟩ = some (23, 17) :=
  deterministic_eq rfl (by decide) (by decide) (by decide) (by decide)

/-- C.2: without `e > 1` the factors returned can be trivial. -/
theorem deterministic_one (hn : 1 < n.val) : deterministic n ⟨1, one_pos⟩ ⟨1, one_pos⟩ = some (n.val, 1) :=
  deterministic_eq_some.2 (by simpa)

/-! ## C -/

/-- C: a pair that either method returns has the product `n`, so that step 4c of 6.4.1.2.1 refuses none. -/
theorem RecoverPrimeFactors_mul {method : Method n} (h : RecoverPrimeFactors n e d method = some (p, q)) :
    p * q = n := by
  cases method
  · exact (probabilistic_sound h).1
  · exact (deterministic_sound h).1

end Standards.Sp80056b
