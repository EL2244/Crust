import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Theorems.Fips186.Primality
import Theorems.Fips186.Random
import Theorems.Fips186.Rounds
import Theorems.Fips186.Tables
import Theorems.Fips186Second.Basics

/-! # The second text of FIPS 186-5: tests of primality, tables and random values -/
namespace Standards.Fips186Second
open Finset

/-! ## B.2.4 -/

theorem reducedOctets_agrees (b : Bits) (N : ℕ) [NeZero N] (h) :
    (reducedOctets b N h).toList = (Fips186.bitStringToOctetString b N).toList := by
  have value (L C : ℕ) (h) : natOfBytesBE (octetString L C h) = C := by
    rw [octetString_agrees]; exact (Fips186.integerToOctetString_eq_I2OSP h).2
  refine List.reverse_injective (natOfBytesLE_injective (by simp [octets_agrees]) ?_)
  change natOfBytesBE _ = natOfBytesBE _
  rw [reducedOctets, value, Fips186.value_bitStringToOctetString b N rfl, leftmost_eq, integer_agrees, len_agrees]

/-! ## B.3.1, B.3.2 -/

namespace Candidate
variable (w : Candidate) {α : Type}

instance : NeZero w.val := ⟨by have := w.2; omega⟩

private theorem a_factorTwos : w.a = (Sp800186.factorTwos (w.val - 1)).2 := by
  have h := (Fips186.factorTwos_largest (k := w.val - 1) (by have := w.2; omega)).1
  rw [a, least_eq, Nat.find_eq_iff]
  exact ⟨fun d => absurd (h.2 d) (by omega), fun n hn => not_not.2 ((pow_dvd_pow 2 hn).trans h.1)⟩

private theorem split : w.val - 1 = 2 ^ w.a * w.m ∧ Odd w.m ∧ 0 < w.a := by
  have := w.2
  have h := Fips186.factorTwos_largest (k := w.val - 1) (by omega)
  rw [m, a_factorTwos]
  exact ⟨h.2.1, h.2.2, h.1.2 (show 2 ^ 1 ∣ _ by omega)⟩

theorem a_eq : w.a = padicValNat 2 (w.val - 1) := by
  obtain ⟨e, odd, -⟩ := w.split
  rw [e, padicValNat.mul (by positivity) odd.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (Odd.not_two_dvd_nat odd), add_zero]

theorem survives_iff (b : ℕ) :
    w.survives b ↔ (b : ZMod w.val) ^ w.m = 1 ∨ ∃ j < w.a, (b : ZMod w.val) ^ (w.m * 2 ^ j) = -1 := by
  have := w.2
  have cast (x y : ℕ) (h : y < w.val) : x % w.val = y ↔ (x : ZMod w.val) = y := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h]
  have : ((w.val - 1 : ℕ) : ZMod w.val) = -1 := by simp [Nat.cast_sub (show 1 ≤ w.val by omega)]
  simp [survives, term, power_eq, cast _ 1 (by omega), cast _ (w.val - 1) (by omega), this]

theorem survives_agrees (b : ℕ) : w.survives b = Fips186.MillerRabin.round w.val w.a w.m b := by
  rw [Bool.eq_iff_iff, survives_iff, Fips186.MillerRabin.round_iff w.2.2 w.split.2.2]; simp only [mul_comm]

/-- The strings of the first text, whose length has another name. -/
def ofBases (DRBG : Fips186.Bases w.val) : w.Draws := fun i => (DRBG i).cast (len_agrees _).symm

variable {w} {iterations : ℕ} {DRBG : Fips186.Bases w.val} {objection : ℕ → Option α}

private abbrev value (DRBG : Fips186.Bases w.val) (i : ℕ) : ℕ := Fips186.bitStringToInteger (DRBG i)
private abbrev Base (DRBG : Fips186.Bases w.val) (i : ℕ) : Prop := 1 < value DRBG i ∧ value DRBG i < w.val - 1

private theorem rounds_iff {r} : w.rounds iterations (w.ofBases DRBG) objection = some r ↔
    ∃ i, (if Nat.count (Base DRBG) i = iterations then r = none else Base DRBG i ∧ r.isSome ∧ objection (value DRBG i) = r) ∧
      ∀ j < i, Nat.count (Base DRBG) j ≠ iterations ∧ (Base DRBG j → objection (value DRBG j) = none) := by
  simp only [rounds, search_eq_some, count_eq, ofBases, Vector.toList_cast, integer_agrees, decide_eq_true_eq]
  refine exists_congr fun i => and_congr ?_ (forall₂_congr fun j _ => ?_)
  · split_ifs <;> cases r <;> simp_all [Base, value]
  · split_ifs <;> simp [*]

private theorem length_bases (n : ℕ) : (Fips186.bases DRBG n).length = Nat.count (Base DRBG) n := by
  simp [Fips186.bases, Nat.count, List.countP_eq_length_filter, List.filter_map, Function.comp_def]

private theorem mem_bases {n b : ℕ} : b ∈ Fips186.bases DRBG n ↔ ∃ j < n, Base DRBG j ∧ value DRBG j = b := by
  simp only [Fips186.bases, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨⟨j, h, e⟩, hb⟩ => ⟨j, h, by subst e; exact hb, e⟩, fun ⟨j, h, hb, e⟩ => ⟨⟨j, h, e⟩, e ▸ hb⟩⟩

private theorem findSome_bases {n : ℕ} {x : α} : (Fips186.bases DRBG n).findSome? objection = some x ↔
    ∃ i < n, (Base DRBG i ∧ objection (value DRBG i) = some x) ∧
      ∀ j < i, Base DRBG j → objection (value DRBG j) = none := by
  induction n with
  | zero => simp [Fips186.bases]
  | succ n ih =>
    have e : Fips186.bases DRBG (n + 1) = Fips186.bases DRBG n ++ if Base DRBG n then [value DRBG n] else [] := by
      simp only [Fips186.bases, List.range_succ, List.map_append, List.filter_append]; split <;> simp [*]
    rw [e, List.findSome?_append, Option.or_eq_some_iff, ih, List.findSome?_eq_none_iff]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, mem_bases]
    refine or_congr_right ?_
    rw [and_comm]
    refine and_congr (by split <;> simp_all [Base, value]) ⟨fun h j hj hb => h _ ⟨j, hj, hb, rfl⟩, ?_⟩
    rintro h _ ⟨j, hj, hb, rfl⟩; exact h j hj hb

/-- No objection: there are enough bases, and all pass. -/
theorem rounds_eq_none : w.rounds iterations (w.ofBases DRBG) objection = some none ↔
    ∃ n, (Fips186.bases DRBG n).length = iterations ∧ ∀ b ∈ Fips186.bases DRBG n, objection b = none := by
  simp only [rounds_iff, length_bases, mem_bases]
  constructor
  · rintro ⟨i, hi, below⟩
    refine ⟨i, by by_contra h; simp [h] at hi, ?_⟩
    rintro _ ⟨j, hj, hb, rfl⟩; exact (below j hj).2 hb
  · rintro ⟨n, hn, all⟩
    have ex : ∃ i, Nat.count (Base DRBG) i = iterations := ⟨n, hn⟩
    exact ⟨Nat.find ex, by simp [Nat.find_spec ex], fun j hj =>
      ⟨Nat.find_min ex hj, fun hb => all _ ⟨j, hj.trans_le (Nat.find_min' ex hn), hb, rfl⟩⟩⟩

/-- An objection is the first among at most `iterations` bases. -/
theorem rounds_eq_some {x : α} : w.rounds iterations (w.ofBases DRBG) objection = some (some x) ↔
    ∃ n, (Fips186.bases DRBG n).length ≤ iterations ∧ (Fips186.bases DRBG n).findSome? objection = some x := by
  simp only [rounds_iff, length_bases, findSome_bases]
  constructor
  · rintro ⟨i, hi, below⟩
    split at hi
    · cases hi
    have (j : ℕ) (hj : j ≤ i) : Nat.count (Base DRBG) j ≤ iterations := by
      induction j with
      | zero => simp
      | succ j ih =>
        have := ih (by omega); have := (below j (by omega)).1
        rw [Nat.count_succ]; split <;> omega
    have := this i le_rfl
    exact ⟨i + 1, by rw [Nat.count_succ]; split <;> omega, i, by omega, ⟨hi.1, hi.2.2⟩, fun j hj => (below j hj).2⟩
  · rintro ⟨n, hn, i, hi, ⟨hb, e⟩, below⟩
    have : Nat.count (Base DRBG) i < iterations := (Nat.count_strict_mono hb hi).trans_le hn
    refine ⟨i, by rw [if_no this.ne]; exact ⟨hb, rfl, e⟩, fun j hj => ⟨?_, below j hj⟩⟩
    exact ((Nat.count_monotone _ hj.le).trans_lt this).ne

variable (w iterations DRBG)

theorem millerRabin_agrees :
    w.millerRabin iterations (w.ofBases DRBG) = Fips186.MillerRabin w.val iterations DRBG w.2.1 := by
  obtain ⟨e, odd, -⟩ := w.split
  refine Option.ext fun s => ?_
  rw [millerRabin, Option.map_eq_some_iff]
  cases s
  · rw [Fips186.MillerRabin_eq_false _ e odd]
    have (l : List ℕ) : l.findSome? (fun b => if w.survives b then none else some ()) = some () ↔
        ∃ b ∈ l, ¬w.survives b := by
      rw [← Option.isSome_iff_exists.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩]; simp
    simp only [← survives_agrees, ← this, ← rounds_eq_some]
    exact ⟨fun ⟨r, h, e⟩ => by cases r <;> simp_all, fun h => ⟨_, h, rfl⟩⟩
  · simp [Fips186.MillerRabin_eq_true _ e odd, rounds_eq_none, ← survives_agrees]

/-- The result of the enhanced test in the type of the first text. -/
def status : Option Composite → Fips186.Status
  | none => .probablyPrime
  | some (.withFactor g) => .compositeWithFactor g
  | some .notPowerOfPrime => .compositeNotPrimePower

private theorem lastTerm_eq {b j : ℕ} (hj : j ≤ w.a) (ne : w.term b j ≠ 1) (next : j < w.a → w.term b (j + 1) = 1) :
    w.lastTerm b = w.term b j := by
  rw [lastTerm, least_eq, (Nat.find_eq_iff _).2 ⟨hj.eq_or_lt.imp_right next, fun i hi h => ne ?_⟩]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have h := h.resolve_left (by omega)
  simp only [term, power_eq] at h ⊢
  rw [show w.m * 2 ^ (i + d + 1) = w.m * 2 ^ (i + 1) * 2 ^ d by ring, pow_mul, Nat.pow_mod, h, one_pow,
    Nat.mod_eq_of_lt w.2.2]

theorem evidence_agrees (b : ℕ) :
    status (w.evidence b) = Fips186.EnhancedMillerRabin.round w.val w.a w.m b := by
  obtain ⟨e, odd, pos⟩ := w.split
  have hw := w.2.2
  unfold evidence
  split
  · simp [Fips186.EnhancedMillerRabin.round, *]; rfl
  have co : b.gcd w.val = 1 := by have := Nat.gcd_pos_of_pos_right b (show 0 < w.val by omega); omega
  have iff := Fips186.EnhancedMillerRabin.round_iff (b := b) hw pos odd.pos
  rw [← survives_agrees] at iff
  split
  · exact (iff.2 ‹_›).symm
  obtain ⟨x, hx, ne, cases⟩ := Fips186.EnhancedMillerRabin.round_eq_verdict hw e pos co (mt iff.1 ‹_›)
  have key (j : ℕ) (hj : j ≤ w.a) (e : x = b ^ (w.m * 2 ^ j) % w.val) (sq : j < w.a → x ^ 2 % w.val = 1) :
      w.lastTerm b = x ∧ x ≠ 0 := by
    refine ⟨(w.lastTerm_eq hj (by rwa [term, power_eq, ← e]) fun h => ?_).trans (by rw [term, power_eq, e]), fun h => ?_⟩
    · rw [term, power_eq, pow_succ, ← mul_assoc, pow_mul, Nat.pow_mod, ← e, sq h]
    · have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left _ co).symm (Nat.dvd_of_mod_eq_zero (e ▸ h)); omega
  obtain ⟨last, x0⟩ : w.lastTerm b = x ∧ x ≠ 0 := by
    rcases cases with ⟨⟨j, hj, e⟩, -, sq⟩ | ⟨e', -, sq⟩ | e'
    · exact key j (by omega) (by rw [e, mul_comm]) fun _ => sq
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_one.2 pos
      exact key a (by omega) (by rw [e', e, ha, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ two_pos, mul_comm]) fun _ => sq
    · exact key w.a le_rfl (by rw [e', e, mul_comm]) (by omega)
  have g : Int.gcd (x - 1) w.val = (x - 1).gcd w.val := by
    rw [← Int.gcd_natCast_natCast, Nat.cast_sub (by omega)]; rfl
  rw [hx, last, Fips186.EnhancedMillerRabin.verdict, g]
  split <;> rfl

theorem enhancedMillerRabin_agrees : (w.enhancedMillerRabin iterations (w.ofBases DRBG)).map status =
    Fips186.EnhancedMillerRabin w.val iterations DRBG w.2.1 := by
  obtain ⟨e, odd, pos⟩ := w.split
  have ok (r) : status r = .probablyPrime ↔ r = none := by rcases r with _ | _ | _ <;> simp [status]
  refine Option.ext fun s => ?_
  rw [enhancedMillerRabin, Option.map_eq_some_iff]
  by_cases hs : s = .probablyPrime
  · have : Fips186.EnhancedMillerRabin w.val iterations DRBG w.2.1 = some .probablyPrime ↔
        Fips186.MillerRabin w.val iterations DRBG w.2.1 = some true := by
      simp [← Fips186.EnhancedMillerRabin_agrees]
    simp only [hs, ok, exists_eq_right, rounds_eq_none, this, Fips186.MillerRabin_eq_true _ e odd,
      ← Fips186.EnhancedMillerRabin.round_iff w.2.2 pos odd.pos, ← evidence_agrees]
  · have (l : List ℕ) : (l.map fun b => status (w.evidence b)).find? (· ≠ .probablyPrime) =
        (l.findSome? w.evidence).map (status ∘ some) := by
      induction l with
      | nil => rfl
      | cons b l ih => cases h : w.evidence b <;> simp_all [status]
    simp only [Fips186.EnhancedMillerRabin_eq_some _ e odd hs, ← evidence_agrees, this, Option.map_eq_some_iff]
    constructor
    · rintro ⟨_ | x, h, rfl⟩
      · exact absurd rfl hs
      · obtain ⟨n, hn, h⟩ := rounds_eq_some.1 h; exact ⟨n, hn, x, h, rfl⟩
    · rintro ⟨n, hn, x, h, rfl⟩; exact ⟨_, rounds_eq_some.2 ⟨n, hn, h⟩, rfl⟩

end Candidate

/-! ## B.4, B.5, B.3.3 -/

theorem perfectSquare_iff (C : ℕ) : perfectSquare C ↔ IsSquare C := by
  simp only [perfectSquare, decide_eq_true_eq, ← Nat.exists_mul_self, sq]
  exact exists_congr fun _ => eq_comm

theorem perfectSquare_agrees (C X₀ : ℕ) (h) : perfectSquare C = Fips186.perfectSquare C X₀ h := by
  rw [Bool.eq_iff_iff, perfectSquare_iff, Fips186.perfectSquare_iff]

private theorem symbol_eq (a n : ℕ) (odd : n % 2 = 1) : symbol a n = jacobiSym a n := by
  induction a using Nat.strong_induction_on generalizing n with
  | _ a ih =>
    rw [symbol]
    by_cases h0 : a = 0
    · subst h0
      by_cases h1 : n = 1
      · simp [h1]
      · simp [h1, jacobiSym.zero_left (show 1 < n by omega)]
    by_cases h2 : a % 2 = 0
    · rw [if_no h0, if_yes h2, ih _ (by omega) n odd, ← jacobiSym.even_odd (a := a) (by omega) odd]
      split <;> simp
    · rw [if_no h0, if_no h2, ih _ (Nat.mod_lt _ (by omega)) a (by omega),
        ← jacobiSym.quadratic_reciprocity_if (a := a) (by omega) odd, jacobiSym.mod_left n a]
      split <;> simp

theorem jacobi_eq (a : ℤ) (n : ℕ) (odd) : jacobi a n odd = jacobiSym a n := by
  rw [jacobi, symbol_eq _ _ odd, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← jacobiSym.mod_left]

theorem jacobi_agrees (a : ℤ) (n : ℕ) (odd) : jacobi a n odd = Fips186.Jacobi a n odd := by
  rw [jacobi_eq, Fips186.Jacobi_eq]

/-- The Lucas sequence with `P = 1`. -/
def lucasU (Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => lucasU Q (k + 1) - Q * lucasU Q k

theorem lucasU_agrees (Q : ℤ) : ∀ k, lucasU Q k = Fips186.Lucas.U Q k
  | 0 | 1 => rfl
  | k + 2 => by rw [lucasU, Fips186.Lucas.U, lucasU_agrees Q k, lucasU_agrees Q (k + 1)]

private theorem lucasU_add (Q : ℤ) (m n : ℕ) : let U := lucasU Q
    U (m + n) = U m * U n + U m * (U (n + 1) - U n) + (U (m + 1) - U m) * U n ∧
    U (m + n + 1) - U (m + n) = (U (m + 1) - U m) * (U (n + 1) - U n) - Q * U m * U n := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    simp only [← add_assoc, lucasU] at ih ⊢
    exact ⟨by linear_combination ih.1 + ih.2, by linear_combination -Q * ih.1⟩

theorem U_eq_zero {C : ℕ} (h : 1 < C) (Q : ℤ) (k : ℕ) : U C Q k = 0 ↔ (C : ℤ) ∣ lucasU Q k := by
  have one : (1 : ℤ) % C = 1 := Int.emod_eq_of_lt one_pos.le (by omega)
  have := iterate_induction (op := product C Q) (e := (0, 1)) (x := (1, 0))
    (fun k y => y = (lucasU Q k % C, (lucasU Q (k + 1) - lucasU Q k) % C)) (by simp [lucasU, one])
    (by simp [lucasU, one]) (by
      rintro m n _ _ rfl rfl
      rw [product, (lucasU_add Q m n).2, (lucasU_add Q m n).1]
      have e (x : ℤ) := Int.mod_modEq x C
      congr 1
      · exact ((e _).mul (e _)).add ((e _).mul (e _)) |>.add ((e _).mul (e _))
      · exact ((e _).mul (e _)).sub (((e _).mul_left Q).mul (e _))) k
  rw [U, this, Int.dvd_iff_emod_eq_zero]

theorem discriminant_agrees : discriminant = Fips186.Lucas.sequence := rfl

private theorem below {C : ℕ} (odd : C % 2 = 1) (ex : ∃ i, jacobiSym (discriminant i) C = 0 ∨
    jacobiSym (discriminant i) C = -1 ∧ Int.gcd C ((1 - discriminant i) / 4) = 1) (j : ℕ) (hj : j < Nat.find ex) :
    jacobiSym (discriminant j) C = 1 := by
  have gcd := Fips186.Lucas.gcd_eq_one odd fun i (hi : i < j) => (not_or.1 (Nat.find_min ex (hi.trans hj))).1
  have := Nat.find_min ex hj
  rcases jacobiSym.trichotomy (discriminant j) C with h | h | h
  · exact absurd (.inl h) this
  · exact h
  · exact absurd (.inr ⟨h, gcd⟩) this

theorem lucas_iff (C : ℕ) (odd) : lucas C odd ↔ ∃ k, jacobiSym (discriminant k) C = -1 ∧
    (∀ j < k, jacobiSym (discriminant j) C = 1) ∧ (C : ℤ) ∣ lucasU ((1 - discriminant k) / 4) (C + 1) := by
  unfold lucas
  split
  · obtain ⟨c, rfl⟩ := (perfectSquare_iff C).1 ‹_›
    have : c ≠ 0 := by rintro rfl; omega
    refine iff_of_false (by simp) fun ⟨k, h, _⟩ => ?_
    rw [jacobiSym.mul_right' _ this this] at h
    nlinarith [mul_self_nonneg (jacobiSym (discriminant k) c)]
  have hC : 1 < C := by
    by_contra h
    exact ‹¬_› ((perfectSquare_iff C).2 (by simp [show C = 1 by omega]))
  simp only [Candidate.D, least_eq, jacobi_eq, decide_eq_true_eq, U_eq_zero hC]
  generalize_proofs ex
  constructor
  · rintro ⟨ne, dvd⟩
    exact ⟨_, ((Nat.find_spec ex).resolve_left ne).1, below odd ex, dvd⟩
  · rintro ⟨k, hk, below, dvd⟩
    have gcd := Fips186.Lucas.gcd_eq_one odd fun i (hi : i < k) => (below i hi ▸ one_ne_zero : jacobiSym (discriminant i) C ≠ 0)
    rw [(Nat.find_eq_iff ex).2 ⟨.inr ⟨hk, gcd⟩, fun j hj => by simp [below j hj]⟩]
    exact ⟨by simp [hk], dvd⟩

theorem lucas_agrees (C : ℕ) (odd) : lucas C odd = Fips186.Lucas C odd := by
  rw [Bool.eq_iff_iff, lucas_iff, Fips186.Lucas_iff odd]; simp only [lucasU_agrees, discriminant_agrees]

/-- The second text gives the `D` at which the search stops, also if its symbol is 0. -/
theorem Candidate.D_agrees (C : Candidate) (h) :
    Fips186.Lucas.find C.val 0 h = if jacobi C.D C.val C.2.1 = 0 then none else some C.D := by
  simp only [Candidate.D, least_eq, jacobi_eq]
  generalize_proofs ex
  split
  · exact (Fips186.Lucas.find_eq_none h).2 ⟨_, ‹_›, below C.2.1 ex⟩
  · exact (Fips186.Lucas.find_eq_some h).2 ⟨_, rfl, ((Nat.find_spec ex).resolve_left ‹_›).1, below C.2.1 ex⟩

/-! ## B.7, B.8, B.3 -/

private theorem smallDivisor_eq (L c : ℕ) : smallDivisor L c ↔ ∃ d ≤ L, 2 ≤ d ∧ d ≠ c ∧ d ∣ c := by
  simp [smallDivisor, Nat.dvd_iff_mod_eq_zero]

theorem smallDivisor_iff {c : ℕ} (h : 0 < c) (L : ℕ) : smallDivisor L c ↔ ∃ p ≤ L, p.Prime ∧ p ∣ c ∧ p ≠ c := by
  rw [smallDivisor_eq]
  refine ⟨fun ⟨d, le, two, ne, dvd⟩ => ?_, fun ⟨p, le, hp, dvd, ne⟩ => ⟨p, le, hp.two_le, ne, dvd⟩⟩
  have := Nat.minFac_le (show 0 < d by omega); have := Nat.le_of_dvd h dvd
  exact ⟨d.minFac, by omega, Nat.minFac_prime (by omega), (Nat.minFac_dvd d).trans dvd, by omega⟩

theorem trialDivision_iff (c : ℕ) : trialDivision c ↔ ∀ p, p.Prime → p ^ 2 ≤ c → ¬p ∣ c := by
  rw [trialDivision, Bool.not_eq_true', ← Bool.not_eq_true]
  rcases c.eq_zero_or_pos with rfl | h
  · exact iff_of_true (by decide) fun p hp h => absurd h (by simp [hp.ne_zero])
  simp only [smallDivisor_iff h, Nat.le_sqrt', not_exists, not_and]
  exact ⟨fun a p hp le dvd => a p le hp dvd (by rintro rfl; nlinarith [hp.two_le]),
    fun a p le hp dvd => absurd dvd (a p hp le)⟩

private theorem exists_primesUpTo (L : ℕ) (P : ℕ → Prop) :
    (∃ p ∈ Fips186.primesUpTo L, P p.val) ↔ ∃ p ≤ L, p.Prime ∧ P p := by
  simp only [Fips186.mem_primesUpTo]
  exact ⟨fun ⟨p, h, h'⟩ => ⟨p, h.1, h.2, h'⟩, fun ⟨p, h, hp, h'⟩ => ⟨⟨p, hp.pos⟩, ⟨h, hp⟩, h'⟩⟩

theorem trialDivision_agrees (c : ℕ) : trialDivision c = Fips186.trialDivision c := by
  rw [Bool.eq_iff_iff, trialDivision_iff]
  simp only [Fips186.trialDivision, exists_primesUpTo _ (· ∣ c), Nat.le_sqrt', ite_eq_right_iff, Bool.false_eq_true]
  exact ⟨fun a ⟨p, le, hp, dvd⟩ => a p hp le dvd, fun a p hp le dvd => a ⟨p, le, hp, dvd⟩⟩

private theorem mem_factorBase {L p : ℕ} : p ∈ factorBase L ↔ p ≤ L ∧ p.Prime := by
  simp only [factorBase, List.mem_filter, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, trialDivision_agrees]
  exact and_congr_right fun _ => ⟨fun h => (Fips186.trialDivision_iff h.1).1 h.2,
    fun h => ⟨h.two_le, (Fips186.trialDivision_iff h.two_le).2 h⟩⟩

theorem factorBase_agrees (L : ℕ) : factorBase L = (Fips186.primesUpTo L).map (·.val) := by
  rw [Fips186.primesUpTo_eq]
  refine List.filter_congr fun p hp => decide_eq_decide.2 ?_
  simpa [factorBase, List.mem_range.1 hp, Nat.lt_succ_iff.1 (List.mem_range.1 hp)] using mem_factorBase (L := L) (p := p)

theorem sieve_iff (L Y₀ J h : ℕ) (i : Fin (J + 1)) :
    (sieve L Y₀ J h)[i] ↔ ∃ p ≤ L, p.Prime ∧ p ∣ Y₀ + i * h := by
  simp [sieve, mem_factorBase, Nat.dvd_iff_mod_eq_zero, and_assoc]

theorem sieve_agrees (L Y₀ J : ℕ) : sieve L Y₀ J = Fips186.sieve (Fips186.primesUpTo L) Y₀ J := by
  ext i hi
  rw [Bool.eq_iff_iff, Fips186.getElem_sieve, exists_primesUpTo L (· ∣ Y₀ + i)]
  simpa using sieve_iff L Y₀ J 1 ⟨i, hi⟩

/-- For a difference `h` that no prime of the factor base divides, as the text asks. -/
theorem sieveProgression_agrees {L h : ℕ} (hh : ∀ p ≤ L, p.Prime → ¬p ∣ h) (Y₀ J : ℕ) :
    sieve L Y₀ J h = Fips186.sieveProgression (Fips186.primesUpTo L) Y₀ h J := by
  ext i hi
  rw [Bool.eq_iff_iff, Fips186.getElem_sieveProgression (fun p hp =>
    have := Fips186.mem_primesUpTo.1 hp; ⟨this.2, hh _ this.1 this.2⟩), exists_primesUpTo L (· ∣ Y₀ + i * h)]
  exact sieve_iff L Y₀ J h ⟨i, hi⟩

theorem Method.test_agrees (M : Method) (w : Candidate) (DRBG : (w : ℕ) → Fips186.Bases w) :
    M.test w (w.ofBases (DRBG w.val)) =
      Fips186.Testing.test ⟨M.limit, M.enhanced, M.iterations, M.thenLucas⟩ DRBG w.val := by
  have : (w.enhancedMillerRabin M.iterations (w.ofBases (DRBG w.val))).map (·.isNone) =
      w.millerRabin M.iterations (w.ofBases (DRBG w.val)) := by
    rw [w.millerRabin_agrees, ← Fips186.EnhancedMillerRabin_agrees, ← w.enhancedMillerRabin_agrees]
    rcases w.enhancedMillerRabin _ _ with _ | _ | _ | _ <;> rfl
  rw [test, this, ite_self, w.millerRabin_agrees, lucas_agrees, Fips186.Testing.test_eq w.2.1]
  refine if_congr ?_ rfl rfl
  cases M.limit <;> simp [smallDivisor_iff (show 0 < w.val by have := w.2; omega)]

theorem tableB1_agrees :
    tableB1 = Fips186.TableB1.map fun ((short, long), first, second) => (long, short, [first, second]) := rfl

/-! ## Bounds on lengths -/

theorem sizes_iff {L : ℕ} (h : 0 < L) (s : ℕ) (c : Mod8) :
    (sizeB9 L s none ↔ s ≤ L - Real.logb 2 L - 7) ∧ (sizeB9 L s (some c) ↔ s ≤ L - Real.logb 2 L - 10) ∧
    (requiredB10 L s ↔ s ≤ L - ⌈(L / 2 : ℚ)⌉ - 4) ∧ (recommendedB10 L s ↔ s ≤ L / 2 - Real.logb 2 L - 7) ∧
    (footnoteProbable L s ↔ s < L - Real.logb 2 L - 6) ∧ (footnoteProvable L s ↔ s < L / 2 - Real.logb 2 L - 7) := by
  have log (t : ℕ) : Real.logb 2 (L * 2 ^ t : ℕ) = Real.logb 2 L + t := by
    simp [Real.logb_mul (show (L : ℝ) ≠ 0 by positivity), Real.logb_pow]
  have le (x : ℕ) (hx : 0 < x) : x ≤ 2 ^ L ↔ Real.logb 2 x ≤ L := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]; norm_cast
  have lt (x : ℕ) (hx : 0 < x) : x < 2 ^ L ↔ Real.logb 2 x < L := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)]; norm_cast
  have ceil : ⌈(L / 2 : ℚ)⌉ = ((L + 1) / 2 : ℕ) := by
    rw [Int.ceil_eq_iff]
    obtain ⟨k, rfl | rfl⟩ := L.even_or_odd'
    · rw [show (2 * k + 1) / 2 = k by omega]; push_cast; constructor <;> linarith
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast; constructor <;> linarith
  simp only [sizeB9, requiredB10, recommendedB10, footnoteProbable, footnoteProvable, decide_eq_true_eq, ceil]
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_⟩ <;> first | rw [le _ (by positivity)] | rw [lt _ (by positivity)]
  all_goals simp only [Nat.cast_pow _ 2, Real.logb_pow, log]; simp; constructor <;> intro <;> linarith

/-! ## 2.1, A.4 Bias and random values -/

/-- The advantage in predicting the event `S`, for the values `f x` in `[0, m - 1]` of a uniform `x` in `[0, N - 1]`. -/
def advantage (N m : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) : ℚ := #{x ∈ range N | f x ∈ S} / N - #S / m

private theorem advantage_mod {N m : ℕ} (hN : 0 < N) (hm : 0 < m) {S : Finset ℕ} (hS : S ⊆ range m) :
    advantage N m (· % m) S = (m * #{j ∈ S | j < N % m} - #S * (N % m : ℕ)) / (N * m) := by
  have count : #{x ∈ range N | x % m ∈ S} = #S * (N / m) + #{j ∈ S | j < N % m} := by
    rw [card_eq_sum_card_fiberwise (s := filter _ (range N)) (f := (· % m)) (t := S)
        fun x hx => by simpa using (mem_filter.1 hx).2,
      card_filter (· < N % m), ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have lt := Nat.mod_eq_of_lt (mem_range.1 (hS hj))
    rw [← lt, ← Nat.count_modEq_card N hm j, Nat.count_eq_card_filter_range, filter_filter, lt]
    congr 1; ext x
    simp only [mem_filter, Nat.ModEq, lt]
    exact and_congr_right fun _ => ⟨(·.2), fun h => ⟨h ▸ hj, h⟩⟩
  have e : (N : ℚ) = m * (N / m : ℕ) + (N % m : ℕ) := by exact_mod_cast (Nat.div_add_mod N m).symm
  rw [advantage, count]; push_cast; field_simp; linear_combination -(#S : ℚ) * e

/-- The bias of a reduction modulo `m` is `ρ (1 - ρ) m / N`, half the quantity that step 2 bounds. -/
theorem bias {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    let ρ : ℚ := (N % m : ℕ) / m
    IsGreatest (advantage N m (· % m) '' (range m).powerset) (ρ * (1 - ρ) * m / N) := by
  have lt := (Nat.mod_lt N hm).le
  have e : ((N % m : ℕ) / m * (1 - (N % m : ℕ) / m) * m / N : ℚ) = (m * (N % m : ℕ) - (N % m : ℕ) * (N % m : ℕ)) / (N * m) := by
    field_simp
  intro ρ; simp only [ρ, e]
  refine ⟨⟨range (N % m), by simpa using lt, ?_⟩, ?_⟩
  · rw [advantage_mod hN hm (range_mono lt), filter_true_of_mem fun _ => mem_range.1, card_range]
  · rintro _ ⟨S, hS, rfl⟩
    rw [advantage_mod hN hm (mem_powerset.1 hS)]
    have h1 : #{j ∈ S | j < N % m} ≤ N % m := by
      simpa using card_le_card (t := range (N % m)) fun j hj => mem_range.2 (mem_filter.1 hj).2
    have h2 := card_filter_le S (· < N % m)
    generalize #{j ∈ S | j < N % m} = a at *
    generalize #S = s, N % m = r at *
    qify at h1 h2 lt
    gcongr ?_ / _
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 lt), mul_nonneg (sub_nonneg.2 h2) (Nat.cast_nonneg (α := ℚ) r)]

private theorem condition (N : ℕ) {n : ℕ} (ε : ℚ) (h : 2 ≤ n) :
    (2 * (N % (n - 1)) * (n - 1 - N % (n - 1)) : ℕ) ≤ ε * (N * (n - 1) : ℕ) ↔
      2 * ((N % (n - 1) : ℕ) / (n - 1)) * (1 - (N % (n - 1) : ℕ) / (n - 1)) * (n - 1) ≤ ε * N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ (by omega)).le, ← mul_le_mul_iff_left₀ hm (b := 2 * _ * _ * _)]
  generalize N % m = r
  push_cast
  rw [show (2 * (r / m) * (1 - r / m) * m * m : ℚ) = 2 * r * (m - r) by field_simp, mul_assoc ε]

theorem byReduction_isSome (X : Bits) (n : ℕ) (ε : ℚ) (h) :
    let N : ℕ := 2 ^ X.length
    let ρ : ℚ := (N % (n - 1) : ℕ) / (n - 1)
    (byReduction X n ε h).isSome ↔ n ≤ N ∧ ε ≤ 2 ^ (-64 : ℤ) ∧ 2 * ρ * (1 - ρ) * (n - 1) ≤ ε * N := by
  simp only [byReduction, ← condition _ ε h, Option.isSome_iff_exists, Option.ite_none_right_eq_some,
    show (2 : ℚ) ^ (-64 : ℤ) = 1 / 2 ^ 64 by norm_num]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem byReduction_agrees (X : Bits) (n : ℕ) (ε : ℚ) (h) :
    (byReduction X n ε h.1).map Scalar.interval = Fips186.modularReduction X n ε h := Option.ext fun x => by
  obtain ⟨x, rfl⟩ := Scalar.interval.surjective x
  rw [Fips186.modularReduction_eq_some, Fips186.ρ, ← integer_agrees, Option.map_eq_some_iff]
  simp only [Equiv.apply_eq_iff_eq, exists_eq_right]
  simp only [byReduction, condition _ ε h.1, Option.ite_none_right_eq_some, Nat.cast_pow, Nat.cast_ofNat, and_assoc]
  exact and_congr_right fun _ => and_left_comm.trans <| and_congr_right fun _ => and_congr_right fun _ =>
    ⟨by rintro ⟨⟩; rfl, fun e => congrArg some (Subtype.ext e.symm)⟩

theorem byDiscarding_agrees (X : Bits) (n : ℕ) :
    (byDiscarding X n).map Scalar.interval = Fips186.discard X n := Option.ext fun x => by
  obtain ⟨x, rfl⟩ := Scalar.interval.surjective x
  rw [Fips186.discard_eq_some, Option.map_eq_some_iff, ← integer_agrees]
  simp only [byDiscarding, Option.ite_none_right_eq_some, scalar?_eq_some, Equiv.apply_eq_iff_eq, exists_eq_right]
  exact and_congr_right fun _ => Nat.cast_inj (R := ℤ)

/-! ## 6.1, A.2, A.3 -/

theorem strength_agrees (length : ℕ) : strength length = Fips186.Table1 length := by
  unfold strength Fips186.Table1; split_ifs <;> first | rfl | omega

theorem tableA2_agrees : tableA2 = Fips186.TableA2 := rfl

section
variable {K : Fq} (D : Domain K)

theorem keyByReduction_agrees {l : ℕ} (t : ℕ) (returned : Fips186.Returned l) (h) :
    (keyByReduction D t (returned.map (·.toList)) h).map (Prod.map Scalar.interval id) =
      Fips186.keyPairExtraBits D t returned h := by
  simp only [keyByReduction, Fips186.keyPairExtraBits, ← len_agrees, ← byReduction_agrees]
  by_cases hn : 224 ≤ len D.n <;> cases returned <;> simp [hn, not_le.1, not_lt.2, Option.map_eq_bind, Option.bind_assoc]
  rfl

theorem keyByRejection_agrees (returned : Fips186.Returned (Fips186.len D.n)) :
    (keyByRejection D (returned.map (·.cast (len_agrees _).symm))).map (Prod.map Scalar.interval id) =
      Fips186.keyPairRejection D returned := by
  simp only [keyByRejection, Fips186.keyPairRejection, ← byDiscarding_agrees, len_agrees]
  by_cases hn : 224 ≤ Fips186.len D.n <;> cases returned <;>
    simp [hn, not_le.1, not_lt.2, Option.map_eq_bind, Option.bind_assoc]
  rfl

end

/-- The first text has one refusal for FAILURE and ERROR. -/
def Status.toOption {α : Type} : Status α → Option α
  | success a => some a
  | _ => none

private theorem Status.toOption_of {α β : Type} (convert : β → Option α) (x : Option β) :
    (Status.of convert x).toOption = x.bind convert := by
  rcases x with _ | x
  · rfl
  · cases h : convert x <;> simp [Status.of, h, toOption]

theorem secretByReduction_agrees (n t : ℕ) (returned : Fips186.Returned (Fips186.len n + t)) :
    (secretByReduction n t (returned.map (·.cast (by rw [len_agrees])))).toOption.map Scalar.interval =
      Fips186.secretExtraBits n t returned := by
  simp only [secretByReduction, Fips186.secretExtraBits, ← byReduction_agrees]
  have := len_agrees n
  split_ifs <;> first | omega | rfl | (rw [Status.toOption_of]; cases returned <;> rfl)

theorem secretByRejection_agrees (n : ℕ) (returned : Fips186.Returned (Fips186.len n)) :
    (secretByRejection n (returned.map (·.cast (len_agrees _).symm))).toOption.map Scalar.interval =
      Fips186.secretRejection n returned := by
  simp only [secretByRejection, Fips186.secretRejection, ← byDiscarding_agrees]
  have := len_agrees n
  split_ifs <;> first | omega | rfl | (rw [Status.toOption_of]; cases returned <;> rfl)

/-! ## C.1 -/

/-- Equation (2). -/
noncomputable def errorBound (k t M : ℕ) : ℝ :=
  2.00743 * Real.log 2 * k * 2 ^ (-k : ℝ) * (2 ^ (k - 2 - M * t : ℝ) + 8 * (Real.pi ^ 2 - 6) / 3 * 2 ^ (k - 2 : ℝ) *
    ∑ m ∈ Icc 3 M, 2 ^ (m - (m - 1) * t : ℝ) * ∑ j ∈ Icc 2 m, 1 / 2 ^ (j + (k - 1) / j : ℝ))

/-- The numbers of rounds that step 1.1 accepts. The process gives the least. -/
def Enough (k : ℕ) (target : ℝ) (t : ℕ) : Prop :=
  t ∈ Icc 1 ⌈-Real.logb 2 target / 2⌉₊ ∧ ∃ M ∈ Icc 3 ⌊2 * √(k - 1) - 1⌋₊, errorBound k t M ≤ target

theorem errorBound_agrees : errorBound = Fips186.errorBound := by
  ext k t M
  simp only [errorBound, Fips186.errorBound, ← Real.rpow_intCast]; push_cast; rfl

theorem enough_agrees (k : ℕ) (target : ℝ) : {t | Enough k target t} = Fips186.admitted k target := by
  simp only [Enough, errorBound_agrees, Fips186.admitted]

/-- Table B.1 follows from C.1, for the shortest auxiliary primes. -/
theorem tableB1_eq : ∀ row ∈ tableB1, ∀ column ∈ row.2.2,
    IsLeast {t | Enough (row.2.1 + 1) (2 ^ (-column.1 : ℝ)) t} column.2.1 ∧
    IsLeast {t | Enough row.1 (2 ^ (-column.1 : ℝ)) t} column.2.2 := by
  simp only [tableB1_agrees, List.forall_mem_map, enough_agrees, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div]
  exact Fips186.TableB1_eq

end Standards.Fips186Second
