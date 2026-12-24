import Agree.Rfc8017.Primitives
import Theorems.Fips186.Primality
import VerifiedGarbage.Spec.RsaKeyGen

/-! FIPS 186-5, B.1, B.3 and B.7. The outside procedures read their random strings from one finite string of octets,
and have no value if it runs out. -/
namespace Agree.Fips186
open Standards Standards.Fips186 VG.Spec
open Standards.Rfc8017 (OS2IP)
open Standards.Sp800186 (factorTwos)
open Agree.Rfc8017 (os2ip)

/-! ## Numbers -/

/-- All numbers, here and in the next two. -/
theorem bitLength : RsaKeyGen.bitLength = len := rfl

theorem splitTwos (k : ℕ) : Rsa.splitTwos k = (factorTwos k).swap := by
  fun_induction Rsa.splitTwos k <;> rw [factorTwos]
  · rw [if_no (by omega)]; rfl
  · rw [if_yes (by omega)]; simp_all [Prod.ext_iff]

theorem smallPrime (n : ℕ) : RsaKeyGen.smallPrime n = (2 ≤ n && trialDivision n) := by
  by_cases h : 2 ≤ n <;> simp only [RsaKeyGen.smallPrime, h, decide_true, decide_false, Bool.true_and, Bool.false_and]
  rw [Bool.eq_iff_iff, trialDivision_iff h, Nat.prime_def_lt']
  simp [h, Nat.dvd_iff_mod_eq_zero, or_iff_not_imp_left]
  exact ⟨fun a _ b c => a _ c b, fun a _ b c => a _ c b⟩

/-- All numbers and positive moduli. Theirs reduces the number first. -/
theorem inverse_eq (z : ℕ) {a : ℕ} (h : 0 < a) : Rsa.inverse z a = inverse (z % a) a := by
  ext x
  rw [inverse_eq_some, Nat.mod_mul_mod]
  obtain rfl | h : a = 1 ∨ 1 < a := by omega
  · simp [Rsa.inverse, Nat.mod_one]
  rw [Rfc8017.inverse h, Standards.Rfc8017.congruent_one, Nat.ModEq, Nat.mod_eq_of_lt h]
  refine ⟨fun e => ⟨Nat.pos_of_ne_zero fun c => ?_, Nat.mod_lt _ (by omega), e⟩, fun e => e.2.2⟩
  simp [← Nat.mod_mul_mod z, c] at e

/-! ## Trial division -/

/-- Their limit for a candidate of `bits` bits. -/
def limit (bits : ℕ) : {L : ℕ // 10 ^ 3 ≤ L ∧ L ≤ 10 ^ 5} :=
  if 1024 < bits then ⟨8161, by decide⟩ else ⟨3671, by decide⟩

/-- All lengths. -/
theorem trialPrimes (bits : ℕ) :
    RsaKeyGen.smallPrimes.take (RsaKeyGen.trialPrimes bits) = (primesUpTo (limit bits)).map (·.val) := by
  have : RsaKeyGen.smallPrime = (decide ·.Prime) := funext fun n => by
    rw [smallPrime, Bool.eq_iff_iff]
    simpa using ⟨fun h => (trialDivision_iff h.1).1 h.2, fun h => ⟨h.two_le, (trialDivision_iff h.two_le).2 h⟩⟩
  have count {n} (h : n ≤ 91 * 91) : (List.range n).filter Nat.Prime =
      (List.range n).filter fun m => 2 ≤ m && (List.range' 2 89).all fun d => m < d * d || m % d != 0 := by
    refine List.filter_congr fun m hm => Bool.eq_iff_iff.2 ?_
    simp only [List.mem_range] at hm
    simp [Nat.prime_def_le_sqrt, Nat.le_sqrt, Nat.dvd_iff_mod_eq_zero, or_iff_not_imp_left]
    exact fun _ => ⟨fun a d b _ => a d b, fun a d b c => a d b (by nlinarith) c⟩
  rw [primesUpTo_eq, RsaKeyGen.smallPrimes, this, RsaKeyGen.trialPrimes, limit]
  split
  · exact List.take_of_length_le (by rw [count (by decide)]; decide +kernel)
  · rw [show 8162 = 3672 + 4490 from rfl, List.range_add, List.filter_append]
    exact List.take_left' (by rw [count (by decide)]; decide +kernel)

/-- All lengths and all odd numbers. -/
theorem obviouslyComposite (bits : ℕ) {w : ℕ} (odd : w % 2 = 1) :
    RsaKeyGen.obviouslyComposite bits w ↔ ∃ p ∈ primesUpTo (limit bits), p.val ∣ w ∧ p.val ≠ w := by
  have : ((primesUpTo (limit bits)).map (·.val)).head? = some 2 := by
    rw [primesUpTo_eq, show (limit bits).val + 1 = 3 + ((limit bits).val - 2) by have := (limit bits).2; omega,
      List.range_add, List.filter_append]; rfl
  rw [RsaKeyGen.obviouslyComposite, trialPrimes]
  generalize primesUpTo (limit bits) = l at *
  obtain _ | ⟨p, l⟩ := l <;> simp at this
  simp [this, Nat.dvd_iff_mod_eq_zero, odd, eq_comm (a := w)]

/-! ## One round -/

private theorem cast_eq {w x y : ℕ} (hx : x < w) (hy : y < w) : x = y ↔ (x : ZMod w) = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem squarings_true (w a fuel j z) : RsaKeyGen.mrSquarings w a fuel j z true = true := by
  induction fuel generalizing j z <;> simp [RsaKeyGen.mrSquarings, *]

private theorem squarings {w a : ℕ} (hw : 2 < w) (fuel j z : ℕ) (h : j ≤ a ∧ a ≤ j + fuel) :
    RsaKeyGen.mrSquarings w a fuel j z false ↔ ∃ i < a - j, (z : ZMod w) ^ 2 ^ (i + 1) = -1 := by
  induction fuel generalizing j z with
  | zero => simp [RsaKeyGen.mrSquarings, show a - j = 0 by omega]
  | succ fuel ih =>
    have lt := Nat.mod_lt (z * z) (show 0 < w by omega)
    have one := cast_eq lt (show 1 < w by omega)
    have neg := cast_eq lt (show w - 1 < w by omega)
    have ne := (cast_eq (show 1 < w by omega) (show w - 1 < w by omega)).not.1 (by omega)
    simp only [Nat.cast_pred (show 0 < w by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul,
      Nat.cast_one] at one neg ne
    by_cases e : j = a
    · simp [RsaKeyGen.mrSquarings, e]
    rw [show a - j = a - (j + 1) + 1 by omega, Nat.exists_lt_succ_left]
    simp only [RsaKeyGen.mrSquarings, e, false_and, ite_false, Bool.false_or, pow_succ' 2 (_ + 1), pow_mul,
      zero_add, pow_one, sq]
    by_cases c : z * z % w = w - 1
    · simp [c, squarings_true, neg.1 c]
    rw [beq_false_of_ne c]
    by_cases c' : z * z % w = 1
    · simp [c', one.1 c', ne]
    · simp [c', ih (j + 1) _ (by omega), neg.not.1 c]

/-- All `w > 2`, `m` and `b`, and `a` from 1 to the length of `w`. -/
theorem mrIteration {w a : ℕ} [NeZero w] (hw : 2 < w) (ha : 0 < a ∧ a ≤ len w) (m b : ℕ) :
    RsaKeyGen.mrIteration w a m b = MillerRabin.round w a m b := by
  have lt := Nat.mod_lt (b ^ m) (show 0 < w by omega)
  have one := cast_eq lt (show 1 < w by omega)
  have neg := cast_eq lt (show w - 1 < w by omega)
  simp only [Nat.cast_pred (show 0 < w by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_one] at one neg
  obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [Bool.eq_iff_iff, MillerRabin.round_iff (by omega) ha.1, RsaKeyGen.mrIteration, Rfc8017.powMod,
    Nat.exists_lt_succ_left, ← or_assoc, pow_zero, one_mul, ← one, ← neg]
  cases e : b ^ m % w == 1 || b ^ m % w == w - 1
  · rw [squarings hw _ _ _ (by rw [bitLength]; omega)]
    simp_all [mul_comm _ m, pow_mul]
  · simp_all [squarings_true]

/-! ## The test -/

section
variable (w : ℕ) (r : Bytes)

/-- The octets for one base. -/
abbrev size : ℕ := RsaKeyGen.witnessBytes w

/-- String `j` of `r` as a number. -/
def word (j : ℕ) : ℕ := OS2IP ((r.drop (j * size w)).take (size w))

/-- The strings as they are drawn, cut to the length of `w`. -/
def drawn : Bases w := fun j => bitsMsb (.ofNat _ (word w r j))

/-- The strings that they use. One that step 4.2 refuses is replaced by a number in range. -/
def used : Bases w := fun j => bitsMsb (.ofNat _ (RsaKeyGen.witness (w - 1) (word w r j)).1)

/-- They stop after 16 rounds or more, once step 4.2 keeps enough of the strings drawn. -/
abbrev Enough (t : ℕ) : Prop := 16 ≤ t ∧ RsaKeyGen.checksForSize (len w) ≤ (bases (drawn w r) t).length

/-- The number of rounds, if the octets last so long. -/
def rounds : ℕ := Nat.find (p := fun t => Enough w r t ∨ r.length < t) ⟨_, .inr (Nat.lt_succ_self _)⟩

end

variable {w : ℕ} (odd : w % 2 = 1) (hw : 3 < w)
include odd hw

/-- Step 4.2 keeps every string that they use, and it is the string drawn if step 4.2 keeps that. -/
theorem witness (r : Bytes) (j : ℕ) :
    let b := bitStringToInteger (drawn w r j)
    let b' := bitStringToInteger (used w r j)
    RsaKeyGen.witness (w - 1) (word w r j) = (b', decide (1 < b ∧ b < w - 1)) ∧ (1 < b' ∧ b' < w - 1) ∧
      (1 < b ∧ b < w - 1 → b' = b) := by
  have l : RsaKeyGen.bitLength (w - 1) = len w := by
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (len_eq_zero.not.2 (show w ≠ 0 by omega))
    obtain _ | n := n <;> have := len_eq_succ.1 e <;> rw [e, bitLength, len_eq_succ] <;> omega
  obtain ⟨n, e⟩ : ∃ n, len w = n + 3 := by
    have := lt_two_pow_len w
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (show 2 ^ 2 < 2 ^ len w by omega)
    exact ⟨len w - 3, by omega⟩
  have range := len_eq_succ.1 e
  simp only [drawn, used, bitStringToInteger, natOfBitsMsb_bitsMsb, BitVec.toNat_ofNat, RsaKeyGen.witness, l]
  generalize word w r j % 2 ^ len w = x
  rw [e]
  have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) ∧ 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := ⟨pow_succ' .., pow_succ' ..⟩
  split
  · simp [Nat.mod_eq_of_lt (show x < 2 ^ (n + 3) by omega)]; omega
  · have lt := Nat.mod_lt (x ||| 2) (Nat.two_pow_pos (n + 2))
    have : 2 ^ 1 ≤ (x ||| 2) % 2 ^ (n + 2) := Nat.ge_two_pow_of_testBit (by
      simp [show Nat.testBit 2 1 = true from rfl])
    simp only [show n + 3 - 1 = n + 2 from rfl, Nat.mod_eq_of_lt (lt.trans (show _ < 2 ^ (n + 3) by omega))]
    exact ⟨by simp; omega, by omega, by omega⟩

private theorem bases_used (r : Bytes) (t : ℕ) :
    bases (used w r) t = (List.range t).map fun j => bitStringToInteger (used w r j) :=
  List.filter_eq_self.2 (by simpa using fun j _ => (witness odd hw r j).2.1)

omit odd hw in
/-- An invariant of their loops. -/
theorem loop_some {σ α : Type} {step} (P : σ → Bytes → Prop) (Q : α → Bytes → Prop)
    (h : ∀ s r x r', P s r → step s r = some (x, r') → x.elim (Q · r') (P · r')) {s r a r'} (hP : P s r)
    (e : RsaKeyGen.loop step s r = some (a, r')) : Q a r' := by
  fun_induction RsaKeyGen.loop step s r with
  | case2 _ _ _ _ e' => cases e; exact h _ _ _ _ hP e'
  | case3 _ _ _ _ e' _ ih => exact ih (h _ _ _ _ hP e') e
  | _ => cases e

omit odd hw in
/-- A loop ends if each turn has a value and reads an octet. -/
theorem loop_isSome {σ α : Type} {step : σ → _ → Option ((α ⊕ σ) × _)} (P : σ → Bytes → Prop)
    (h : ∀ s r, P s r → ∃ x r', step s r = some (x, r') ∧ ∀ s', x = .inr s' → P s' r' ∧ r'.length < r.length)
    {s r} (hP : P s r) : (RsaKeyGen.loop step s r).isSome := by
  fun_induction RsaKeyGen.loop step s r <;> obtain ⟨x, r', e, h'⟩ := h _ _ hP <;> simp_all
  omega

omit odd hw in
/-- All lengths and strings. -/
theorem draw (l : ℕ) (r : Bytes) :
    RsaKeyGen.draw l r = if l ≤ r.length then some (OS2IP (r.take l), r.drop l) else none := by
  simp [RsaKeyGen.draw, os2ip]

section
variable (r : Bytes) [NeZero w]

private abbrev passes (w : ℕ) [NeZero w] (r : Bytes) (j : ℕ) :=
  MillerRabin.round w (factorTwos (w - 1)).2 (factorTwos (w - 1)).1 (bitStringToInteger (used w r j))

/-- Their state after `t` rounds. -/
private def State (w : ℕ) [NeZero w] (r : Bytes) (s : ℕ × ℕ) (r' : Bytes) : Prop :=
  ∃ t, s = (t + 1, (bases (drawn w r) t).length) ∧ r' = r.drop (t * size w) ∧ t * size w ≤ r.length ∧
    t ≤ rounds w r ∧ ∀ j < t, passes w r j

private theorem step {s r'} (h : State w r s r') : ∃ t, (∀ j < t, passes w r j) ∧
    let x := RsaKeyGen.mrStep w (RsaKeyGen.checksForSize (len w)) (factorTwos (w - 1)).2 (factorTwos (w - 1)).1 s r'
    rounds w r = t ∧ Enough w r t ∧ x = some (.inl true, r') ∨
    ¬(t + 1) * size w ≤ r.length ∧ ¬Enough w r t ∧ t ≤ rounds w r ∧ x = none ∨
    t < rounds w r ∧ ∃ r'', r''.length < r'.length ∧ r'' <:+ r ∧
      (¬passes w r t ∧ x = some (.inl false, r'') ∨ ∃ s', State w r s' r'' ∧ x = some (.inr s', r'')) := by
  obtain ⟨t, rfl, rfl, hl, ht, pass⟩ := h
  have ⟨e, _⟩ := factorTwos_eq (k := w - 1) (by omega)
  have ha : 0 < (factorTwos (w - 1)).2 ∧ (factorTwos (w - 1)).2 ≤ len w := by
    generalize factorTwos (w - 1) = f at *
    refine ⟨Nat.pos_of_ne_zero fun c => by rw [c] at e; omega, ?_⟩
    have := Nat.le_mul_of_pos_right (2 ^ f.2) (show 0 < f.1 by omega)
    have := lt_two_pow_len w
    exact ((Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)).le
  have pos : 0 < size w := by
    have := len_eq_zero.not.2 (show w - 1 ≠ 0 by omega)
    simp only [size, RsaKeyGen.witnessBytes, bitLength]; omega
  refine ⟨t, pass, ?_⟩
  have more : t + 1 ≤ RsaKeyGen.blindedChecks ∨ (bases (drawn w r) t).length < RsaKeyGen.checksForSize (len w) ↔
      ¬Enough w r t := by rw [RsaKeyGen.blindedChecks, Enough]; omega
  by_cases c : Enough w r t
  · exact .inl ⟨ht.antisymm' (Nat.find_le (.inl c)), c, if_no (more.not_left.2 c) ..⟩
  simp only [RsaKeyGen.mrStep, if_yes (more.2 c), draw, List.length_drop, List.drop_drop, ← Nat.succ_mul]
  by_cases l : (t + 1) * size w ≤ r.length <;> rw [Nat.succ_mul] at l
  swap
  · exact .inr (.inl ⟨by rwa [Nat.succ_mul], c, ht, by rw [if_no (show ¬size w ≤ _ by omega)]; rfl⟩)
  have lt : t < rounds w r := ht.lt_of_ne fun e => (Nat.find_spec (p := fun t => Enough w r t ∨ r.length < t) _).elim
    (fun h => c (e ▸ h)) fun h => by have := Nat.le_mul_of_pos_right t pos; rw [rounds] at e; omega
  refine .inr (.inr ⟨lt, r.drop ((t + 1) * size w), by simp [Nat.succ_mul]; omega, List.drop_suffix .., ?_⟩)
  have := (witness odd hw r t).1
  rw [word] at this
  simp only [if_yes (show size w ≤ r.length - t * size w by omega), Option.bind_eq_bind, Option.bind_some, this,
    mrIteration (by omega) ha]
  by_cases p : passes w r t
  · refine .inr ⟨_, ⟨t + 1, rfl, rfl, by rwa [Nat.succ_mul], lt, fun j hj => ?_⟩, (if_yes p ..).trans ?_⟩
    · obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj; exacts [pass j h, p]
    · simp [bases, List.range_succ, List.filter_cons, apply_ite List.length]
  · exact .inl ⟨p, if_no p ..⟩

omit [NeZero w] in
private theorem test_eq : RsaKeyGen.primalityTest w r = RsaKeyGen.loop (RsaKeyGen.mrStep w
    (RsaKeyGen.checksForSize (len w)) (factorTwos (w - 1)).2 (factorTwos (w - 1)).1) (1, 0) r := by
  rw [RsaKeyGen.primalityTest, if_no (by omega), if_no (by omega), if_no (by omega), splitTwos]; rfl

end

/-- All odd `w > 3` and all octets that suffice: their result is that of B.3.1 on the strings that they use. -/
theorem primalityTest {r r' : Bytes} {b} (e : RsaKeyGen.primalityTest w r = some (b, r')) :
    MillerRabin w (rounds w r) (used w r) = some b ∧ (b → Enough w r (rounds w r)) ∧ r' <:+ r := by
  have : NeZero w := ⟨by omega⟩
  have ⟨split, m⟩ := factorTwos_eq (k := w - 1) (by omega)
  rw [test_eq odd hw] at e
  refine loop_some (State w r) (fun b r' => MillerRabin w (rounds w r) (used w r) = some b ∧
    (b → Enough w r (rounds w r)) ∧ r' <:+ r) ?_ ⟨0, rfl, by simp, by simp, by simp, by simp⟩ e
  intro s r₁ x r₂ h e
  obtain ⟨t, pass, ⟨rfl, c, e'⟩ | ⟨-, -, -, e'⟩ | ⟨lt, _, -, suffix, ⟨fail, e'⟩ | ⟨_, h', e'⟩⟩⟩ := step odd hw r h <;>
    cases e'.symm.trans e
  · obtain ⟨_, -, rfl, -⟩ := h
    exact ⟨(MillerRabin_eq_true odd split (Nat.odd_iff.2 m)).2 ⟨rounds w r, by simp [bases_used odd hw],
      by simpa [bases_used odd hw] using pass⟩, fun _ => c, List.drop_suffix ..⟩
  · exact ⟨(MillerRabin_eq_false odd split (Nat.odd_iff.2 m)).2 ⟨t + 1, by simpa [bases_used odd hw],
      _, by simp [bases_used odd hw]; exact ⟨t, le_rfl, rfl⟩, fail⟩, nofun, suffix⟩
  · exact h'

/-- The octets for all rounds suffice. -/
theorem primalityTest_isSome {r : Bytes} (h : rounds w r * size w ≤ r.length) :
    (RsaKeyGen.primalityTest w r).isSome := by
  have : NeZero w := ⟨by omega⟩
  rw [test_eq odd hw]
  refine loop_isSome (State w r) (fun s r₁ h' => ?_) ⟨0, rfl, by simp, by simp, by simp, by simp⟩
  obtain ⟨t, -, ⟨-, -, e⟩ | ⟨l, c, le, -⟩ | ⟨-, _, l, -, ⟨-, e⟩ | ⟨_, h', e⟩⟩⟩ := step odd hw r h'
  · exact ⟨_, _, e, nofun⟩
  · have pos : 0 < size w := Nat.pos_of_ne_zero fun e => l (by simp [e])
    have := Nat.le_mul_of_pos_right (rounds w r) pos
    obtain rfl | lt := le.eq_or_lt
    · exact (c ((Nat.find_spec (p := fun t => Enough w r t ∨ r.length < t) _).resolve_right
        (this.trans h).not_gt)).elim
    · exact (l ((Nat.mul_le_mul_right _ lt).trans h)).elim
  · exact ⟨_, _, e, nofun⟩
  · exact ⟨_, _, e, by rintro _ ⟨⟩; exact ⟨h', l⟩⟩

/-- What they call a probable prime also passes B.3.1 on the strings as they are drawn, with their number of checks. -/
theorem primalityTest_true {r r' : Bytes} (e : RsaKeyGen.primalityTest w r = some (true, r')) :
    MillerRabin w (RsaKeyGen.checksForSize (len w)) (drawn w r) = some true := by
  have : NeZero w := ⟨by omega⟩
  have ⟨split, m⟩ := factorTwos_eq (k := w - 1) (by omega)
  obtain ⟨e, c, -⟩ := primalityTest odd hw e
  obtain ⟨t, ht, pass⟩ := (MillerRabin_eq_true odd split (Nat.odd_iff.2 m)).1 e
  simp only [bases_used odd hw, List.length_map, List.length_range] at ht pass
  subst ht
  have ⟨n, hn, e⟩ : ∃ n ≤ rounds w r, (bases (drawn w r) n).length = RsaKeyGen.checksForSize (len w) := by
    have := (c rfl).2
    clear c pass e
    generalize rounds w r = t at *
    induction t with
    | zero => exact ⟨0, le_rfl, this.antisymm' (Nat.zero_le _)⟩
    | succ t ih =>
      obtain e | lt := this.eq_or_lt
      · exact ⟨_, le_rfl, e.symm⟩
      · obtain ⟨n, hn, e⟩ := ih (by
          simp only [bases, List.range_succ, List.map_append, List.filter_append, List.length_append] at lt ⊢
          have := List.length_filter_le (fun b => decide (1 < b ∧ b < w - 1))
            ([t].map fun j => bitStringToInteger (drawn w r j))
          simp only [List.length_map, List.length_singleton] at this; omega)
        exact ⟨n, by omega, e⟩
  refine (MillerRabin_eq_true odd split (Nat.odd_iff.2 m)).2 ⟨n, e, fun b hb => pass b ?_⟩
  simp only [bases, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hb ⊢
  obtain ⟨⟨j, hj, rfl⟩, hb⟩ := hb
  exact ⟨j, by omega, (witness odd hw r j).2.2 hb⟩

omit odd hw

/-- Their number of checks for `p` and `q` is that of Table B.1, in the second column. -/
theorem checksForSize : ∀ row ∈ TableB1, RsaKeyGen.checksForSize row.1.2 = row.2.2.2.2 := by decide

/-- Their test of a candidate of `bits` bits, among the options of B.3. -/
def test (bits : ℕ) (r : Bytes) : Test := fun w => Testing.test ⟨limit bits, false, rounds w r, false⟩ (used · r) w

/-- All lengths, odd `w > 3` and octets that suffice. -/
theorem test_eq_some (bits : ℕ) (odd : w % 2 = 1) (hw : 3 < w) {r r' : Bytes} {b}
    (e : (if RsaKeyGen.obviouslyComposite bits w then some (false, r) else RsaKeyGen.primalityTest w r) =
      some (b, r')) :
    test bits r w = some b ∧ r' <:+ r := by
  simp only [test, Testing.test, odd, not_true, dite_false, ← obviouslyComposite bits odd]
  split at e
  · cases e; simp [*]
  · simp [*, primalityTest odd hw e]

/-- The other numbers. B.3 refuses 2, and B.3.1 does not end on 1 and 3. -/
theorem primalityTest_small (r : Bytes) (h : w % 2 = 0 ∨ w ≤ 3) :
    RsaKeyGen.primalityTest w r = some (decide (w = 2 ∨ w = 3), r) := by
  rw [RsaKeyGen.primalityTest]; split_ifs <;> simp [Bool.beq_eq_decide_eq] <;> omega

end Agree.Fips186
