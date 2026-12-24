import Theorems.Fips186.Keys
import Theorems.Fips186Second.Numbers

/-! # The second text of FIPS 186-5: constructions of primes -/
namespace Standards.Fips186Second
open Fips186 (HashFunction Takes floorRoot InRange)
open Rfc8017 (Positive)

/-! ## Residue classes -/

section
variable {m : ℕ} (hm : 0 < m) (r : ℕ)
include hm

private theorem rank_le_iff {x t : ℕ} : rank m r x ≤ t ↔ x ≤ member m r t := by
  have := Nat.mod_lt r hm
  rw [rank, member, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, mul_comm t]; omega

omit hm in
private theorem member_modEq (t : ℕ) : member m r t ≡ r [MOD m] := by simp [member, Nat.ModEq]

theorem member_rank (x : ℕ) : IsLeast {y | x ≤ y ∧ y ≡ r [MOD m]} (member m r (rank m r x)) := by
  refine ⟨⟨(rank_le_iff hm r).1 le_rfl, member_modEq r _⟩, fun y ⟨le, e⟩ => ?_⟩
  have ey : y = member m r (y / m) := by rw [member, ← e, Nat.mod_add_div]
  rw [ey] at le ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_left m ((rank_le_iff hm r).2 le)) _

private theorem rank_lt {x y : ℕ} (h : x + m ≤ y) : rank m r x < rank m r y :=
  (Nat.lt_succ_self _).trans_le ((Nat.add_div_right _ hm).symm.trans_le (Nat.div_le_div_right (by omega)))

end

private theorem rank_mono (m r : ℕ) {x y : ℕ} (h : x ≤ y) : rank m r x ≤ rank m r y := Nat.div_le_div_right (by omega)

section
variable {m r low high x : ℕ}

/-- The rank of candidate `k`. -/
private def place (m r low high x k : ℕ) : ℕ :=
  rank m r (low + 1) + (rank m r (x + 1) - rank m r (low + 1) + k) % (rank m r (high + 1) - rank m r (low + 1))

/-- The step that returns to the beginning of the interval. -/
private def wrap (m r low high t : ℕ) : ℕ := if high < member m r t then rank m r (low + 1) else t

private theorem place_zero (hm : 0 < m) (h : low ≤ x ∧ x ≤ high) :
    wrap m r low high (rank m r (x + 1)) = place m r low high x 0 := by
  have := rank_mono m r (Nat.succ_le_succ h.1); have := rank_mono m r (Nat.succ_le_succ h.2)
  simp only [wrap, place, ← Nat.succ_le_iff, ← rank_le_iff hm, Nat.succ_eq_add_one] at *; split
  · rw [show rank m r (x + 1) = rank m r (high + 1) by omega]; simp
  · rw [Nat.mod_eq_of_lt] <;> omega

private theorem place_succ (hm : 0 < m) (room : low + m ≤ high) (k : ℕ) :
    wrap m r low high (place m r low high x k + 1) = place m r low high x (k + 1) := by
  have := rank_lt hm r (show low + 1 + m ≤ high + 1 by omega)
  simp only [wrap, place, ← Nat.succ_le_iff, ← rank_le_iff hm, Nat.succ_eq_add_one, ← add_assoc]
  generalize rank m r (x + 1) - rank m r (low + 1) + k = a
  generalize rank m r (low + 1) = b, rank m r (high + 1) = c at *
  have := Nat.mod_lt a (show 0 < c - b by omega)
  rw [← Nat.mod_add_mod a _ 1]; split
  · rw [show a % (c - b) + 1 = c - b by omega]; simp
  · rw [Nat.mod_eq_of_lt (a := _ + 1)] <;> omega

end

/-! ## The bound `√2 · 2 ^ (L - 1)` -/

theorem sqrt_agrees {L : ℕ} (h : 0 < L) : (2 ^ (2 * L - 1)).sqrt = floorRoot L := by
  rw [floorRoot, ← pow_mul, ← pow_succ']; congr 2; omega

theorem sqrt_eq {L : ℕ} (h : 0 < L) : (2 ^ (2 * L - 1)).sqrt = ⌊√2 * 2 ^ (L - 1)⌋₊ :=
  (sqrt_agrees h).trans (Fips186.floorRoot_eq L)

theorem large_iff (L x : ℕ) : Large L x ↔ √2 * 2 ^ ((L : ℤ) - 1) ≤ (x : ℝ) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt zero_le_two,
    zpow_sub_one₀ two_ne_zero, zpow_natCast, Large, ← Nat.cast_le (α := ℝ), pow_mul']
  push_cast
  constructor <;> intro <;> linarith

theorem large_agrees {L : ℕ} (h : 0 < L) (x : ℕ) : Large L x ↔ floorRoot L < x := by
  rw [large_iff, ← not_le, Fips186.le_floorRoot_iff, not_lt, ← zpow_natCast, Nat.cast_pred h]

/-! ## B.6 -/

variable (H : HashFunction) {seedlen : ℕ} [takes : Takes H seedlen] (seed : BitVec seedlen)

instance : NeZero H.hashlen := ⟨by have := H.sizes; bound⟩

/-- The hash function of the first text, on strings of the length of the seed. -/
def onSeeds (x : Vector Bool seedlen) : Vector Bool H.hashlen := H.Hash x (by simpa using takes.lt)

theorem advance_agrees (i : ℕ) : advance (bitsMsb seed) i = bitsMsb (seed + .ofNat _ i) := by
  rw [advance, bitString_agrees, Fips186.integerToBitString]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [integer_agrees, Fips186.bitStringToInteger, natOfBitsMsb_bitsMsb]

abbrev stream : Stream := .of (onSeeds H) (bitsMsb seed)

private theorem word_eq (i : ℕ) :
    (stream H seed).word i = Fips186.bitStringToInteger (Fips186.Hash H (seed + .ofNat _ i)) := by
  simp only [Stream.of, advance_agrees, integer_agrees]; rfl

theorem words_agrees {length : ℕ} (h : 0 < length) :
    (stream H seed).words length = Fips186.iterations H length + 1 := by
  have : 0 < ceilDiv length H.hashlen := Nat.pos_of_ne_zero fun e => by
    have := le_ceilDiv_mul length H.hashlen; rw [e] at this; omega
  exact (Nat.sub_add_cancel this).symm

theorem number_agrees {length : ℕ} (h : 0 < length) (position : ℕ) : (stream H seed).number length position =
    Fips186.hashSum H (seed + .ofNat _ position) (Fips186.iterations H length) := by
  rw [Fips186.hashSum_eq, Stream.number, words_agrees H seed h]
  simp only [word_eq, BitVec.ofNat_add, BitVec.add_assoc]; rfl

private theorem next_seed {length : ℕ} (h : 0 < length) (position : ℕ) :
    seed + .ofNat _ position + .ofNat _ (Fips186.iterations H length) + 1 =
      seed + .ofNat _ (position + (stream H seed).words length) := by
  simp only [words_agrees H seed h, BitVec.ofNat_add, BitVec.add_assoc]; rfl

private theorem integer_xor {n : ℕ} (X Y : Vector Bool n) : Fips186.bitStringToInteger (X ^^^ Y).toList =
    Fips186.bitStringToInteger X.toList ^^^ Fips186.bitStringToInteger Y.toList := Nat.eq_of_testBit_eq fun i => by
  simp only [Fips186.bitStringToInteger, natOfBitsMsb, Nat.testBit_xor, testBit_natOfBitsLsb]
  rcases lt_or_ge i n with h | h
  · simp [h, show (X ^^^ Y) = Vector.zipWith (· ^^ ·) X Y from rfl]
  · simp [h]

private theorem or_one (c : ℕ) : c ||| 1 = 2 * (c / 2) + 1 := Nat.eq_of_testBit_eq fun i => by
  rcases i with _ | i
  · simp
  · simp [Nat.testBit_succ, Nat.or_div_two, show (2 * (c / 2) + 1) / 2 = c / 2 by omega]

private theorem certified_iff (c c₀ : Positive) {k : ℕ} (e : c.val - 1 = k * c₀) (a : ℕ) : certified c c₀ a ↔
    1 = Int.gcd (powMod (2 + a % (c - 3)) k c - 1) c ∧ 1 = powMod (powMod (2 + a % (c - 3)) k c) c₀ c := by
  simp only [certified, power_eq, powMod_eq, e, Nat.mul_div_cancel _ c₀.2, decide_eq_true_eq, eq_comm (a := 1)]

/-- A result of the second text in the form of the first. -/
def Found.view (f : Found) : ℕ × BitVec seedlen × ℕ := (f.prime, seed + .ofNat _ f.position, f.counter)

private theorem short_eq (length start d i : ℕ) (h : i + d = 4 * length) :
    (Fips186.ST_Random_Prime.short H length (seed + .ofNat _ (start + 2 * i)) i).map (Prod.map (·.val) id) =
    ((List.range' i (d + 1)).findSome? fun i =>
      let c := (2 ^ (length - 1) + ((stream H seed).word (start + 2 * i) ^^^ (stream H seed).word (start + 2 * i + 1)) %
        2 ^ (length - 1)) ||| 1
      if trialDivision c then some ⟨c, start + 2 * (i + 1), i + 1⟩ else none).map (Found.view seed) := by
  have next : seed + .ofNat _ (start + 2 * i) + 2 = seed + .ofNat _ (start + 2 * (i + 1)) := by
    simp only [mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  have one (j : ℕ) : seed + .ofNat _ (j + 1) = seed + .ofNat _ j + 1 := by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  rw [Fips186.ST_Random_Prime.short, List.range'_succ, List.findSome?_cons]
  simp only [integer_xor, or_one, word_eq, trialDivision_agrees, next, one]
  split
  · rfl
  · rcases d with _ | d
    · rw [if_yes (by omega)]; rfl
    · rw [if_no (by omega), short_eq length start d (i + 1) (by omega)]
      simp only [or_one, word_eq, trialDivision_agrees, one]

private theorem member_one (c₀ : Positive) (t : ℕ) : member (2 * c₀) 1 t = 2 * t * c₀ + 1 := by
  have := c₀.2
  rw [member, Nat.mod_eq_of_lt (by omega)]; ring

private theorem rank_one (c₀ : Positive) (x : ℕ) : rank (2 * c₀) 1 (x + 1) = ceilDiv x (2 * c₀) := by
  have := c₀.2
  rw [rank, Nat.mod_eq_of_lt (by omega), ceilDiv]; congr 1; omega

private theorem long_eq {length : ℕ} (c₀ : Positive) (old position x : ℕ) (pos : 0 < length)
    (room : 2 ^ (length - 1) + 2 * c₀.val ≤ 2 ^ length) (d k t : ℕ) (h : k + d + 1 = 4 * length)
    (ht : wrap (2 * c₀) 1 (2 ^ (length - 1)) (2 ^ length) t = place (2 * c₀) 1 (2 ^ (length - 1)) (2 ^ length) x k) :
    (Fips186.ST_Random_Prime.long H length c₀ old t
      (seed + .ofNat _ (position + (stream H seed).words length * (k + 1))) (old + k)).map (Prod.map (·.val) id) =
    ((List.range' k (d + 1)).findSome? fun k =>
      let c := cycle (2 * c₀) 1 (2 ^ (length - 1)) (2 ^ length) x k
      if certified c c₀ ((stream H seed).number length (position + (stream H seed).words length * (k + 1))) then
        some ⟨c, position + (stream H seed).words length * (k + 2), old + k + 1⟩
      else none).map (Found.view seed) := by
  have next := place_succ (r := 1) (x := x) (by have := c₀.2; omega) room k
  rw [wrap, member_one, rank_one] at ht
  have e : cycle (2 * c₀) 1 (2 ^ (length - 1)) (2 ^ length) x k = _ := member_one c₀ _
  change _ = 2 * place _ _ _ _ _ _ * _ + 1 at e
  rw [Fips186.ST_Random_Prime.long, List.range'_succ, List.findSome?_cons]
  simp only [gt_iff_lt, ht, next_seed H seed pos, ← number_agrees H seed pos, add_assoc position, ← Nat.mul_succ, e]
  generalize place _ _ _ _ _ k = t at *
  simp only [certified_iff ⟨2 * t * c₀ + 1, by omega⟩ c₀ (k := 2 * t) rfl]
  split
  · rfl
  · rcases d with _ | d
    · rw [if_yes (by omega)]; rfl
    · rw [if_no (by omega)]; exact long_eq c₀ old position x pos room d (k + 1) _ (by omega) next

private theorem cases_of_map {α β γ : Type} {f : α → γ} {g : β → γ} {a : Option α} {b : Option β}
    (h : a.map f = b.map g) : a = none ∧ b = none ∨ ∃ x y, a = some x ∧ b = some y ∧ f x = g y := by
  cases a <;> cases b <;> simp_all

theorem Stream.randomPrime_agrees (length start : ℕ) :
    ((stream H seed).randomPrime length start).map (Found.view seed) =
      (Fips186.ST_Random_Prime H length (seed + .ofNat _ start)).map (Prod.map (·.val) id) := by
  rw [Stream.randomPrime, Fips186.ST_Random_Prime]
  split
  · rfl
  by_cases h : length < 33
  · rw [if_yes h, if_yes (by omega), List.range_eq_range']
    exact (short_eq H seed length start _ 0 (by omega)).symm
  rw [if_no h, if_no (by omega)]
  obtain ⟨e, e'⟩ | ⟨⟨_, position, counter⟩, ⟨c₀, _, _⟩, e, e', ⟨⟩⟩ :=
    cases_of_map (Stream.randomPrime_agrees ((length + 1) / 2 + 1) start)
  · rw [e, show ceilDiv length 2 = (length + 1) / 2 from rfl, e']; rfl
  have size := (Fips186.ST_Random_Prime_success H e').2.2.1
  have : c₀.val < 2 ^ ((length + 1) / 2 + 1) := size ▸ Fips186.lt_two_pow_len c₀
  have : 2 ^ ((length + 1) / 2 + 1 + 1) ≤ 2 ^ (length - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have : 2 ^ length = 2 ^ (length - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have := Nat.mod_lt ((stream H seed).number length position) (Nat.two_pow_pos (length - 1))
  rw [e, show ceilDiv length 2 = (length + 1) / 2 from rfl, e', List.range_eq_range',
    show 4 * length = 4 * length - 1 + 1 by omega]
  refine (long_eq H seed c₀ counter position _ (by omega) (by omega) _ 0 _ (by omega)
    (place_zero (by have := c₀.2; omega) (by omega))).symm.trans ?_
  simp only [rank_one, number_agrees H seed (show 0 < length by omega), zero_add, mul_one, ← next_seed H seed (show 0 < length by omega)]
  rfl
termination_by length
decreasing_by omega

theorem randomPrime_cases (N start : ℕ) :
    (stream H seed).randomPrime N start = none ∧ Fips186.ST_Random_Prime H N (seed + .ofNat _ start) = none ∨
    ∃ (p : Positive) (s c : ℕ), (stream H seed).randomPrime N start = some ⟨p, s, c⟩ ∧
      Fips186.ST_Random_Prime H N (seed + .ofNat _ start) = some (p, seed + .ofNat _ s, c) :=
  (cases_of_map (Stream.randomPrime_agrees H seed N start)).imp_right <| by
    rintro ⟨⟨⟩, ⟨_, _, _⟩, e, e', ⟨⟩⟩; exact ⟨_, _, _, e, e'⟩

theorem randomPrime_agrees (length : ℕ) : randomPrime (onSeeds H) length (bitsMsb seed) =
    (Fips186.ST_Random_Prime H length seed).map fun (p, s, counter) => (p.val, bitsMsb s, counter) := by
  obtain ⟨e, e'⟩ | ⟨_, _, _, e, e'⟩ := randomPrime_cases H seed length 0
  all_goals simp_all [randomPrime, advance_agrees]

/-! ## B.10 -/

private theorem residue_mod {a p₂ y : ℕ} (ha : 0 < a) (co : a.Coprime p₂) (hy : 1 ≤ y ∧ y ≤ p₂ ∧ y * a ≡ 1 [MOD p₂]) :
    residue a p₂ % (2 * a * p₂) = 2 * (p₂ - y) * a + 1 := by
  obtain ⟨-, inv⟩ := reciprocal_spec (Nat.mod_lt a (show 0 < p₂ by omega)) (by rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm])
  have inv : a * reciprocal (a % p₂) p₂ ≡ 1 [MOD p₂] := ((Nat.mod_modEq a p₂).mul_right _).symm.trans inv
  have same := (inv.trans (mul_comm y a ▸ hy.2.2).symm).cancel_left_of_coprime co.symm
  have : (p₂ - 1) * reciprocal (a % p₂) p₂ ≡ p₂ - y [MOD p₂] := (same.mul_left _).trans <| Nat.modEq_iff_dvd.2
    ⟨1 - y, by zify [hy.2.1, show 1 ≤ p₂ by omega]; ring⟩
  rw [residue, (this.mul_left' (2 * a)).add_left 1, Nat.mod_eq_of_lt]
  · ring
  · zify [hy.2.1]; nlinarith [hy.1]

section
variable {p₀ p₁ p₂ : Positive} {y : ℕ} (co : (p₀.val * p₁).Coprime p₂) (hy : 1 ≤ y ∧ y ≤ p₂ ∧ y * (p₀ * p₁) ≡ 1 [MOD p₂])
include co hy

private theorem member_residue (t : ℕ) :
    member (2 * (p₀ * p₁) * p₂) (residue (p₀ * p₁) p₂) t = 2 * ((t + 1) * p₂ - y) * p₀ * p₁ + 1 := by
  rw [member, residue_mod (mul_pos p₀.2 p₁.2) co hy]
  zify [hy.2.1, show y ≤ (t + 1) * p₂ by nlinarith [hy.2.1]]; ring

private theorem rank_residue (x : ℕ) : rank (2 * (p₀ * p₁) * p₂) (residue (p₀ * p₁) p₂) (x + 1) + 1 =
    ceilDiv (2 * y * p₀ * p₁ + x) (2 * p₀ * p₁ * p₂) := by
  have pos := mul_pos p₀.2 p₁.2
  have : 2 * (p₂ - y) * (p₀ * p₁) + 2 * y * p₀ * p₁ = 2 * (p₀ * p₁) * p₂.val := by zify [hy.2.1]; ring
  have : 2 ≤ 2 * y * p₀ * p₁.val := by nlinarith [hy.1]
  rw [rank, residue_mod pos co hy, ceilDiv, mul_assoc 2 p₀.val, ← Nat.add_div_right _ (by omega)]
  congr 1; omega

private theorem search_eq {L e x position : ℕ} (pos : 0 < L)
    (room : floorRoot L + 2 * (p₀ * p₁) * p₂.val ≤ 2 ^ L) (d k j t : ℕ) (h : k + d + 1 = 5 * L)
    (ht : wrap (2 * (p₀ * p₁) * p₂) (residue (p₀ * p₁) p₂) (floorRoot L) (2 ^ L) t =
      place (2 * (p₀ * p₁) * p₂) (residue (p₀ * p₁) p₂) (floorRoot L) (2 ^ L) x k) :
    Fips186.Provable_Prime_Construction.search H L e p₀ p₁ p₂ y (t + 1)
      (seed + .ofNat _ (position + (stream H seed).words L * (j + 1))) k =
    (((((List.range' k (d + 1)).map
        (cycle (2 * (p₀ * p₁) * p₂) (residue (p₀ * p₁) p₂) (floorRoot L) (2 ^ L) x)).filter
        fun p => (p - 1).gcd e = 1).zipIdx j).findSome? fun (p, j) =>
      if certified p p₀ ((stream H seed).number L (position + (stream H seed).words L * (j + 1))) then
        some (⟨p, p₁, p₂, position + (stream H seed).words L * (j + 2)⟩ : Strong)
      else none).map fun f => (f.p, seed + .ofNat _ f.position) := by
  have next := place_succ (r := residue (p₀ * p₁) p₂) (x := x)
    (mul_pos (mul_pos two_pos (mul_pos p₀.2 p₁.2)) p₂.2) room k
  have ht' := congrArg (· + 1) ht
  simp only [wrap, member_residue co hy, apply_ite (· + 1), rank_residue co hy] at ht'
  have e : cycle _ _ (floorRoot L) (2 ^ L) x k = _ := member_residue co hy _
  change _ = 2 * ((place _ _ _ _ _ _ + 1) * _ - _) * _ * _ + 1 at e
  rw [Fips186.Provable_Prime_Construction.search, List.range'_succ, List.map_cons, List.filter_cons, e]
  simp only [gt_iff_lt, ht', next_seed H seed pos, ← number_agrees H seed pos, add_assoc position, ← Nat.mul_succ]
  generalize place _ _ _ _ _ k = t at *
  simp only [← certified_iff ⟨2 * ((t + 1) * p₂ - y) * p₀ * p₁ + 1, by omega⟩ p₀ (k := 2 * ((t + 1) * p₂ - y) * p₁)
    (by simp; ring), decide_eq_true_eq]
  split
  · rw [List.zipIdx_cons, List.findSome?_cons]
    dsimp only
    split
    · rfl
    · rcases d with _ | d
      · rw [if_yes (by omega)]; rfl
      · rw [if_no (by omega)]; exact search_eq pos room d (k + 1) (j + 1) (t + 1) (by omega) next
  · rcases d with _ | d
    · rw [if_yes (by omega)]; rfl
    · rw [if_no (by omega)]; exact search_eq pos room d (k + 1) j (t + 1) (by omega) next

end

theorem Stream.auxiliary_agrees (N start : ℕ) :
    ((stream H seed).auxiliary N start).map (Prod.map id (seed + .ofNat _ ·)) =
      (Fips186.Provable_Prime_Construction.auxiliary H N (seed + .ofNat _ start)).map (Prod.map (·.val) id) := by
  rw [Stream.auxiliary, Fips186.Provable_Prime_Construction.auxiliary]
  split
  · rfl
  obtain ⟨e, e'⟩ | ⟨_, _, _, e, e'⟩ := randomPrime_cases H seed N start
  all_goals rw [e, e']; rfl

private theorem auxiliary_cases (N start : ℕ) :
    (stream H seed).auxiliary N start = none ∧
      Fips186.Provable_Prime_Construction.auxiliary H N (seed + .ofNat _ start) = none ∨
    ∃ (p : Positive) (s : ℕ), (stream H seed).auxiliary N start = some (p.val, s) ∧
      Fips186.Provable_Prime_Construction.auxiliary H N (seed + .ofNat _ start) = some (p, seed + .ofNat _ s) :=
  (cases_of_map (Stream.auxiliary_agrees H seed N start)).imp_right <| by
    rintro ⟨⟨⟩, ⟨_, _⟩, e, e', ⟨⟩⟩; exact ⟨_, _, e, e'⟩

private theorem len_auxiliary {N : ℕ} {s r} (h : Fips186.Provable_Prime_Construction.auxiliary H N (seedlen := seedlen) s = some r) :
    r.1.val < 2 ^ N := by
  rw [Fips186.Provable_Prime_Construction.auxiliary] at h
  split at h
  · cases h; subst N; exact one_lt_two
  · obtain ⟨⟨p, _, _⟩, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact (Fips186.ST_Random_Prime_success H e).2.2.1 ▸ Fips186.lt_two_pow_len p

/-- A result of the second text in the form of the first. -/
def Strong.view (f : Strong) : ℕ × ℕ × ℕ × BitVec seedlen := (f.p, f.p₁, f.p₂, seed + .ofNat _ f.position)

/-- For the lengths that B.10 requires. -/
theorem Stream.construction_agrees {L N₁ N₂ : ℕ} (bound : requiredB10 L (N₁ + N₂)) (start e : ℕ) :
    ((stream H seed).construction L N₁ N₂ start e).map (Strong.view seed) =
      Fips186.Provable_Prime_Construction.construct H L N₁ N₂ (seed + .ofNat _ start) e := by
  rw [Stream.construction, Fips186.Provable_Prime_Construction.construct]
  obtain ⟨e₁, e₁'⟩ | ⟨p₁, s₁, e₁, e₁'⟩ := auxiliary_cases H seed N₁ start
  · rw [e₁, e₁']; rfl
  obtain ⟨e₂, e₂'⟩ | ⟨p₂, s₂, e₂, e₂'⟩ := auxiliary_cases H seed N₂ s₁
  · simp [e₁, e₁', e₂, e₂']
  obtain ⟨e₀, e₀'⟩ | ⟨p₀, s₀, _, e₀, e₀'⟩ := randomPrime_cases H seed ((L + 1) / 2 + 1) s₂
  · simp [e₁, e₁', e₂, e₂', e₀, e₀', ceilDiv]
  simp only [e₁, e₁', e₂, e₂', e₀, e₀', show ceilDiv L 2 = (L + 1) / 2 from rfl, Option.bind_eq_bind, Option.bind_some]
  change Option.map _ (Option.bind (guard ((p₀.val * p₁).gcd p₂ = 1)) _) = _
  by_cases co : (p₀.val * p₁).gcd p₂ = 1
  swap
  · simp [co]
  simp only [requiredB10, decide_eq_true_eq] at bound
  have pos : 0 < L := by omega
  obtain ⟨y, ey, hy⟩ := Fips186.Provable_Prime_Construction.exists_y co
  have low : floorRoot L < 3 * 2 ^ (L - 2) := by
    rw [floorRoot, Nat.sqrt_lt', show L - 1 = L - 2 + 1 by omega, pow_succ 2]; nlinarith [Nat.two_pow_pos (L - 2)]
  have step : 2 * (p₀ * p₁) * p₂.val ≤ 2 ^ (L - 2) := calc
    _ ≤ 2 * (2 ^ ((L + 1) / 2 + 1) * 2 ^ N₁) * 2 ^ N₂ := by
      have := len_auxiliary H e₁'; have := len_auxiliary H e₂'
      have : p₀.val < _ := (Fips186.ST_Random_Prime_success H e₀').2.2.1 ▸ Fips186.lt_two_pow_len p₀
      gcongr
    _ ≤ _ := by rw [← pow_add, ← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have : 2 ^ L = 2 ^ (L - 2) * 4 := by rw [show 4 = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  have := Nat.mod_lt ((stream H seed).number L s₀) (show 0 < 2 ^ L - floorRoot L by omega)
  have key := search_eq H seed co ((hy y).1 rfl) (e := e) (position := s₀) pos (by omega) (5 * L - 1) 0 0 _ (by omega)
    (place_zero (x := floorRoot L + (stream H seed).number L s₀ % (2 ^ L - floorRoot L))
      (mul_pos (mul_pos two_pos (mul_pos p₀.2 p₁.2)) p₂.2) (by omega))
  rw [rank_residue co ((hy y).1 rfl), zero_add, mul_one, show 5 * L - 1 + 1 = 5 * L by omega, ← List.range_eq_range'] at key
  have choose {α : Type} (f : ℕ → Option α) :
      (if p₂.val = 1 then f 1 else (Fips186.inverse (p₀ * p₁ % p₂) p₂).bind f) = f y := by
    split at ey
    · rw [if_yes ‹_›, Option.some.inj ey]
    · rw [if_no ‹_›, ey]; rfl
  rw [if_no (not_not.2 co)]
  refine .trans ?_ (choose _).symm
  simp only [next_seed H seed pos, ← number_agrees H seed pos, key, sqrt_agrees pos, guard, if_yes co]
  change Option.map _ (List.findSome? _ _) = _
  cases found : List.findSome? _ _
  · rfl
  · obtain ⟨_, -, found⟩ := List.exists_of_findSome?_eq_some found
    split at found <;> cases found; rfl

theorem minimum_agrees (L : ℕ) (c) : minimum L = (Fips186.TableA1 (2 * L) c).min := by
  unfold minimum Fips186.TableA1; grind

theorem maximumProvable_agrees (L : ℕ) (c) : maximumProvable L = (Fips186.TableA1 (2 * L) c).provable := by
  unfold maximumProvable Fips186.TableA1; grind

theorem acceptable_agrees (L N₁ N₂ : ℕ) :
    acceptable L N₁ N₂ = Fips186.Provable_Prime_Construction.acceptable L N₁ N₂ := by
  simp only [acceptable, Fips186.Provable_Prime_Construction.acceptable, ← minimum_agrees, ← maximumProvable_agrees,
    show 2 * L ≥ 2048 ↔ 1024 ≤ L by omega]

theorem Stream.provablePrime_agrees (L N₁ N₂ start e : ℕ) :
    ((stream H seed).provablePrime L N₁ N₂ start e).map (Strong.view seed) =
      Fips186.Provable_Prime_Construction H L N₁ N₂ (seed + .ofNat _ start) e := by
  rw [Stream.provablePrime, Fips186.Provable_Prime_Construction, acceptable_agrees]
  rw [ite_not]
  split
  · have := Fips186.Provable_Prime_Construction.acceptable_bound ‹_›
    rw [Stream.construction_agrees]
    simpa [requiredB10, ceilDiv] using this
  · rfl

end Standards.Fips186Second
