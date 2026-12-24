import TwoSource.GoodSeeds.Hashing
import TwoSource.Seeded

/-!
# Almost independent outputs from good seeds (Section 9)

The voters' function `hCB` is a correlation breaker whose advice is extended by a hash of the source. This file chooses
the lengths. The correlation breaker is analyzed in `CorrelationBreaker`, and the effect of the hash in
`GoodSeeds/Hashing`.

One parameter `s` bounds all of the paper's `u`, `a`, `ν` and `log n`. Any polynomial length of the seed will do, so
the powers of `s` are generous.
-/

noncomputable section

namespace TwoSource

variable {n d a s u : ℕ}

/-! ## The correlation breaker -/

/-- The four seeded extractors have error `2 ^ (-s ^ 2)`. The seed has `s ^ 11` bits, and the state `s ^ 8`. -/
def flipFlop (n s r : ℕ) : FlipFlop n (s ^ 11) (s ^ 8) (s ^ 6) r where
  extX := seededExt (s ^ 2) _
  extQ := seededExt (s ^ 2) _
  extY := seededExt (s ^ 2) _
  extOut := seededExt (s ^ 2) _

/-- The correlation breaker with advice. -/
def advCB (s r : ℕ) (x : BitString n) (y : BitString (s ^ 11)) (advice : BitString a) : BitString r :=
  (flipFlop n s r).output x y advice

theorem valid_flipFlop (r : ℕ) (hs : Large s) (hn : n ≤ 2 ^ s) (hu : u < s) :
    (flipFlop n s r).Valid (u + 1) (s ^ 2) := by
  have short (j : ℕ) (hj : j ≤ 11) : s ^ j ≤ 2 ^ s ^ 2 :=
    calc s ^ j ≤ (2 ^ s) ^ j := Nat.pow_le_pow_left Nat.lt_two_pow_self.le j
      _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_right (by positivity) (by have := hs.le; omega)
      _ = 2 ^ s ^ 2 := by rw [← pow_mul, sq]
  have strong {n m k : ℕ} (hn : n ≤ 2 ^ s ^ 2) (hk : m + m / 16 + s ^ 4 ≤ k) :
      IsStrongExtractor (seededExt (s ^ 2) m : BitString n → BitString (s ^ 6) → _) k (2⁻¹ ^ s ^ 2) :=
    isStrongExtractor_seededExt (hs.pow 2) hn (by rw [← pow_mul]) (by rwa [← pow_mul])
  have source : n ≤ 2 ^ s ^ 2 := hn.trans (Nat.pow_le_pow_right two_pos (hs.le_pow 2))
  have h₁ := hs.absorb 4 6
  have h₂ := hs.absorb 6 8
  refine ⟨strong source (by omega), strong (short 8 (by omega)) (by omega), strong (short 11 le_rfl) (by omega),
    strong source (by omega), ?_⟩
  have : (u + 1) * s ^ 6 ≤ s ^ 7 := (Nat.mul_le_mul_right _ hu).trans_eq (by ring)
  linarith [hs.absorb 7 8, hs.absorb 2 8, (hs.pow 8).le]

/-- **Theorem 9.3.** -/
theorem isCorrelationBreaker_advCB (r : ℕ) (hs : Large s) (hn : n ≤ 2 ^ s) (ha : a ≤ s) (hu : u < s) :
    IsCorrelationBreaker (advCB s r : BitString n → _ → BitString a → _) u (s ^ 11 + (u + 2) * r) (2⁻¹ ^ s) := by
  have states : (u + 1) * s ^ 8 ≤ s ^ 9 := (Nat.mul_le_mul_right _ hu).trans_eq (by ring)
  have rounds : a * ((u + 1) * s ^ 8) ≤ s ^ 10 := (Nat.mul_le_mul ha states).trans_eq (by ring)
  have growth : 6 * 9 ^ a ≤ 2 ^ (3 + 4 * a) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) a)
  refine ((valid_flipFlop r hs hn hu).isCorrelationBreaker (a := a) ?_).encode Function.injective_id ?_
  · linarith [hs.absorb 10 11, hs.absorb 9 11, hs.absorb 8 11, hs.absorb 2 11, (hs.pow 11).le]
  · exact_mod_cast mul_half_pow_le (b := s ^ 2) (c := s) growth (by linarith [hs.absorb 1 2, hs.le])

/-! ## The voters' function -/

/-- The exponent of the seed length of `hCB`. -/
@[irreducible] def c₁ : ℕ := 45

theorem c₁_pos : 0 < c₁ := by unfold c₁; norm_num

/-- A seed of `hCB` begins with a key for the hash function and a seed for the correlation breaker. -/
def readSeed (s : ℕ) (seed : BitString d) : BitString (s ^ 2) × BitString ((s ^ 4) ^ 11) :=
  (Complexity.left (prefixOf (s ^ 2 + (s ^ 4) ^ 11) seed), Complexity.right (prefixOf (s ^ 2 + (s ^ 4) ^ 11) seed))

/-- The function of Lemma 9.5. -/
def hCB (s r : ℕ) (x : BitString n) (seed : BitString d) (advice : BitString a) : BitString r :=
  advCB (s ^ 4) r x (readSeed s seed).2
    (Fin.append advice (Fin.append (readSeed s seed).1 (hash (readSeed s seed).1 x)))

theorem law_readSeed (h : s ^ 2 + (s ^ 4) ^ 11 ≤ d) : law (readSeed s : BitString d → _) = unif _ :=
  (law_comp (law_prefixOf h) (Fin.appendEquiv _ _).symm).trans (law_bijective (Equiv.bijective _))

/-- **Lemma 9.5.** -/
theorem mostSeedsGood_hCB (r : ℕ) (hs : Large s) (hn : n ≤ 2 ^ s) (ha : a ≤ s) (hu : u ≤ s) (hd : s ^ c₁ ≤ d) :
    MostSeedsGood (hCB s r : BitString n → BitString d → BitString a → BitString r) (s ^ c₁ + (u + 2) * r) u
      (2⁻¹ ^ s) := by
  have h₀ := hs.le
  have h₁ : 1000000 * s ≤ s ^ 2 := by simpa only [pow_one] using hs.absorb 1 2
  have h₂ := hs.absorb 2 3
  have h₃ := hs.absorb 3 4
  have h₄ := hs.absorb 4 c₁ (by unfold c₁; norm_num)
  have h₅ : 1000000 * (s ^ 4) ^ 11 ≤ s ^ c₁ := by rw [← pow_mul]; exact hs.absorb _ _ (by unfold c₁; norm_num)
  have write : Function.Injective fun c : BitString a × BitString (s ^ 2) × BitString (s ^ 2) =>
      Fin.append c.1 (Fin.append c.2.1 c.2.2) :=
    (((Equiv.refl _).prodCongr (Fin.appendEquiv _ _)).trans (Fin.appendEquiv _ _)).injective
  have breaker := (isCorrelationBreaker_advCB (n := n) (u := u) r (hs.pow 4)
    (hn.trans (Nat.pow_le_pow_right two_pos (hs.le_pow 4))) (by omega) (by omega)).encode write
    (half_pow_le (a := 8 * s ^ 3 + (s + 1) + (s + 2)) (by omega))
  have good := breaker.mostSeedsGood (H := hash) (a := a + (s ^ 2 + s ^ 2))
    (fun x x' ne => (pr_hash_eq_le hs hn le_rfl ne).trans (half_pow_le (by omega)))
    (by simp only [Fintype.card_prod, card_bitString, pow_add, le_rfl])
    ((Nat.mul_le_mul (show _ ≤ 4 * s ^ 2 by omega) (show _ ≤ 2 * s by omega)).trans_eq (by ring))
  exact good.read (law_readSeed (by omega)) (by omega)

end TwoSource
