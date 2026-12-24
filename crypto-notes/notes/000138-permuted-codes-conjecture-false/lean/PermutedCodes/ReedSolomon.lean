import PermutedCodes.ReedSolomon.Advantage
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Search.Field
import Shared.LinearAlgebra.Numerical

/-!
# Reed–Solomon codes written in bits (Theorem 11.1)

The algorithm finds the length `b` of a symbol from the number of columns, builds a field with `2 ^ b` elements, and runs the
test on `b`-tuples. The tuples, the guesses and the monomials each number `2 ^ O(b²)`.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Filter TupleTest
open scoped Classical

namespace ReedSolomon

variable {α η₀ : ℝ} (p : Constants α η₀) {N b : ℕ}

/-- The number `b` of bits in a symbol, found from the number `M = (2 ^ b - 1) b` of columns. It is the first `b` at which
`log₂ (M / b + 1)` is no longer above `b`. -/
def symbolLength (M : ℕ) : ℕ := #{i ∈ range (Nat.log 2 M) | Nat.log 2 (M / (i + 1) + 1) > i + 1} + 1

theorem symbolLength_le (M : ℕ) : symbolLength M ≤ Nat.log 2 M + 1 :=
  Nat.succ_le_succ ((card_filter_le _ _).trans_eq (card_range _))

theorem symbolLength_eq (hb : 0 < b) (length : N + 1 = 2 ^ b) : symbolLength (N * b) = b := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have log : b ≤ Nat.log 2 (N * (b + 1)) :=
    Nat.le_log_of_pow_le one_lt_two (le_trans (by omega) (Nat.le_mul_of_pos_right N hb))
  have exact : Nat.log 2 (N + 1) = b + 1 := length ▸ Nat.log_pow one_lt_two _
  refine congrArg (· + 1) ((congrArg card (Finset.ext fun i => ?_)).trans (card_range b))
  simp only [mem_filter, mem_range, Nat.succ_eq_add_one]
  obtain le | le := le_total (i + 1) (b + 1)
  · have := Nat.log_mono_right (b := 2)
      (Nat.add_le_add_right ((Nat.le_div_iff_mul_le i.succ_pos).2 (Nat.mul_le_mul_left N le)) 1)
    obtain rfl | ne := eq_or_ne i b
    · simp [exact]
    · simp only [Nat.succ_eq_add_one] at this; omega
  · have := Nat.log_mono_right (b := 2)
      (Nat.add_le_add_right (Nat.div_le_of_le_mul ((Nat.mul_le_mul_left N le).trans_eq (mul_comm ..))) 1)
    omega

theorem two_pow_symbolLength_sq_le (M : ℕ) : 2 ^ (symbolLength M * symbolLength M) ≤ (M ^ Nat.log 2 M) ^ 3 * 2 := by
  obtain rfl | pos := M.eq_zero_or_pos
  · simp [symbolLength]
  refine le_trans ?_ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') _) 3))
  rw [← pow_mul, ← pow_mul, ← pow_succ]
  exact Nat.pow_le_pow_right two_pos <| by
    linarith [Nat.mul_le_mul (symbolLength_le M) (symbolLength_le M), Nat.le_mul_self (Nat.log 2 M)]

theorem monomials_le (b : ℕ) : (p.k * b + p.τ b).choose (p.k * b) ≤ (2 ^ (b * b)) ^ ((p.a + 1) * p.k) := by
  obtain rfl | pos := b.eq_zero_or_pos
  · simp
  have hτ : p.τ b < 2 ^ (p.a * b + b) := Nat.pow_lt_pow_right one_lt_two (by linarith [Nat.div_le_self (p.a * b) p.n])
  rw [add_comm]
  exact (Nat.choose_add_le_add_one_pow ..).trans ((Nat.pow_le_pow_left hτ _).trans_eq (by ring))

/-- In time `M ^ O(log M)`, one can build the field and run the test. -/
theorem exists_algorithm : ∃ (L : ℕ → Type) (_ : ∀ b, Field (L b)) (_ : ∀ b, Fintype (L b)),
    (∀ b > 0, Fintype.card (L b) = 2 ^ b) ∧ PolyTimeIn (fun Y : Input (ZMod 2) => Y.2.1 ^ Nat.log 2 Y.2.1)
      fun Y => p.testOver (L (symbolLength Y.2.1)) (symbolLength Y.2.1) Y := by
  have size : PBound (paddedBy fun b : ℕ => 2 ^ max b 1) fun b => Fintype.card (ZMod 2) ^ max b 1 :=
    (PTime.paddedBy_bound fun b : ℕ => 2 ^ max b 1).pbound
  obtain ⟨F⟩ :=
    ComputedExtension.of_small (K := fun _ => ZMod 2) (.const _) (.const _) (by polytime) (fun _ => by omega) size
  have card (b) (hb : b > 0) : Fintype.card (F.L b) = 2 ^ b := by rw [F.card_eq, ZMod.card, max_eq_left hb]
  refine ⟨F.L, F.field, F.fintype, card, (polyTimeIn_pow_iff (by polytime) (by polytime)).2 ?_⟩
  have budget := (PTime.paddedBy_bound fun Y : Input (ZMod 2) => Y.2.1 ^ Nat.log 2 Y.2.1).pbound
  have hY := PTime.paddedBy_self (T := fun Y : Input (ZMod 2) => Y.2.1 ^ Nat.log 2 Y.2.1)
  generalize (paddedBy fun Y : Input (ZMod 2) => Y.2.1 ^ Nat.log 2 Y.2.1) = e at *
  have hM : PTime e fun Y => Y.2.1 := PTree.fst (PTree.snd hY)
  have entries : PTime e fun Y => Y.2.2 := PTree.snd (PTree.snd hY)
  have hb : PTime e fun Y => symbolLength Y.2.1 := by polytime
  -- Everything is polynomial in `2 ^ b²` and `M ^ b`.
  have square : PBound e fun Y => 2 ^ (symbolLength Y.2.1 * symbolLength Y.2.1) :=
    ((budget.pow 3).mul (.const 2)).of_le fun Y => two_pow_symbolLength_sq_le Y.2.1
  have tuples : PBound e fun Y => Y.2.1 ^ symbolLength Y.2.1 := (budget.mul hM.pbound).of_le fun ⟨_, M, _⟩ =>
    M.eq_zero_or_pos.elim (fun zero => by simp [zero, symbolLength]) fun pos => Nat.pow_le_pow_right pos (symbolLength_le M)
  have hq : PBound e fun Y => 2 ^ max (symbolLength Y.2.1) 1 :=
    square.two_pow_of_le fun Y => (max_eq_left (Nat.succ_pos _)).trans_le (Nat.le_mul_self _)
  have hτ : PBound e fun Y => 2 ^ (p.a * symbolLength Y.2.1 / p.n) :=
    square.two_pow_of_le_mul p.a fun Y => (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.le_mul_self _))
  have monomials := (square.pow ((p.a + 1) * p.k)).of_le fun Y => monomials_le p (symbolLength Y.2.1)
  have field : PTree e fun Y => paddedBy (fun b : ℕ => 2 ^ max b 1) (symbolLength Y.2.1) :=
    show PTime e fun Y => (symbolLength Y.2.1, 2 ^ max (symbolLength Y.2.1) 1) by polytime
  have hK := F.pfield.pull _ field
  refine PTime.decide <| pdec_accepts hK ((F.listed (.const _) (by polytime) size).pull _ field)
    (fun Y => card _ (Nat.succ_pos _)) hb ?_ ?_ ?_ square tuples
    (square.two_pow_of_le_mul p.k fun _ => (mul_left_comm ..).le) ?_
  all_goals polytime [pdec_commonZeros_polys]

/-- **Theorem 11.1.** -/
theorem recognizes (α0 : 0 < α) (η0 : 0 < η₀) (η1 : η₀ < 1) (h : 2 * binaryEntropy (η₀ / 2) < 1 - α) :
    RecognizesReedSolomon α η₀ := by
  obtain ⟨p⟩ := exists_constants η0 η1 h
  obtain ⟨L, _, _, card, fast⟩ := exists_algorithm p
  obtain ⟨c, large⟩ := advantage p α0.le η1.le
  obtain ⟨b₀, large⟩ := eventually_atTop.1 large
  refine ⟨p.k, max c (2 * b₀ ^ 2), _, fast, fun K _ _ _ N b x B C hC η hη Q hQ => ?_⟩
  obtain ⟨cardK, length⟩ := sizes x B
  have hb : 0 < b := Nat.pos_of_ne_zero fun zero => Fintype.one_lt_card.ne' (zero ▸ cardK)
  obtain small | big := le_total b b₀
  · have : 2 ≤ max c (2 * b₀ ^ 2) / b ^ 2 := (le_div_iff₀ (by positivity)).2 (le_max_of_le_right (by gcongr))
    exact le_trans (by linarith) (neg_one_le_adv ..)
  · show _ ≤ Adv ((fun b => p.testOver (L b) b) (symbolLength (N * b))) _
    rw [symbolLength_eq hb length]
    exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _)) 1)
      (large b big (L b) K (card b hb) N x B C hC η hη Q hQ)

end ReedSolomon

theorem reedSolomon_in_bits : ReedSolomonInBits :=
  ⟨fun _ hα _ hη => ReedSolomon.recognizes hα.1 hη.1 hη.2,
    ReedSolomon.recognizes (by norm_num) (by norm_num) (by norm_num) (by unfold binaryEntropy; numerical)⟩

end PermutedCodes
