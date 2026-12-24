import MerkleKeySize.Attack
import MerkleKeySize.Background.Queries
import Shared.LinearAlgebra.Numerical

/-!
# Merkle's puzzles (Proposition 3.5)

Our parties give up if a tag fits more than once, where the paper's pick one of the candidates. This costs nothing in the
bound on failure, and whenever Bob does output a key it is the one at Alice's solution.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Real KEM
open scoped Classical

/-- The solution of `P`, if there is exactly one. -/
def onlySolution {ι : Type} (P : ι → Prop) : Option ι := if h : ∃! i, P i then some h.choose else none

theorem onlySolution_of_mem {ι : Type} {P : ι → Prop} {i : ι} (hi : P i) :
    onlySolution P = some i ∨ onlySolution P = none ∧ ∃ j, j ≠ i ∧ P j := by
  rw [onlySolution]
  split_ifs with h
  · exact .inl (congrArg some (h.choose_spec.2 i hi).symm)
  · exact .inr ⟨rfl, by by_contra! only; exact h ⟨i, hi, fun j hj => not_not.1 fun ne => only j ne hj⟩⟩

variable (m W : ℕ) [NeZero m] [NeZero W] (Tag Key : Type) [Fintype Tag] [Inhabited Tag] [Fintype Key] [Nonempty Key]

/-- **Merkle's scheme,** with `m` puzzles that each take `W` queries to solve. The value at a solution has three parts: the
tag that Alice publishes, the tag that Bob sends back, and the key. -/
abbrev merkle : KEM (Fin m → Tag) Tag Key where
  Point := Fin m × Fin W
  Value := Tag × Tag × Key
  AliceCoins := Fin m → Fin W
  BobCoins := Fin m
  SecretKey := Fin m → Tag × Key
  gen x := do
    let v ← queryAll fun i => (i, x i)
    return (fun i => (v i).1, fun i => (v i).2)
  enc pk k := do
    let v ← queryAll fun z => (k, z)
    return (onlySolution fun z => (v z).1 = pk k).elim (default, none) fun z => ((v z).2.1, some (v z).2.2)
  dec sk ct := return (onlySolution fun i => (sk i).1 = ct).map fun i => (sk i).2

variable {m W Tag Key}

theorem merkle_queries (h : m ≤ W) : (merkle m W Tag Key).QueriesAtMost W :=
  ⟨fun O r ct => by simpa [aliceQueries] using h, fun O pk ω => by simp⟩

theorem merkle_nonAdaptive (h : m ≤ W) : (merkle m W Tag Key).NonAdaptiveAlice W := fun x =>
  ⟨Finset.univ.image fun i => (i, x i), Finset.card_image_le.trans (by simpa using h), by simp [aliceQueries]⟩

/-- The parties agree unless one of the two tags is repeated. -/
theorem merkle_failure : (merkle m W Tag Key).failure ≤ (W + m) / Fintype.card Tag := by
  rw [KEM.failure, agreement, ← Law.pr_not, pr_session]
  refine Law.ex_le_const _ fun x => Law.ex_le_const _ fun k => ?_
  have first := pr_same_tag_le (tag := fun v : Tag × Tag × Key => v.1)
    (fun t => ((pr_unif_fst (· = t)).trans (pr_unif_eq t)).le) (fun z : Fin W => (k, z)) (k, x k)
  have second := pr_same_tag_le (tag := fun v : Tag × Tag × Key => v.2.1)
    (fun t => ((pr_unif_snd fun u : Tag × Key => u.1 = t).trans ((pr_unif_fst (· = t)).trans (pr_unif_eq t))).le)
    (fun i => (i, x i)) (k, x k)
  refine le_trans (Law.pr_le_add _ fun O disagree => ?_)
    ((add_le_add first second).trans_eq (by simp only [Fintype.card_fin]; ring))
  rcases onlySolution_of_mem (P := fun z => (O (k, z)).1 = (O (k, x k)).1) rfl with bob | ⟨-, z, ne, same⟩
  · rcases onlySolution_of_mem (P := fun i => (O (i, x i)).2.1 = (O (k, x k)).2.1) rfl with alice | ⟨-, i, ne, same⟩
    · simp [bob, alice, Agree] at disagree
    · exact .inr ⟨i, by simp [ne], same⟩
  · exact .inl ⟨z, by simp [ne], same⟩

/-- With the public key and `T` queries, an attacker solves at most `2T / W` of the puzzles on average. -/
theorem merkle_puzzles_solved {T : ℕ} {A : (Fin m → Tag) → QueryAlg (Fin m × Fin W) (Tag × Tag × Key) Key}
    (bounded : ∀ pk, (A pk).AtMost T) :
    ∑ k, ((unif (Fin m → Fin W)).ex fun x => (randomOracle _ _).pr fun O => (k, x k) ∈ (A fun i => (O (i, x i)).1).asked O) ≤
      2 * T / W := by
  -- Draw the values at the solutions apart from the rest of the oracle.
  let plant (x : Fin m → Fin W) (O : Fin m × Fin W → Tag × Tag × Key) (v : Fin m → Tag × Tag × Key) (z : Fin m × Fin W) :=
    if z.2 = x z.1 then v z.1 else O z
  have part x : IsPart (fun O i => O (i, x i)) (plant x) :=
    ⟨by simp [plant], fun _ => funext (by grind), fun _ _ _ => funext (by grind)⟩
  have planted k : ((unif (Fin m → Fin W)).ex fun x =>
      (randomOracle _ _).pr fun O => (k, x k) ∈ (A fun i => (O (i, x i)).1).asked O) = (unif _).ex fun O => (unif _).ex fun v =>
        (unif _).pr fun x => (k, x k) ∈ (A fun i => (v i).1).asked (plant x O v) := by
    rw [Law.ex_congr _ fun x => pr_resample (part x) _, Law.ex_comm]
    exact Law.ex_congr _ fun O => by simpa [plant] using ex_pr_comm ..
  simp only [planted, ← Law.ex_sum]
  refine Law.ex_le_const _ fun O => Law.ex_le_const _ fun v => ?_
  simpa using sum_pr_solved_le (bounded _) (place := Prod.mk) (by simp) (plant · O v) fun d d' z h => by
    have := h z.1
    grind

/-- Until Eve queries the solution of Bob's puzzle, the ciphertext and the key might as well be independent and uniform. -/
theorem merkle_success {T : ℕ} {Eve : (merkle m W Tag Key).Attacker} (bounded : ∀ pk ct, (Eve pk ct).AtMost T) :
    (merkle m W Tag Key).success Eve ≤ 2 * T / W / m + 1 / Fintype.card Key := by
  let pk (x : Fin m → Fin W) (O : Fin m × Fin W → Tag × Tag × Key) i := (O (i, x i)).1
  have replaced x k : ((randomOracle _ _).pr fun O => (O (k, x k)).2.2 = (Eve (pk x O) (O (k, x k)).2.1).run O) ≤
      ((unif Tag).ex fun ct => (randomOracle _ _).pr fun O => (k, x k) ∈ (Eve (pk x O) ct).asked O) + 1 / Fintype.card Key := by
    let put (O : Fin m × Fin W → Tag × Tag × Key) (u : Tag × Key) z := if z = (k, x k) then ((O z).1, u) else O z
    have part : IsPart (fun O => (O (k, x k)).2) put :=
      ⟨by simp [put], fun _ => funext (by grind), fun _ _ _ => funext (by grind)⟩
    have same O u : pk x (put O u) = pk x O := funext (by grind)
    rw [pr_resample part, ex_pr_comm (unif Tag), ← (randomOracle (Fin m × Fin W) (Tag × Tag × Key)).ex_const (1 / _),
      ← Law.ex_add]
    refine Law.ex_mono _ fun O => ?_
    rw [pr_unif_prod, add_comm]
    refine Law.ex_le_add_pr _ (one_div_nonneg.2 (Nat.cast_nonneg _)) (fun _ => Law.pr_le_one ..) fun ct unseen => ?_
    have unchanged u : (Eve (pk x O) ct).run (put O u) = (Eve (pk x O) ct).run O := QueryAlg.run_congr (by grind)
    simp only [part.get_set, same, unchanged, pr_unif_eq, le_rfl]
  calc (merkle m W Tag Key).success Eve
      ≤ (unif _).ex fun k => (unif _).ex fun x =>
          (randomOracle _ _).pr fun O => (O (k, x k)).2.2 = (Eve (pk x O) (O (k, x k)).2.1).run O := by
        rw [success, pr_session, Law.ex_comm]
        refine Law.ex_mono _ fun k => Law.ex_mono _ fun x => Law.pr_mono _ fun O wins => ?_
        rcases onlySolution_of_mem (P := fun z => (O (k, z)).1 = (O (k, x k)).1) rfl with bob | ⟨bob, -⟩
        · simpa [bob] using wins
        · simp [bob] at wins
    _ ≤ (unif _).ex fun k => (unif _).ex fun x => ((unif Tag).ex fun ct =>
          (randomOracle _ _).pr fun O => (k, x k) ∈ (Eve (pk x O) ct).asked O) + 1 / Fintype.card Key :=
        Law.ex_mono _ fun k => Law.ex_mono _ fun x => replaced x k
    _ ≤ _ := by
        simp only [Law.ex_add, Law.ex_const, Law.ex_comm _ (unif Tag)]
        refine add_le_add (Law.ex_le_const _ fun ct => ?_) le_rfl
        rw [ex_unif (Fin m), Fintype.card_fin]
        exact div_le_div_of_nonneg_right (merkle_puzzles_solved fun pk => bounded pk ct) m.cast_nonneg

theorem merkle_puzzles : MerklePuzzles := by
  intro bits κ W large
  have W0 : (0 : ℝ) < W := lt_of_lt_of_le (by positivity) large
  have enough : (2 : ℝ) ^ (bits + 1) / W ≤ puzzleCount bits W := Nat.le_ceil _
  have m0 : (0 : ℝ) < puzzleCount bits W := lt_of_lt_of_le (by positivity) enough
  have few : puzzleCount bits W ≤ W := by
    refine Nat.ceil_le.2 ((div_le_iff₀ W0).2 ?_)
    rw [← add_halves (bits + 1), rpow_add two_pos]
    gcongr ?_ * ?_
  have : NeZero W := ⟨(Nat.cast_pos.1 W0).ne'⟩
  have : NeZero (puzzleCount bits W) := ⟨(Nat.cast_pos.1 m0).ne'⟩
  obtain ⟨E, good⟩ := (merkle (puzzleCount bits W) W (BitString (tagLength W)) (BitString κ)).exists_on_bitStrings
    (b := puzzleCount bits W * tagLength W) (l := tagLength W) (by simp [pow_mul']) (by simp)
  refine ⟨E, good.queries (merkle_queries few), good.nonAdaptive (merkle_nonAdaptive few),
    good.security fun T Eve _ bounded => (merkle_success bounded).trans (add_le_add ?_ le_rfl),
    good.failure.trans_le (merkle_failure.trans ?_)⟩
  · rw [rpow_add two_pos, rpow_one, div_le_iff₀ W0] at enough
    rw [div_div, div_le_div_iff₀ (mul_pos W0 m0) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left enough (T.cast_nonneg (α := ℝ))]
  · rw [card_bitString, tagLength, Nat.cast_pow, Nat.cast_ofNat, pow_add, div_le_iff₀ (by positivity)]
    linarith [le_pow_natCeil_logb one_lt_two W, Nat.cast_le (α := ℝ).2 few]

/-- With `W` tags, Merkle's puzzles force `W² / 8` queries. So the hypothesis of `QuadraticSecurityNeedsLinearKey` is met for every
`W ≥ 3`, by a public key within a logarithmic factor of the bound. -/
theorem exists_quadratic_security {κ W : ℕ} (hκ : 7 ≤ κ) (three : 3 ≤ W) :
    ∃ (b l : ℕ) (E : KEM (BitString b) (BitString l) (BitString κ)),
      b = W * tagLength W ∧ E.QueriesAtMost W ∧ ¬E.Breakable ⌊(1 / 8 : ℝ) * W ^ 2⌋₊ (E.agreement - 1 / 2) := by
  have pos : 0 < W := by omega
  have budget : 1 ≤ ⌊(1 / 8 : ℝ) * W ^ 2⌋₊ :=
    Nat.le_floor (by push_cast; nlinarith [show (3 : ℝ) ≤ W by exact_mod_cast three])
  have power : (2 : ℝ) ^ logb 2 W = W := rpow_logb two_pos (by norm_num) (by positivity)
  obtain ⟨E, queries, -, secure, correct⟩ := merkle_puzzles (logb 2 W + logb 2 W - 1) κ W (by simp [power])
  have count : puzzleCount (logb 2 W + logb 2 W - 1) W = W := by
    rw [puzzleCount, sub_add_cancel, rpow_add two_pos, power, mul_div_cancel_right₀ _ (by positivity), Nat.ceil_natCast]
  refine ⟨_, _, E, by rw [count], queries, fun ⟨Eve, bounded, wins⟩ => ?_⟩
  have few : ⌊(1 / 8 : ℝ) * W ^ 2⌋₊ / (2 : ℝ) ^ (logb 2 W + logb 2 W - 1) ≤ 1 / 4 := by
    rw [rpow_sub_one two_ne_zero, rpow_add two_pos, power, div_le_iff₀ (by positivity)]
    exact (Nat.floor_le (by positivity)).trans_eq (by ring)
  rw [KEM.failure] at correct
  linarith [secure _ Eve budget bounded, inv_card_bitString_le hκ]

theorem key_size_at_128_bits : KeySizeAt128Bits := by
  unfold KeySizeAt128Bits
  intro W merkle
  unfold merkle
  have large : (2 : ℝ) ^ (129 / 2 : ℝ) ≤ W := Nat.le_ceil _
  have small : (W : ℝ) < 2 ^ (129 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  clear_value W
  have range : (W : ℝ) ∈ Set.Icc (2608 * 10 ^ 16 : ℝ) (2609 * 10 ^ 16) :=
    ⟨le_trans (by numerical) large, small.le.trans (by numerical)⟩
  refine ⟨fun κ => ?_, ?_, fun b κ CT E hW secure correct hκ => ?_⟩
  · obtain ⟨E, queries, -, secure, correct⟩ := merkle_puzzles 128 κ W (by norm_num; exact large)
    exact ⟨E, queries, secure, correct⟩
  · have few : puzzleCount 128 W ≤ 262 * 10 ^ 17 := Nat.ceil_le.2 (by push_cast; numerical [range])
    have many : 260 * 10 ^ 17 < puzzleCount 128 W := Nat.lt_ceil.2 (by push_cast; numerical [range])
    have short : tagLength W ≤ 65 + 8 := Nat.add_le_add_right (Nat.ceil_le.2 (by push_cast; numerical [range])) 8
    have long : 65 + 8 ≤ tagLength W := Nat.add_le_add_right (Nat.lt_ceil.2 (by push_cast; numerical [range])) 8
    exact ⟨le_trans (by norm_num) (Nat.mul_le_mul many.le long), (Nat.mul_le_mul few short).trans (by norm_num)⟩
  · exact Nat.cast_le (α := ℝ).1 (le_trans (by push_cast; numerical [range])
      (public_key_is_long b κ W 128 CT E (range.2.trans (by numerical)) hW secure correct hκ))

end MerkleKeySize
