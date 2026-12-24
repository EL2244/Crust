import DecodingToLWE.Preliminaries.Reductions.Hardness
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Cube

/-! # The Goldreich–Levin algorithm

Suppose that a predictor knows the inner product ⟨z, x⟩, for a uniform z, noticeably better than by chance. Then x can be found.
Draw `d` vectors and guess their inner products with x. If the guess is right, we know ⟨z, x⟩ for every sum z of these vectors. A
prediction for z plus the j-th unit vector is then a vote on bit j of x. The sums are pairwise independent, so by Chebyshev's
inequality the majority is right.

The predictor is randomized, and every prediction is a new run of it. So it may be a quantum circuit (Section 13.3). -/

noncomputable section
namespace DecodingToLWE.GoldreichLevin
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "F₂" => ZMod 2
variable {N ι : Type} [Fintype N] [Fintype ι] {d : ℕ} {θ : ℝ}

/-! ## The algorithm -/

/-- The non-empty subsets of `d` things, as indicator vectors. -/
abbrev Subsets (d : ℕ) := {I : Fin d → F₂ // I ≠ 0}

def majority (v : ι → F₂) : F₂ := if 2 * ∑ i, (v i).val < #ι then 0 else 1

/-- The vote on bit `j`, given the guess `b` for the inner products with the rows of `Z`. -/
def election (P : (N → F₂) → Law F₂) (Z : Matrix (Fin d) N F₂) (b : Fin d → F₂) (j : N) : Law F₂ :=
  majority <$> pi fun I : Subsets d => (· + I.1 ⬝ᵥ b) <$> P (I.1 ᵥ* Z + Pi.single j 1)

/-- The algorithm, for the predictor `P`. -/
def learn (d : ℕ) (P : (N → F₂) → Law F₂) : Law (N → F₂) := do
  let Z ← unif (Matrix (Fin d) N F₂)
  let b ← unif (Fin d → F₂)
  pi fun j => election P Z b j

/-- The probability that `P` is right about ⟨z, x⟩, minus the probability that it is wrong. -/
def correlation (P : (N → F₂) → Law F₂) (x : N → F₂) : ℝ :=
  (unif (N → F₂)).ex fun z => (P z).ex fun b => bitSign (b + z ⬝ᵥ x)

/-! ## It works -/

theorem card_subsets : #(Subsets d) + 1 = 2 ^ d := by
  simp [Nat.sub_add_cancel Nat.one_le_two_pow]

theorem majority_eq {v : ι → F₂} {c : F₂} (h : 0 < ∑ i, bitSign (v i + c)) : majority v = c := by
  have sign (b : F₂) : bitSign b = 1 - 2 * (b.val : ℝ) := by
    rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) b with rfl | rfl
    · rw [bitSign_zero, ZMod.val_zero]; norm_num
    · rw [bitSign_one, show (1 : F₂).val = 1 from rfl]; norm_num
  have count : ∑ i, bitSign (v i + c) = (#ι - (2 * ∑ i, (v i).val : ℕ)) * bitSign c := by
    simp only [bitSign_add, ← Finset.sum_mul, sign (v _), Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
  rw [count] at h
  rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) c with rfl | rfl
  · rw [bitSign_zero] at h
    exact ite_eq_left ((Nat.cast_lt (α := ℝ)).1 (by linarith))
  · rw [bitSign_one] at h
    exact ite_eq_right (not_lt.2 ((Nat.cast_le (α := ℝ)).1 (by linarith)))

/-- Two different non-zero vectors modulo 2 are linearly independent. -/
theorem exists_dual {I I' : Subsets d} (ne : I ≠ I') : ∃ u, I.1 ⬝ᵥ u = 1 ∧ I'.1 ⬝ᵥ u = 0 := by
  obtain ⟨h, differ⟩ := Function.ne_iff.1 fun e => ne (Subtype.ext e)
  obtain ⟨k, member⟩ := Function.ne_iff.1 I.2
  obtain ⟨α, β, solves⟩ := (by decide : ∀ a a' b b' : F₂, a ≠ a' → b ≠ 0 → ∃ α β, a * α + b * β = 1 ∧ a' * α + b' * β = 0)
    _ _ _ (I'.1 k) differ member
  exact ⟨Pi.single h α + Pi.single k β, by simpa only [dotProduct_add, dotProduct_single] using solves⟩

/-- **Pairwise independence.** The sums of two different sets of uniform vectors are uniform and independent. -/
theorem ex_two_sums {I I' : Subsets d} (ne : I ≠ I') (φ : (N → F₂) → ℝ) :
    ((unif (Matrix (Fin d) N F₂)).ex fun Z => φ (I.1 ᵥ* Z) * φ (I'.1 ᵥ* Z)) = (unif _).ex φ * (unif _).ex φ := by
  obtain ⟨u, hu⟩ := exists_dual ne
  obtain ⟨u', hu'⟩ := exists_dual ne.symm
  refine (ex_unif_onto (fun Z : Matrix (Fin d) N F₂ => (I.1 ᵥ* Z, I'.1 ᵥ* Z))
    (fun _ _ => by simp only [vecMul_add, Prod.mk_add_mk]) (fun y => ?onto) fun y => φ y.1 * φ y.2).trans ?_
  case onto => exact ⟨vecMulVec u y.1 + vecMulVec u' y.2, by simp [vecMul_add, vecMul_vecMulVec, hu, hu']⟩
  simp only [ex_unif_pair, ex_const_mul, ex_mul_const]

theorem ex_one_sum (I : Subsets d) (φ : (N → F₂) → ℝ) :
    ((unif (Matrix (Fin d) N F₂)).ex fun Z => φ (I.1 ᵥ* Z)) = (unif _).ex φ := by
  obtain ⟨k, member⟩ := Function.ne_iff.1 I.2
  have one : I.1 k = 1 := (by decide : ∀ b : F₂, b ≠ 0 → b = 1) _ member
  exact ex_unif_onto (fun Z : Matrix (Fin d) N F₂ => I.1 ᵥ* Z) (fun _ _ => vecMul_add ..)
    (fun y => ⟨vecMulVec (Pi.single k 1) y, by simp [vecMul_vecMulVec, one]⟩) φ

/-- **Chebyshev's inequality.** If the vote on a uniform vector leans towards `c`, then the majority rarely goes the other way. -/
theorem majority_errs (vote : (N → F₂) → Law F₂) (c : F₂) (pos : 0 < #(Subsets d) * θ)
    (leans : θ ≤ (unif (N → F₂)).ex fun z => (vote z).ex fun b => bitSign (b + c)) :
    ((unif (Matrix (Fin d) N F₂) >>= fun Z => pi fun I : Subsets d => vote (I.1 ᵥ* Z)).pr fun v => ¬ majority v = c) ≤
      #(Subsets d) / (#(Subsets d) * θ) ^ 2 := by
  generalize hμ : (unif (Matrix (Fin d) N F₂) >>= fun Z => pi fun I : Subsets d => vote (I.1 ᵥ* Z)) = μ
  let φ (z : N → F₂) := (vote z).ex fun b => bitSign (b + c)
  have mean (I : Subsets d) : (μ.ex fun v => bitSign (v I + c)) = (unif _).ex φ := by
    rw [← hμ, ex_bind, ← ex_one_sum I]
    exact ex_congr fun Z => Law.ex_pi_apply (fun I : Subsets d => vote (I.1 ᵥ* Z)) I fun b => bitSign (b + c)
  have uncorrelated (I I' : Subsets d) (ne : I ≠ I') :
      (μ.ex fun v => bitSign (v I + c) * bitSign (v I' + c)) = (unif _).ex φ * (unif _).ex φ := by
    rw [← hμ, ex_bind, ← ex_two_sums ne]
    refine ex_congr fun Z => ?_
    simpa only [Finset.prod_pair ne] using
      Law.ex_pi_prod_finset (fun I : Subsets d => vote (I.1 ᵥ* Z)) {I, I'} fun _ b => bitSign (b + c)
  have variance : (μ.variance fun v => ∑ I, bitSign (v I + c)) ≤ #(Subsets d) := by
    rw [μ.variance_sum_of_uncorrelated _ (fun I v => bitSign (v I + c)) fun I _ I' _ ne => by
      rw [uncorrelated I I' ne, mean, mean]]
    refine (Finset.sum_le_sum fun I _ => μ.variance_le_ex_sq _).trans ?_
    simp only [bitSign_sq, ex_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, le_refl]
  have lead : #(Subsets d) * θ ≤ μ.ex fun v => ∑ I, bitSign (v I + c) := by
    simp only [ex_sum, mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left leans (Nat.cast_nonneg _)
  refine le_trans (pr_mono fun v wrong => ?_)
    ((μ.chebyshev_lower _ pos).trans (div_le_div_of_nonneg_right variance (sq_nonneg _)))
  exact (not_lt.1 fun right => wrong (majority_eq right)).trans (sub_nonneg.2 lead)

variable {P : (N → F₂) → Law F₂} {x : N → F₂}

/-- After a right guess, each bit is rarely wrong. -/
theorem election_errs (pos : 0 < #(Subsets d) * θ) (h : θ ≤ correlation P x) (j : N) :
    ((unif (Matrix (Fin d) N F₂)).ex fun Z => (election P Z (Z *ᵥ x) j).pr fun b => ¬ b = x j) ≤
      #(Subsets d) / (#(Subsets d) * θ) ^ 2 := by
  have := majority_errs (fun z => (· + z ⬝ᵥ x) <$> P (z + Pi.single j 1)) (x j) pos <| h.trans_eq <| by
    rw [correlation, ← ex_unif_add (Pi.single j 1 : N → F₂)]
    simp only [ex_map, add_dotProduct, single_dotProduct, one_mul, add_assoc]
  simpa only [election, pr_bind, pr_map, dotProduct_mulVec] using this

/-- **The Goldreich–Levin theorem.** The guess is right with probability 2 ^ (-d), and then all bits are right at least half
of the time. -/
theorem learn_succeeds (pos : 0 < θ) (many : 2 * #N < #(Subsets d) * θ ^ 2) (h : θ ≤ correlation P x) :
    1 ≤ 2 ^ (d + 1) * (learn d P).pr (· = x) := by
  have some : (0 : ℝ) < #(Subsets d) :=
    pos_of_mul_pos_left ((mul_nonneg zero_le_two (Nat.cast_nonneg _)).trans_lt many) (sq_nonneg θ)
  have rare : (#N : ℝ) * (#(Subsets d) / (#(Subsets d) * θ) ^ 2) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (mul_pos some pos) 2)]
    linarith [mul_lt_mul_of_pos_left many some]
  have guess (Z : Matrix (Fin d) N F₂) : 1 - ∑ j, (election P Z (Z *ᵥ x) j).pr (fun b => ¬ b = x j) ≤
      2 ^ d * (unif (Fin d → F₂)).ex fun b => (pi fun j => election P Z b j).pr (· = x) := by
    have guesses : (2 : ℝ) ^ d = #(Fin d → F₂) := by simp
    rw [guesses, ← sum_eq_card_mul_ex_unif]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => pr_nonneg _ _) (Finset.mem_univ (Z *ᵥ x)))
    rw [sub_le_comm, ← pr_not]
    exact (pr_mono fun _ => Function.ne_iff.1).trans ((Law.pr_exists_le _ _).trans_eq
      (Finset.sum_congr rfl fun j _ => Law.pr_pi_apply (election P Z (Z *ᵥ x)) j fun b => ¬ b = x j))
  have average := (unif (Matrix (Fin d) N F₂)).ex_mono guess
  have errors := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => election_errs (mul_pos some pos) h j
  rw [ex_sub, ex_const, ex_sum, ex_const_mul] at average
  rw [Finset.card_univ, nsmul_eq_mul] at errors
  simp only [learn, pr_bind, pow_succ]
  linarith

/-! ## Its cost -/

/-- The votes are counted modulo a number that exceeds theirs. -/
theorem majority_prog {L : ℕ} (big : (#ι + 1) ^ 2 + 2 ≤ L) : Fn (gates L) (majority (ι := ι)) (2 * #ι + 2) := by
  have := Gates.arith (L := L) (#ι + 1) (by omega) (by omega)
  have small : #ι + 1 ≤ L := Gates.le_of_sq (by omega)
  have read := Gates.fnMod (L := L) (bit (#ι + 1)) (by omega) small le_rfl
  have compare := Gates.fnMod (L := L) (fun a : ZMod (#ι + 1) => if 2 * a.val < #ι then (0 : F₂) else 1) small (by omega) le_rfl
  refine Fn.congr ((Prog.call compare (Fn.sum (s := Finset.univ) fun i : ι => Prog.call read (Fn.id.get (i := i)))).le
    (by cost)) fun v => ?_
  have few : ∑ i, (v i).val < #ι + 1 := Nat.lt_succ_of_le <|
    (Finset.sum_le_card_nsmul _ _ 1 fun i _ => Nat.le_of_lt_succ (v i).val_lt).trans (by simp)
  simp only [bit, ← Nat.cast_sum, ZMod.val_cast_of_lt few, majority]

theorem learn_prog {B : Prims} [Arith B F₂] {V : Type} [Layout V] {P : V → (N → F₂) → Law F₂} {T c : ℕ}
    (predict : Prog B (fun p : V × (N → F₂) => P p.1 p.2) T) (count : Fn B (majority (ι := Subsets d)) c) :
    Prog B (fun v => learn d (P v)) ((#N + 1) * (#(Subsets d) * (T + 10 * (d + 1) * (#N + 1)) + c + 4 * d + 1)) := by
  have each (j : N) : Prog B (fun p : V × Matrix (Fin d) N F₂ × (Fin d → F₂) => election (P p.1) p.2.1 p.2.2 j)
      (#(Subsets d) * (T + 10 * (d + 1) * (#N + 1)) + c) := by
    unfold election; wire [predict, count]; cost
  generalize #(Subsets d) * (T + 10 * (d + 1) * (#N + 1)) + c = e at each ⊢
  unfold learn; wire [each]; cost

end DecodingToLWE.GoldreichLevin
