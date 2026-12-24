import RandomWiring.Algorithms.Defs
import RandomWiring.Depth
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.XorLemma
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Duality.Minimax
import Shared.Probability.Part

/-!
# Shallow functions are predictable or pseudorandom

A predictor chooses one entry of a truth table and guesses it from all the others. By the minimax theorem, either one
random predictor is good for all functions of depth `e`, or one random function of depth `e` is slightly hard for all
predictors. In the second case the XOR lemma makes the sum of a few copies of it pseudorandom. This is the proof of
Lemma 8.4, and a natural property rules out the second case. We keep the random predictor of Corollary 8.5 and do not
sample a list from it.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Function

/-- A predictor of size `Z` (Definition 8.2): a point, and a test that does not read the entry at this point. -/
structure Predictor (μ Z : ℕ) where
  point : Str μ
  guess : (Str μ → F2) → F2
  small : HasCirc guess Z
  blind : DependsOn guess {point}ᶜ

/-- The predictor is wrong about the function `f`. -/
abbrev Predictor.Errs {μ Z : ℕ} (P : Predictor μ Z) (f : Str μ → F2) : Prop := P.guess f ≠ f P.point

/-- Some random predictor of size `Z` errs on each function of depth `e` with probability at most `ε`. -/
def Predictable (μ e Z : ℕ) (ε : ℝ) : Prop :=
  ∃ predictors : Law (Predictor μ Z), ∀ f, HasDepth e f → (predictors.pr fun P => P.Errs f) ≤ ε

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Ψ : Law (ι → F2))

/-- The task of a predictor: a random table with the entry at `p` erased, and that entry. -/
def missingEntry (p : ι) : Law ((ι → F2) × F2) := Ψ.map fun f => (update f p 0, f p)

/-- A table looks uniform if each entry looks uniform given the others. -/
theorem indist_unif_of_entries {Z : ℕ} {ε : ℝ} (entry : ∀ p, PseudorandomGiven (missingEntry Ψ p) Z ε) :
    Ψ ≈[Z, Fintype.card ι * ε] unif _ := by
  -- Replace the entries in a growing set `U` by uniform bits.
  let hybrid (U : Finset ι) := (unif (ι → F2)).bind fun u => Ψ.map fun f => U.piecewise u f
  have last : hybrid Finset.univ = unif _ := Law.ext' fun φ => by simp [hybrid]
  suffices chain : ∀ U : Finset ι, Ψ ≈[Z, U.card * ε] hybrid U from last ▸ chain Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simpa [hybrid] using Indist.refl (s := Z) Ψ
  | insert p U new ih =>
    let fill (u : ι → F2) (w : (ι → F2) × F2) (i : ι) : F2 := if i ∈ U then u i else if i = p then w.2 else w.1 i
    have step := Indist.bind (unif (ι → F2)) fun u => Indist.map_proj (entry p) (f := fill u) (by unfold fill; fun_prop)
    have before : hybrid U = (unif (ι → F2)).bind fun u => Ψ.map fun f => fill u (update f p 0, f p) := by
      refine Law.bind_congr _ fun u => Law.map_congr _ fun f => funext fun i => ?_
      by_cases here : i = p <;> simp [fill, Finset.piecewise, here]
    have after : hybrid (insert p U) =
        (unif (ι → F2)).bind fun u => Ψ.bind fun f => law fun b => fill u (update f p 0, b) := by
      refine (unif_bind_update (K := fun _ : ι => F2) p _).trans (Law.bind_congr _ fun u => ?_)
      refine (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun f => law_congr fun b => funext fun i => ?_)
      by_cases here : i = p <;> simp [fill, Finset.piecewise, here, new]
    rw [before] at ih
    rw [after, Finset.card_insert_of_notMem new, Nat.cast_succ, add_mul, one_mul]
    exact ih.trans step

/-- The sum of `N` independent copies of a random table. -/
def sumOfCopies (N : ℕ) : Law (ι → F2) := (Ψ.iid (Fin N)).map fun f => ∑ i, f i

/-- An entry of the sum is at least as hard to predict as the sum of the entries is from the separate copies. -/
theorem uncorrelated_sumOfCopies {N Z : ℕ} {ρ : ℝ} {p : ι}
    (hard : BitUncorrelated (xorOfCopies (missingEntry Ψ p) N) (Z + N * Fintype.card ι) ρ) :
    BitUncorrelated (missingEntry (sumOfCopies Ψ N) p) Z ρ := by
  intro C small
  have sum : HasCirc (fun f : Fin N → ι → F2 => ∑ i, f i) (N * Fintype.card ι) :=
    (HasCirc.sum (s := 0) Finset.univ fun i _ => (IsProj.apply i).hasCirc).mono (by simp)
  have erase (f : Fin N → ι → F2) : update (∑ i, f i) p 0 = ∑ i, update (f i) p 0 := by
    funext q
    by_cases here : q = p <;> simp [here, Finset.sum_apply]
  simpa [xorOfCopies, missingEntry, sumOfCopies, Law.iid, Law.pi_map, erase, Finset.sum_apply]
    using hard _ (small.comp sum)

/-- **Slightly unpredictable tables sum to a pseudorandom one.** -/
theorem pseudorandom_sumOfCopies {Q t : ℕ} (short : Fintype.card ι ≤ 2 ^ t) (two_le : 2 ≤ Q) (Q_le : Q ≤ 2 ^ t)
    (hard : ∀ p, Unpredictable (missingEntry Ψ p) ((2 ^ t) ^ 30) (1 - 1 / Q)) :
    sumOfCopies Ψ (Q * t) ≈[2 ^ t, 1 / (2 ^ t : ℕ)] unif _ := by
  have t_pos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have t_le : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
  have decay : (1 - 2 * (1 / Q : ℝ)) ^ (Q * t) ≤ 1 / ((2 ^ t : ℕ) : ℝ) ^ 2 :=
    have Q_pos : (0 : ℝ) < Q := by positivity
    calc (1 - 2 * (1 / Q : ℝ)) ^ (Q * t)
      _ ≤ Real.exp (-((Q * t : ℕ) * (2 * (1 / Q : ℝ)))) :=
        Real.one_sub_pow_le_exp_neg_mul (by rwa [mul_one_div, div_le_one Q_pos, Nat.ofNat_le_cast]) _
      _ = 1 / (Real.exp 1 ^ t) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg]
        push_cast
        field_simp
      _ ≤ 1 / ((2 ^ t : ℕ) : ℝ) ^ 2 := by grw [← Real.exp_one_gt_two, Nat.cast_pow, Nat.cast_ofNat]
  have large : 2 ≤ 2 ^ t := two_le.trans Q_le
  generalize 2 ^ t = Z at *
  have size : (Q * t * Z ^ 2) ^ 2 * (Z + Q * t * Fintype.card ι + 1) + ((Q * t * Z ^ 2) ^ 2 + 2) ^ 3 ≤ Z ^ 30 := by
    monomial_bound large
  have entry (p : ι) := (uncorrelated_sumOfCopies Ψ
    (((hard p).mono size le_rfl).xor (by positivity) (by positivity) (Q * t))).pseudorandomGiven
  refine (indist_unif_of_entries _ entry).mono le_rfl ?_
  have sampling : ((Q * t : ℕ) : ℝ) / (Q * t * Z ^ 2 : ℕ) = 1 / (Z : ℝ) ^ 2 := by
    push_cast
    field_simp
  calc (Fintype.card ι : ℝ) * (((1 - 2 * (1 / Q : ℝ)) ^ (Q * t) + (Q * t : ℕ) / (Q * t * Z ^ 2 : ℕ)) / 2)
    _ ≤ Fintype.card ι * (1 / (Z : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ Z * (1 / (Z : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 short) (by positivity)
    _ = 1 / Z := by field_simp

end

/-- Either the functions of depth `e` can be predicted, or some random function of slightly larger depth is
pseudorandom. -/
theorem predictable_or_pseudorandom {μ Q t k : ℕ} (e : ℕ) (μ_le : μ ≤ t) (two_le : 2 ≤ Q) (Q_le : Q ≤ 2 ^ t)
    (copies : Q * t ≤ 2 ^ k) : Predictable μ e ((2 ^ t) ^ 30) (1 / Q) ∨ PseudorandomFormulas μ (e + k) (2 ^ t) := by
  classical
  obtain ⟨Ψ, shallow, hard⟩ | ⟨predictors, -, good⟩ := minimax_on (Finset.univ.filter (HasDepth (X := Str μ) e))
    ⟨fun _ => 0, by simp [HasDepth.const]⟩ (fun _ : Predictor μ ((2 ^ t) ^ 30) => True)
    (fun f P => if P.guess f = f P.point then 1 else 0) (1 - 1 / Q)
  · refine .inr ⟨sumOfCopies Ψ (Q * t), fun ψ mem => ?_, pseudorandom_sumOfCopies Ψ ?_ two_le Q_le fun p A small => ?_⟩
    · simp only [sumOfCopies, Law.mem_support_map, Law.iid, Law.mem_support_pi] at mem
      obtain ⟨f, mem, rfl⟩ := mem
      have depth (i : Fin (Q * t)) : HasDepth e (f i) := by simpa using shallow (mem i)
      exact (HasDepth.sum Finset.univ (fun i _ => depth i) (by simpa using copies)).congr fun x => Finset.sum_apply ..
    · simpa using Nat.pow_le_pow_right Nat.two_pos μ_le
    · rw [missingEntry, Law.pr_map, Law.pr_eq]
      refine hard ⟨p, fun f => A (update f p 0), small.comp_proj (by fun_prop), fun f g same => ?_⟩ trivial
      exact congrArg A (funext fun q => by by_cases here : q = p <;> simp [here, same q])
  · refine .inl ⟨predictors, fun f depth => ?_⟩
    rw [Law.pr_not, Law.pr_eq]
    linarith [good f (by simp [depth])]

/-- A natural property tells every random function of its depth from a uniform one. -/
theorem NaturalProperty.not_pseudorandom {μ e Z : ℕ} (property : NaturalProperty μ e Z) (large : 3 ≤ Z) :
    ¬PseudorandomFormulas μ e Z := by
  obtain ⟨test, small, accepts, rejects⟩ := property
  rintro ⟨Ψ, shallow, pseudorandom⟩
  have never : (Ψ.pr fun f => test f = 1) = 0 :=
    Law.pr_eq_zero_iff.2 fun f mem => by simp [rejects f (shallow f mem)]
  have advantage : 1 / (Z : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  linarith [(abs_le.1 (pseudorandom test small)).1]

/-- **Corollary 8.5.** A natural property gives a predictor for functions of slightly smaller depth. -/
theorem NaturalProperty.predictable {μ e k Q : ℕ} (property : NaturalProperty μ (e + k) (2 ^ μ)) (three_le : 3 ≤ Q)
    (Q_le : Q ≤ 2 ^ μ) (copies : Q * μ ≤ 2 ^ k) : Predictable μ e ((2 ^ μ) ^ 30) (1 / Q) :=
  (predictable_or_pseudorandom e le_rfl (by omega) Q_le copies).resolve_right
    (property.not_pseudorandom (three_le.trans Q_le))

end RandomWiring
