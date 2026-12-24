import BlockCiphers.SchemeSecurity.Background.Translation.SumsOfArithmeticCircuits
import BlockCiphers.Standard.Translation.Foundations
import Foundations.Bits.Renaming
import Foundations.Circuit.Select
import Foundations.Prob.Isolation
import Mod2Mod3.ShortKeys.Occam
import ThreeXors.Pads.FewerFactors.RepeatedCoversAndFibers

/-! # Counting consistent keys is hard (Lemma 12.8)

A circuit that sums branching programs over all keys can find a key that is consistent with given examples, and by Occam's
razor such a key predicts well. So if prediction is hard, then there is no such circuit.

The paper determines the key bit by bit. Here we sum the consistent keys that satisfy some affine equations. If the equations
isolate one key, then the sum is that key, and we can check whether it is consistent. -/

noncomputable section
namespace Mod2Mod3
open Pke Finset Function
open BlockCiphers.Standard (hasCirc_iff)

variable {Ω X Coins : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Finite Coins] [Nonempty Coins] {n p l T Z : ℕ}

/-- The sum of the strings k that pass a test and satisfy some affine equations. The bit `zeroSet equations k` says whether k
satisfies them. -/
def sumOfSolutions {ι : Type} [Fintype ι] (test : V n → F2) (equations : ι → Option (Idx (V n)) → F2) : V n :=
  fun j => ∑ k, test k * (zeroSet equations k * k j)

theorem sumOfSolutions_passes {ι : Type} [Fintype ι] {test : V n → F2} {equations : ι → Option (Idx (V n)) → F2}
    (isolated : #((univ.filter fun k => test k = 1).filter fun k => zeroSet equations k = 1) = 1) :
    test (sumOfSolutions test equations) = 1 := by
  obtain ⟨k, only⟩ := card_eq_one.1 isolated
  have sum : sumOfSolutions test equations = k := funext fun j =>
    ((F2.sum_smul_eq univ test fun k => zeroSet equations k * k j).trans
      (F2.sum_smul_eq _ (zeroSet equations) fun k : V n => k j)).trans (by rw [only, sum_singleton])
  have solution := mem_singleton_self k
  rw [← only, mem_filter, mem_filter] at solution
  rw [sum, solution.1.2]

/-- Circuits for sums find witnesses. By the lemma of Valiant and Vazirani (Fact 12.7), one short list of systems of
equations isolates a witness for every instance that has one. -/
theorem exists_witness_finder [Faithful X] [Fintype X] {test : X × V n → F2} (two : 2 ≤ T) (short : n ≤ T) (small : len X ≤ T)
    (Z_pos : 0 < Z) (program : HasProg test T)
    (sums : ∀ M : X × V n → F2, HasProg M (4 * T) → HasCirc (fun y => ∑ k, M (y, k)) Z) :
    ∃ find : X → V n, HasCirc find (T ^ 18 * Z) ∧ ∀ y k, test (y, k) = 1 → test (y, find y) = 1 := by
  classical
  obtain ⟨Ξ, _, _, equations, isolates⟩ := exists_isolation_unique (V n)
  let guess (ξ : Ξ) (y : X) : V n := sumOfSolutions (fun k => test (y, k)) (equations ξ)
  have cheap (ξ) : HasCirc (guess ξ) (n * Z) := by
    have satisfies : HasProg (fun z : X × V n => zeroSet (equations ξ) z.2) (n + 1) :=
      (HasProg.prod_const univ fun i _ => ((IsAffine.const 1).add (IsAffine.affForm (equations ξ i)
        (z := fun z : X × V n => bits z.2) (IsProj.isAffine (by fun_prop)))).hasProg).mono (by simp)
    refine (HasCirc.pi_const (s := Z) fun j => ?_).mono (by simp)
    exact sums _ ((program.mul (satisfies.mul (IsAffine.hasProg (f := fun z : X × V n => z.2 j) (by fun_prop)))).mono (by omega))
  have often (y : {y // ∃ k, test (y, k) = 1}) :
      1 / ((8 * (n + 1) : ℕ) : ℝ) ≤ (Pke.unif Ξ).pr fun ξ => test (y, guess ξ y) = 1 := by
    obtain ⟨k, witness⟩ := y.2
    refine le_trans (by simp) ((isolates (univ.filter fun k => test (y, k) = 1) ⟨k, by simpa using witness⟩).trans ?_)
    exact Pke.Law.pr_mono _ fun ξ => sumOfSolutions_passes (test := fun k => test (y, k))
  obtain ⟨list, covers⟩ := LocalGenerators.exists_cover_many (ι := Fin (2 * (8 * (n + 1)) * (1 + len X + 1))) (t := 1)
    (by omega) often ((Fintype.card_subtype_le _).trans card_le_two_pow_len) (Fintype.card_fin _).ge
  -- Output the first guess that passes the test.
  obtain ⟨find, size, first⟩ := exists_hasCirc_first (fun i => (cheap (list i)).share program.hasCirc) fun i => cheap (list i)
  refine ⟨find, size.mono ?_, fun y k witness => ?_⟩
  · simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    monomial_bound two
  · obtain ⟨served, one, passes⟩ := covers ⟨y, k, witness⟩
    obtain ⟨i, rfl⟩ := card_eq_one.1 one
    obtain ⟨j, good, least⟩ := wellFounded_lt.has_min {i | test (y, guess (list i) y) = 1} ⟨i, passes i (mem_singleton_self i)⟩
    rwa [first y j good fun i earlier passes => least i passes earlier]

/-- `SumsEasy` says here that every polynomial of degree and size D can be summed over n bits by a circuit of size Z. A small
branching program is such a polynomial. -/
theorem hasCirc_sum_of_program [AddCommGroup X] [LinearBits X] {D : ℕ} (easy : Notions.SumsEasy n D (· ≤ D) Z)
    {M : X × V n → F2} (program : HasProg M T) (degree : T ≤ D) (size : len X + (T + 1) ^ 2 * (len X + n + 3) + 1 ≤ D) :
    HasCirc (fun y => ∑ k, M (y, k)) Z := by
  obtain ⟨write, free⟩ := exists_isRenaming X
  have polynomial := (program.comp_affine (f := fun z : V (len X) × V n => (write.symm z.1, z.2))
    ((free.proj_symm.comp IsProj.id.fst).prodMk IsProj.id.snd).isAffine).hasArith.mono le_rfl degree
  refine ((Kdm.hasCirc_sum_of_sumsEasy easy polynomial fun _ le => le.trans (by simpa using size)).comp_proj free.proj).congr
    fun y => by simp

/-- **Lemma 12.8.** Let F have a branching program of size T and keys of n bits. If F is hard to predict, then it is hard to
sum polynomials over n bits, even if their degree and size are polynomial in T. -/
theorem sums_are_hard {F : V n → V p → F2} {key : Ω → V n} {input : Ω → Coins → V p} (two : 2 ≤ T) (short : n ≤ T)
    (narrow : p ≤ T) (l_pos : 0 < l) (mild : l ≤ T) (Z_pos : 0 < Z) (program : HasProg (uncurry F) T)
    (hard : MildlyUnpredictable (fun ω => F (key ω)) input (T ^ 200 * Z) (1 / l)) :
    ¬Notions.SumsEasy n (T ^ 200) (· ≤ T ^ 200) Z := by
  classical
  intro easy
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * l * (n + 4 * l) := ⟨_, rfl⟩
  have few : M ≤ T ^ 7 := by rw [hM]; monomial_bound two
  let isConsistent (z : (Fin M → V p × F2) × V n) : F2 := if (fun i => F z.2 (z.1 i).1) = fun i => (z.1 i).2 then 1 else 0
  have tests : HasProg isConsistent (T ^ 10) := by
    refine (HasProg.eqTest_progs (S := T) (T := 1)
      (.pi fun i => hasProgs_F2.2 (program.comp_affine (f := fun z : (Fin M → V p × F2) × V n => (z.2, (z.1 i).1)) (by fun_prop)))
      (IsAffine.hasProgs (by fun_prop))).mono ?_
    simp only [len_fun, len_F2, Fintype.card_fin]
    monomial_bound two
  have small : len (Fin M → V p × F2) ≤ T ^ 10 := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
    monomial_bound two
  obtain ⟨find, cheap, finds⟩ := exists_witness_finder (by monomial_bound two) (by monomial_bound two) small Z_pos tests
    fun _ summand => hasCirc_sum_of_program easy summand (by monomial_bound two) (by monomial_bound two)
  have predictor : HasCirc (fun z : (Fin M → V p × F2) × V p => F (find z.1) z.2) (T ^ 200 * Z) := by
    refine (HasCirc.comp₂ (φ := F) program.hasCirc (cheap.comp_proj IsProj.id.fst) (IsProj.id.snd.hasCirc (s := 0))).mono ?_
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
    monomial_bound two
  have errs := hard (Fin M) (by rw [Fintype.card_fin]; monomial_bound two) _ (hasCirc_iff.1 predictor)
  have consistent (k) (x : Fin M → V p) : (fun i => F (find (examplesAt (F k) x)) (x i)) = fun i => F k (x i) := by
    by_contra differ
    exact zero_ne_one ((ite_eq_right differ).symm.trans (finds (examplesAt (F k) x) k (ite_eq_left rfl)))
  subst hM
  replace errs := errs.trans (_root_.Law.ex_le_const _ fun ω =>
    error_of_consistent (input ω) (by omega) fun x => congrFun (consistent (key ω) x))
  have pos : (0 : ℝ) < l := Nat.cast_pos.2 l_pos
  rw [div_le_div_iff₀ pos (Nat.cast_pos.2 (by omega))] at errs
  push_cast at errs
  linarith

end Mod2Mod3
