import GoldreichFromLpn.Definitions
import Shared.Cryptography.Noise.Rates
import Shared.Probability.Birthday
import Shared.Probability.Coupling

/-! # Single samples

Each of the three distributions of `m` samples consists of independent copies of one sample. -/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Function

variable {ι κ : Type} {n m k : ℕ} {η η' : ℝ}

/-- A tuple and its label. -/
abbrev Sample (n k : ℕ) : Type := (Fin k → Fin n) × F2

/-- A list of samples, as its tuples and its labels. -/
def unzip (w : Fin m → Sample n k) : Samples n m k := (fun i => (w i).1, fun i => (w i).2)

variable [NeZero n]

/-! ## Tuples of distinct positions -/

/-- A uniform tuple of distinct positions below `n`. -/
def distinct (ι : Type) [Finite ι] (n : ℕ) [NeZero n] : Law (ι → Fin n) := (unif (ι → Fin n)).cond Injective

section
variable [Fintype ι] [Fintype κ] (le : Fintype.card ι ≤ n)
include le

omit [NeZero n] in
theorem exists_injective_tuple : ∃ I : ι → Fin n, Injective I :=
  (Embedding.nonempty_of_card_le (β := Fin n) (by simpa using le)).elim fun I => ⟨I, I.injective⟩

theorem mem_support_distinct {I : ι → Fin n} : I ∈ (distinct ι n).support ↔ Injective I := by
  simp [distinct, Law.mem_support_cond (pr_unif_pos (exists_injective_tuple le))]

theorem mass_distinct {I : ι → Fin n} (inj : Injective I) :
    (distinct ι n).mass I = 1 / n.descFactorial (Fintype.card ι) := by
  classical
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [distinct, Law.mass_cond (pr_unif_pos (exists_injective_tuple le)), ite_eq_left inj, pr_unif_injective, mass_unif]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- Some of the entries of a uniform tuple of distinct positions form such a tuple again. -/
theorem distinct_map_comp {σ : κ → ι} (inj : Injective σ) : ((distinct ι n).map fun I j => I (σ j)) = distinct κ n := by
  obtain ⟨I, hI⟩ := exists_injective_tuple le
  rw [distinct, distinct, ← law_perm_comp hI, ← law_perm_comp (hI.comp inj)]
  rfl

/-- Each single entry is uniform. -/
theorem pr_distinct_apply (i : ι) (v : Fin n) : (distinct ι n).pr (· i = v) = 1 / n := by
  obtain ⟨I, hI⟩ := exists_injective_tuple le
  rw [distinct, ← law_perm_comp hI, pr_law]
  simpa using pr_eq_of_unif (law_perm_apply (I i)) v

theorem pr_distinct_apply_pos (i : ι) (v : Fin n) : 0 < (distinct ι n).pr (· i = v) := by
  rw [pr_distinct_apply le]
  exact one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos n))

end

theorem distinctTuples_eq : distinctTuples n m k = (distinct (Fin k) n).iid (Fin m) := rfl

/-! ## The three kinds of samples -/

/-- The paper's `𝓛_{x,η}`. -/
def lpnSample (k : ℕ) (η : ℝ) (x : Str n) : Law (Sample n k) :=
  (distinct (Fin k) n).bind fun I => (bernoulliBit η).map fun e => (I, ∑ j, x (I j) + e)

/-- The paper's `𝓖_{P,x}`. -/
def goldreichSample (P : Str k → F2) (x : Str n) : Law (Sample n k) :=
  (distinct (Fin k) n).map fun a => (a, P fun j => x (a j))

/-- The paper's `𝓤_k`. -/
def uniformSample (n k : ℕ) [NeZero n] : Law (Sample n k) := (distinct (Fin k) n).prod (unif F2)

theorem lpnSamples_eq (x : Str n) : lpnSamples k m η x = ((lpnSample k η x).iid (Fin m)).map unzip := by
  simp only [lpnSample, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

theorem goldreichSamples_eq (P : Str k → F2) (x : Str n) :
    goldreichSamples P m x = ((goldreichSample P x).iid (Fin m)).map unzip := by
  simp only [goldreichSample, Law.iid, Law.pi_map]
  rfl

theorem uniformSamples_eq : uniformSamples n m k = ((uniformSample n k).iid (Fin m)).map unzip := by
  rw [uniformSamples, unif_fun, uniformSample, Law.iid, Law.iid, Law.pi_prod]
  rfl

/-- Uniform samples are sparse LPN samples with the noise rate 1/2, for any key. -/
theorem lpnSamples_half (x : Str n) : lpnSamples k m (1 / 2) x = uniformSamples n m k := by
  rw [lpnSamples, bernoulli_half]
  exact Law.bind_congr _ fun G => law_comp (law_add_left (localFunction (parity k) G x)) (Prod.mk G)

theorem pr_lpnSample_apply (le : k ≤ n) (x : Str n) (j : Fin k) (v : Fin n) :
    (lpnSample k η x).pr (·.1 j = v) = 1 / n := by
  have tuple : (lpnSample k η x).map Prod.fst = distinct (Fin k) n := by simp [lpnSample]
  rw [← pr_distinct_apply (ι := Fin k) (by simpa using le) j v, ← tuple, Law.pr_map]

/-- Asking for a sample with a given position leaves its noise bit independent. -/
theorem lpnSample_cond (le : k ≤ n) (x : Str n) (j : Fin k) (v : Fin n) : (lpnSample k η x).cond (·.1 j = v) =
    ((distinct (Fin k) n).cond (· j = v)).bind fun I => (bernoulliBit η).map fun e => (I, ∑ j, x (I j) + e) := by
  have independent := Law.prod_cond (pr_distinct_apply_pos (ι := Fin k) (by simpa using le) j v)
    (ν := bernoulliBit η) (G := fun _ => True) (by simp)
  simp only [and_true, Law.cond_true] at independent
  exact (Law.cond_map ((distinct (Fin k) n).prod (bernoulliBit η)) (fun p => (p.1, ∑ j, x (p.1 j) + p.2))
    (·.1 j = v)).trans (congrArg (Law.map · fun p : Sample n k => (p.1, ∑ j, x (p.1 j) + p.2)) independent)

/-- A small change of the noise rate changes the samples only a little. -/
theorem close_lpnSamples (le : η ≤ η') (x : Str n) :
    Close (m * (η' - η)) (lpnSamples k m η' x) (lpnSamples k m η x) := by
  have noise := Noise.close_bernoulli (Fin m) η' η
  rw [Fintype.card_fin, abs_of_nonneg (sub_nonneg.2 le)] at noise
  exact .bind _ fun _ => noise.map _

end GoldreichFromLpn
