import Shared.Cryptography.Indist
import Shared.Cryptography.OneWay.ListDecoding

/-!
# The Goldreich–Levin theorem

If it is hard to find `x` from `y`, then the inner product of `x` with a public uniform vector looks uniform. The general
form asks for hardness only on an event `good`, which the attacker need not be able to recognize. It concludes that on this
event the inner product may be replaced by a fresh bit.

Throughout, `1 / M` is the accuracy of the reduction.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

/-- The size of the decoder for `n` hidden bits, a predictor of size `s` and the accuracy `1 / M`. -/
def glSize (n s M : ℕ) : ℕ := n * ((n * M ^ 2 + 1) * (s + 1) + (n * M ^ 2 + 3) ^ 3)

/-- The advantage that remains if `n` hidden bits can be found with probability `ε`. -/
def glError (n M : ℕ) (ε : ℝ) : ℝ := 1 / M + 2 * (n * M ^ 2 + 1) * ε

variable {Ω Y ι : Type} [Bits Y] [Fintype ι] [DecidableEq ι] {s M : ℕ} {ε : ℝ}

omit [DecidableEq ι] in
theorem abs_agreement_sub_le (P : (ι → F2) → F2) (x : ι → F2) : |agreement P x - 1 / 2| ≤ 1 / 2 := by
  have h0 : 0 ≤ agreement P x := Law.pr_nonneg _ _
  have h1 : agreement P x ≤ 1 := Law.pr_le_one _ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

section Good
variable {μ : Law Ω} {y : Ω → Y} {x : Ω → ι → F2} {good : Ω → Prop} (hM : 0 < M)
  (hard : ∀ A : Y → ι → F2, HasCirc A (glSize (Fintype.card ι) s M) → (μ.pr fun ω => good ω ∧ A (y ω) = x ω) ≤ ε)
include hM hard

/-- It is rare that a small circuit is correlated with the inner products of the hidden string. -/
theorem pr_correlated_le {P : Y × (ι → F2) → F2} (hP : HasCirc P s) :
    (μ.pr fun ω => good ω ∧ 1 / M ≤ |agreement (fun r => P (y ω, r)) (x ω) - 1 / 2|) ≤
      4 * (Fintype.card ι * M ^ 2 + 1) * ε := by
  classical
  obtain ⟨ν, lower, upper⟩ : ∃ ν, Fintype.card ι * M ^ 2 ≤ 2 * 2 ^ ν ∧ 2 ^ ν ≤ Fintype.card ι * M ^ 2 + 1 :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le.trans_eq (pow_succ' 2 _), Nat.pow_log_le_add_one 2 _⟩
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have enough : (Fintype.card ι : ℝ) ≤ 2 * (1 / M) ^ 2 * 2 ^ ν := by
    rw [show (2 * (1 / M) ^ 2 * 2 ^ ν : ℝ) = 2 * 2 ^ ν / M ^ 2 by field_simp, le_div_iff₀ (by positivity)]
    exact_mod_cast lower
  let Advice := ((ι → F2) × (Fin ν → ι → F2)) × F2 × (Fin ν → F2)
  let A (a : Advice) (v : Y) : ι → F2 := glDecode (fun r => P (v, r)) a.1 a.2
  have small (a : Advice) : HasCirc (A a) (glSize (Fintype.card ι) s M) :=
    HasCirc.pi_const fun i => hasCirc_majority_of (m := Fintype.card ι * M ^ 2 + 1)
      (fun c : Fin ν → F2 => (hP.comp_proj (f := fun v => (v, affinePoint c a.1 + Pi.single i 1)) (by fun_prop)).op (· + ·)
        ((IsProj.const (affinePoint c a.2)).hasCirc (s := 0))) (by simpa using upper)
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans (hard _ (small 0))
  have average : (μ.ex fun ω => (unif Advice).pr fun a => good ω ∧ A a (y ω) = x ω) ≤ ε :=
    (Law.ex_comm _ _ _).trans_le ((unif Advice).ex_le_const fun a => hard _ (small a))
  have finds (ω : Ω) : (if good ω ∧ 1 / M ≤ |agreement (fun r => P (y ω, r)) (x ω) - 1 / 2| then 1 / (4 * 2 ^ ν) else 0) ≤
      (unif Advice).pr fun a => good ω ∧ A a (y ω) = x ω := by
    split_ifs with h
    · exact (le_pr_glDecode (by positivity) h.2 enough).trans (Law.pr_mono _ fun a ha => ⟨h.1, ha⟩)
    · exact Law.pr_nonneg _ _
  have bound := (μ.ex_mono finds).trans average
  rw [Law.ex_ite, mul_zero, add_zero, mul_one_div, div_le_iff₀' (by positivity)] at bound
  exact bound.trans (by gcongr; exact_mod_cast upper)

variable [DecidablePred good]

theorem ex_abs_agreement_le {P : Y × (ι → F2) → F2} (hP : HasCirc P s) :
    (μ.ex fun ω => if good ω then |agreement (fun r => P (y ω, r)) (x ω) - 1 / 2| else 0) ≤
      glError (Fintype.card ι) M ε := by
  classical
  have pos : (0 : ℝ) ≤ 1 / M := by positivity
  calc _ ≤ μ.ex fun ω =>
        1 / M + 1 / 2 * if good ω ∧ 1 / M ≤ |agreement (fun r => P (y ω, r)) (x ω) - 1 / 2| then 1 else 0 := by
        refine μ.ex_mono fun ω => ?_
        have := abs_agreement_sub_le (fun r => P (y ω, r)) (x ω)
        split_ifs with g h
        · linarith
        · linarith [not_le.1 fun le => h ⟨g, le⟩]
        all_goals linarith
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, glError]
        linarith [pr_correlated_le hM hard hP]

/-- On the event `good`, the inner product may be replaced by a fresh bit. -/
theorem indist_dotProduct_on :
    (μ.bind fun ω => law fun r : ι → F2 => ((y ω, r), r ⬝ᵥ x ω)) ≈[s, glError (Fintype.card ι) M ε]
      μ.bind fun ω => (unif (ι → F2)).bind fun r => law fun u : F2 => ((y ω, r), if good ω then u else r ⬝ᵥ x ω) := by
  intro D hD
  let gap (b : F2) (ω : Ω) : ℝ := if good ω then |agreement (fun r => D ((y ω, r), b)) (x ω) - 1 / 2| else 0
  have small (b : F2) : μ.ex (gap b) ≤ glError (Fintype.card ι) M ε :=
    ex_abs_agreement_le hM hard (P := fun p => D (p, b)) (hD.comp_proj (by fun_prop))
  refine (μ.abs_ex_sub_le (e := fun ω => (gap 0 ω + gap 1 ω) / 2) fun ω => ?_).trans
    (by rw [Law.ex_div_const, Law.ex_add]; linarith [small 0, small 1])
  change |((unif (ι → F2)).pr fun r => D ((y ω, r), r ⬝ᵥ x ω) = 1) -
    (unif (ι → F2)).ex fun r => (unif F2).pr fun u => D ((y ω, r), if good ω then u else r ⬝ᵥ x ω) = 1| ≤ _
  by_cases g : good ω
  · have point (d : F2 → F2) (b : F2) : (if d b = 1 then 1 else 0) - ((unif F2).pr fun u => d u = 1) =
        ((if d 1 = b then 1 else 0) - if d 0 = b then 1 else 0) / 2 := by
      rw [Law.pr_eq, ex_unif_F2]
      rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one (d 0) with e0 | e0 <;>
        rcases F2.eq_zero_or_one (d 1) with e1 | e1 <;> norm_num [e0, e1]
    simp only [gap, ite_eq_left g]
    rw [Law.pr_eq, ← Law.ex_sub, Law.ex_congr _ fun r => point (fun b => D ((y ω, r), b)) (r ⬝ᵥ x ω), Law.ex_div_const,
      Law.ex_sub, ← Law.pr_eq, ← Law.pr_eq, abs_div, abs_two, add_comm, abs_sub_comm (agreement (fun r => D (_, 0)) _)]
    exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) zero_le_two
  · simp [gap, g, Law.pr_eq]

end Good

variable {μ : Law (Y × (ι → F2))}

/-- **Goldreich–Levin.** A random inner product of an unpredictable string is pseudorandom. -/
theorem Unpredictable.innerProduct (h : Unpredictable μ (glSize (Fintype.card ι) s M) ε) (hM : 0 < M) :
    PseudorandomGiven (μ.bind fun p => law fun r : ι → F2 => ((p.1, r), r ⬝ᵥ p.2)) s (glError (Fintype.card ι) M ε) :=
  indist_dotProduct_on (good := fun _ => True) (y := Prod.fst) (x := Prod.snd) hM fun A hA => by simpa using h A hA

/-- No small circuit predicts a random inner product of an unpredictable string. -/
theorem Unpredictable.ex_agreement_le (h : Unpredictable μ (glSize (Fintype.card ι) s M) ε) (hM : 0 < M)
    {P : Y × (ι → F2) → F2} (hP : HasCirc P s) :
    |(μ.ex fun p => agreement (fun r => P (p.1, r)) p.2) - 1 / 2| ≤ glError (Fintype.card ι) M ε := by
  have := ex_abs_agreement_le (μ := μ) (good := fun _ => True) (y := Prod.fst) (x := Prod.snd) hM
    (fun A hA => by simpa using h A hA) hP
  rw [← μ.ex_const (1 / 2)]
  exact (μ.abs_ex_sub_le fun p => le_rfl).trans this

/-- The theorem as a reduction: a predictor with advantage `2 / M` gives a circuit that finds the hidden string. -/
theorem exists_finder_of_predictor (hM : 0 < M) {P : Y × (ι → F2) → F2} (hP : HasCirc P s)
    (predicts : 1 / 2 + 2 / M ≤ μ.ex fun p => agreement (fun r => P (p.1, r)) p.2) :
    ∃ A : Y → ι → F2, HasCirc A (glSize (Fintype.card ι) s M) ∧
      1 / (3 * M * (Fintype.card ι * M ^ 2 + 1)) < μ.pr fun p => A p.1 = p.2 := by
  by_contra! none
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have le := (le_abs_self _).trans (Unpredictable.ex_agreement_le none hM hP)
  rw [show glError (Fintype.card ι) M (1 / (3 * M * (Fintype.card ι * M ^ 2 + 1))) = 5 / 6 * (2 / M) by
    unfold glError; field_simp; ring] at le
  linarith [show (0 : ℝ) < 2 / M by positivity]

end Cryptography
