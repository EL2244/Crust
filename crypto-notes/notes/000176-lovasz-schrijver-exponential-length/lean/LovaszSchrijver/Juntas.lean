import Shared.Probability.Uniform

/-!
# Conical juntas

A conical junta of degree `k` is a sum of nonnegative local pieces: functions on a cube, each of which depends on at most
`k` coordinates. Equivalently, it is a nonnegative combination of subcubes that fix at most `k` coordinates.
-/

noncomputable section

namespace LSLowerBound
open Finset
variable {ι : Type}

/-- A sum of nonnegative functions of at most `k` coordinates each. -/
inductive ConicalJunta (k : ℕ) : ((ι → Bool) → ℝ) → Prop
  | piece {f : (ι → Bool) → ℝ} (U : Finset ι) : #U ≤ k → DependsOn f U → (∀ σ, 0 ≤ f σ) → ConicalJunta k f
  | add {f g : (ι → Bool) → ℝ} : ConicalJunta k f → ConicalJunta k g → ConicalJunta k fun σ => f σ + g σ

/-- The sets of at most `k` coordinates. -/
def narrow (ι : Type) [Fintype ι] (k : ℕ) : Finset (Finset ι) := {U | #U ≤ k}

variable {k l : ℕ} {U U' : Finset ι} {f g J : (ι → Bool) → ℝ}

@[simp] theorem mem_narrow [Fintype ι] : U ∈ narrow ι k ↔ #U ≤ k := by simp [narrow]

theorem dependsOn_union [DecidableEq ι] (hf : DependsOn f U) (hg : DependsOn g U') (op : ℝ → ℝ → ℝ) :
    DependsOn (fun σ => op (f σ) (g σ)) ↑(U ∪ U') :=
  fun _ _ e => congrArg₂ op (hf.mono (by simp) e) (hg.mono (by simp) e)

namespace ConicalJunta

theorem const {c : ℝ} (hc : 0 ≤ c) : ConicalJunta k fun _ : ι → Bool => c :=
  piece ∅ (by simp) (fun _ _ _ => rfl) fun _ => hc

theorem nonneg (h : ConicalJunta k J) (σ : ι → Bool) : 0 ≤ J σ := by
  induction h with
  | piece _ _ _ h => exact h σ
  | add _ _ hf hg => exact add_nonneg hf hg

theorem mono (h : ConicalJunta k J) (hkl : k ≤ l) : ConicalJunta l J := by
  induction h with
  | piece U hU hf h => exact piece U (hU.trans hkl) hf h
  | add _ _ hf hg => exact hf.add hg

theorem const_mul (h : ConicalJunta k J) {c : ℝ} (hc : 0 ≤ c) : ConicalJunta k fun σ => c * J σ := by
  induction h with
  | piece U hU hf h => exact piece U hU (fun σ τ e => congrArg (c * ·) (hf e)) fun σ => mul_nonneg hc (h σ)
  | add _ _ hf hg => simpa only [mul_add] using hf.add hg

theorem sum {A : Type} (s : Finset A) {J : A → (ι → Bool) → ℝ} (h : ∀ a ∈ s, ConicalJunta k (J a)) :
    ConicalJunta k fun σ => ∑ a ∈ s, J a σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const le_rfl
  | insert a s ha ih =>
    simpa only [sum_insert ha] using (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-- The pieces can be collected so that there is one for each set of at most `k` coordinates. -/
theorem exists_pieces [Fintype ι] (h : ConicalJunta k J) : ∃ p : Finset ι → (ι → Bool) → ℝ,
    (∀ U, DependsOn (p U) U) ∧ (∀ U σ, 0 ≤ p U σ) ∧ ∀ σ, J σ = ∑ U ∈ narrow ι k, p U σ := by
  classical
  induction h with
  | @piece f U hU hf h =>
    refine ⟨fun U' σ => if U' = U then f σ else 0, fun U' σ τ e => ?_, fun U' σ => ?_, fun σ => by simp [hU]⟩
    · by_cases hU' : U' = U
      · simpa [hU'] using hf (hU' ▸ e)
      · simp [hU']
    · by_cases hU' : U' = U <;> simp [hU', h σ]
  | add _ _ hf hg =>
    obtain ⟨p, pd, p0, hp⟩ := hf
    obtain ⟨q, qd, q0, hq⟩ := hg
    exact ⟨fun U σ => p U σ + q U σ, fun U σ τ e => congrArg₂ (· + ·) (pd U e) (qd U e),
      fun U σ => add_nonneg (p0 U σ) (q0 U σ), fun σ => by simp only [sum_add_distrib, hp, hq]⟩

end ConicalJunta
end LSLowerBound
