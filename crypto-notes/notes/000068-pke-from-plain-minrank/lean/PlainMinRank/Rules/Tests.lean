import PlainMinRank.Rules.Tactics
import Shared.Probability.Basic

/-!
# Indistinguishability under affine reductions

A *test* first applies an affine map of its choice, at no cost, and then runs an attacker from a fixed class. The advantage of
the best test is a distance between laws, and affine maps do not increase it. The lemmas of the paper are proved as
inequalities for this distance, with an arbitrary class of attackers. That is why they hold for classical and quantum circuits
of every size at once.
-/

noncomputable section
namespace PlainMinRank
open Complexity

/-- A class of attackers. An attacker is the function that gives its probability of accepting a string. -/
structure Tests where
  attackers : Set ((ℕ → F2) → ℝ)
  nonempty : attackers.Nonempty
  bounded : ∀ D ∈ attackers, ∀ x, 0 ≤ D x ∧ D x ≤ 1

namespace Tests
variable {Ω A V W : Type} [AddCommGroup A] [AddCommGroup V] [AddCommGroup W]

/-- No attacker of the class `𝒟`, run on an affine image of the sample, has advantage above `ε`. -/
def Near (𝒟 : Tests) (ε : ℝ) (μ ν : Law V) : Prop :=
  ∀ D ∈ 𝒟.attackers, ∀ a : V → ℕ → F2, Affine a → |(μ.ex fun x => D (a x)) - ν.ex fun x => D (a x)| ≤ ε

namespace Near
variable {𝒟 : Tests} {ε ε' : ℝ} {μ ν ρ : Law V}

theorem nonneg (h : 𝒟.Near ε μ ν) : 0 ≤ ε :=
  let ⟨D, hD⟩ := 𝒟.nonempty
  (abs_nonneg _).trans (h D hD _ (.const 0))

theorem of_eq (hε : 0 ≤ ε) (h : μ = ν) : 𝒟.Near ε μ ν := fun _ _ _ _ => by simpa [h] using hε

theorem symm (h : 𝒟.Near ε μ ν) : 𝒟.Near ε ν μ := fun D hD a ha => (abs_sub_comm _ _).trans_le (h D hD a ha)

theorem mono (h : 𝒟.Near ε μ ν) (le : ε ≤ ε') : 𝒟.Near ε' μ ν := fun D hD a ha => (h D hD a ha).trans le

theorem congr {μ' ν' : Law V} (h : 𝒟.Near ε μ ν) (hμ : μ = μ') (hν : ν = ν') : 𝒟.Near ε μ' ν' := hμ ▸ hν ▸ h

/-- The rule (Hybrid). -/
theorem trans (h : 𝒟.Near ε μ ν) (h' : 𝒟.Near ε' ν ρ) : 𝒟.Near (ε + ε') μ ρ := fun D hD a ha =>
  (abs_sub_le _ _ _).trans (add_le_add (h D hD a ha) (h' D hD a ha))

/-- The rule (Post-processing), without coins. -/
theorem map (h : 𝒟.Near ε μ ν) (f : V → W) (hf : Affine f := by affine) : 𝒟.Near ε (μ.map f) (ν.map f) :=
  fun D hD _ ha => h D hD _ (hf.map ha)

/-- Coins can be fixed. -/
theorem bind (coins : Law Ω) {μ ν : Ω → Law V} (h : ∀ ω ∈ coins.support, 𝒟.Near ε (μ ω) (ν ω)) :
    𝒟.Near ε (coins.bind μ) (coins.bind ν) := fun D hD a ha => by
  rw [Law.ex_bind, Law.ex_bind, ← Law.ex_sub]
  exact (coins.abs_ex_le _).trans (coins.ex_le_const_support fun ω hω => h ω hω D hD a ha)

/-- The rule (Post-processing). -/
theorem process (h : 𝒟.Near ε μ ν) (coins : Law Ω) (f : Ω → V → W) (hf : ∀ ω, Affine (f ω) := by affine) :
    𝒟.Near ε (coins.bind fun ω => μ.map (f ω)) (coins.bind fun ω => ν.map (f ω)) :=
  bind coins fun ω _ => h.map _ (hf ω)

/-- The same, with the coins drawn after the sample. -/
theorem process' (h : 𝒟.Near ε μ ν) (coins : Law Ω) (f : V → Ω → W) (hf : ∀ ω, Affine fun x => f x ω := by affine) :
    𝒟.Near ε (μ.bind fun x => coins.map (f x)) (ν.bind fun x => coins.map (f x)) :=
  (h.process coins _ hf).congr (Law.bind_comm _ _ _) (Law.bind_comm _ _ _)

/-- Random variables that almost always agree. -/
theorem of_agree {P : Law Ω} {X Y : Ω → V} (h : (P.pr fun ω => X ω ≠ Y ω) ≤ ε) : 𝒟.Near ε (P.map X) (P.map Y) :=
  fun D hD a _ => by
    rw [Law.ex_map, Law.ex_map, ← Law.ex_sub]
    refine ((P.abs_ex_le _).trans (P.ex_mono fun ω => ?_)).trans h
    split_ifs with ne
    · have := 𝒟.bounded D hD (a (X ω))
      have := 𝒟.bounded D hD (a (Y ω))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp [not_not.1 ne]

/-- Independent samples can be replaced one at a time. -/
theorem pi {ι : Type} [Fintype ι] {μ ν : ι → Law V} (h : ∀ i, 𝒟.Near ε (μ i) (ν i)) :
    𝒟.Near (Fintype.card ι * ε) (Law.pi μ) (Law.pi ν) := by
  classical
  suffices ∀ S : Finset ι, 𝒟.Near (S.card * ε) (Law.pi μ) (Law.pi fun i => if i ∈ S then ν i else μ i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact of_eq (by simp) (by simp)
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul]
    have step := (h i).process (Law.pi fun i => if i ∈ S then ν i else μ i) (fun x => Function.update x i) fun x =>
      .pi fun j => by simp only [Function.update_apply]; affine
    rw [← Law.pi_update, ← Law.pi_update] at step
    refine ih.trans (step.congr ?_ ?_) <;> congr 1 <;> funext j <;> by_cases e : j = i <;> simp [e, hi]

end Near
end Tests
end PlainMinRank
