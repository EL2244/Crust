import Shared.Probability.Basic

/-!
# The hybrid argument

A test that tells a list of honest entries from a list of uniform ones also notices the change of a single entry. The honest
entries may share a secret, so the other honest entries cannot be fixed in advance. They are taken from a given honest list.
-/

noncomputable section
namespace NumberPartitioning
variable {ι α Ω : Type} [Fintype ι] [DecidableEq ι]

/-- The list with `v` at the place `j`, the entries of `given` at the places `T`, and those of `rest` elsewhere. -/
def splice (j : ι) (T : Finset ι) (rest given : ι → α) (v : α) : ι → α :=
  Function.update (T.piecewise given rest) j v

/-- If `F` tells entries drawn from `μ s`, for a secret `s` drawn from `σ`, from entries drawn from `ν`, then it notices the
change at one place. -/
theorem exists_hybrid (σ : Law Ω) (μ : Ω → Law α) (ν : Law α) (F : (ι → α) → ℝ) {δ : ℝ}
    (gap : Fintype.card ι * δ < |(σ.ex fun s => ((μ s).iid ι).ex F) - (ν.iid ι).ex F|) :
    ∃ j T rest, δ < |σ.ex fun s => ((μ s).iid ι).ex fun given =>
      ((μ s).ex fun v => F (splice j T rest given v)) - ν.ex fun v => F (splice j T rest given v)| := by
  contrapose! gap with small
  -- In the hybrid for `T`, the entries at the places `T` are honest.
  let hybrid (T : Finset ι) (s : Ω) (i : ι) : Law α := if i ∈ T then μ s else ν
  have at_place (T : Finset ι) (j : ι) (s : Ω) (ρ : Law α) : (Law.pi (Function.update (hybrid T s) j ρ)).ex F =
      (ν.iid ι).ex fun rest => ((μ s).iid ι).ex fun given => ρ.ex fun v => F (splice j T rest given v) := by
    have mixed : hybrid T s = fun i => ν.bind fun y => (μ s).map fun x => if i ∈ T then x else y :=
      funext fun i => by by_cases h : i ∈ T <;> simp [hybrid, h]
    rw [Law.pi_update, mixed, Law.pi_bind]
    simp only [Law.pi_map]
    rfl
  suffices all : ∀ T, |(σ.ex fun s => (Law.pi (hybrid T s)).ex F) - (ν.iid ι).ex F| ≤ T.card * δ by
    simpa [hybrid] using all Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [hybrid]
  | insert j T new ih =>
    have after (s : Ω) : hybrid (insert j T) s = Function.update (hybrid T s) j (μ s) :=
      funext fun i => by by_cases h : i = j <;> simp [hybrid, h]
    have before (s : Ω) : hybrid T s = Function.update (hybrid T s) j ν :=
      (Function.update_eq_self_iff.2 (ite_eq_right new).symm).symm
    have step : |(σ.ex fun s => (Law.pi (hybrid (insert j T) s)).ex F) - σ.ex fun s => (Law.pi (hybrid T s)).ex F| ≤ δ := by
      have change (s : Ω) := congrArg₂ (fun ρ ρ' => (Law.pi ρ).ex F - (Law.pi ρ').ex F) (after s) (before s)
      simp only [at_place] at change
      rw [← Law.ex_sub, Law.ex_congr _ change]
      simp only [← Law.ex_sub]
      rw [Law.ex_comm]
      exact Law.abs_ex_le_const _ (small j T)
    rw [Finset.card_insert_of_notMem new, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add step ih)

/-- If the honest entries are independent, all the others can be fixed. -/
theorem exists_hybrid_of_independent (μ ν : Law α) (F : (ι → α) → ℝ) {δ : ℝ}
    (gap : Fintype.card ι * δ < |(μ.iid ι).ex F - (ν.iid ι).ex F|) :
    ∃ j rest, δ < |(μ.ex fun v => F (Function.update rest j v)) - ν.ex fun v => F (Function.update rest j v)| := by
  obtain ⟨j, T, rest, large⟩ := exists_hybrid (Law.pure ()) (fun _ => μ) ν F gap
  contrapose! large with small
  exact Law.abs_ex_le_const (μ.iid ι) fun given => small j _

end NumberPartitioning
