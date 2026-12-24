import AverageThreeSum.Models.Circuits
import AverageThreeSum.Models.Programs

/-!
# A reduction that works in every model works for programs and for circuits

The paper describes its reductions as *procedures*, so as to treat time and size together. Here they are built in an
arbitrary `Model` of the companion note 000076, and this file provides a model for each `Cost`.

A model has to know its parameters at almost no cost, but computing the order of the solver's group may take time
`O(n)`. So a program computes it once, before anything else. A circuit has it built in.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Complexity Filter

section
attribute [local instance] Scale.polynomial

/-- A number that is computed in nearly linear time can serve as a parameter. -/
theorem Cost.exists_model_knowing (cost : Cost) {P T : ℕ → ℕ} {a : ℝ} (grows : Grows P a) (computed : WordRAM.Fast T P)
    (linear : Grows T 1) : ∃ _ : Model, Implements cost ∧ Param P := by
  cases cost with
  | size => exact ⟨circuits, circuits_implement, letI := circuits; (circuits_know grows).param⟩
  | time =>
    obtain ⟨K, lt⟩ := exists_nat_gt a
    have : NeZero K := ⟨(Nat.cast_pos.1 (grows.nonneg.trans_lt lt)).ne'⟩
    have power := scaleIsPower_carrying (grows.mono lt.le)
    let _ := scaleCarrying P K
    let _ := programs
    exact ⟨power.model, programs_implement power ((WordRAM.Fast.self.powConst K).addNat computed) linear,
      power.param_iff.2 (.of_eq (fun N => scale N - N ^ K) fun _ => Nat.add_sub_cancel_left ..)⟩

/-- The size `n = ⌊N ^ ι⌋` of the solver's instances, raised to `n₀` where it is smaller, is easy to compute. -/
private theorem exists_size {ι : ℚ} (pos : (0 : ℝ) < ι) (n₀ : ℕ) :
    ∃ n : ℕ → ℕ, (∀ N, n₀ ≤ n N) ∧ (∀ᶠ N : ℕ in atTop, n N = ⌊(N : ℝ) ^ (ι : ℝ)⌋₊) ∧ About n ι ∧
      (∀ _ : Model, Param n) ∧ ∃ T, Grows T 0 ∧ WordRAM.Fast T n := by
  obtain ⟨r, about, known, eq⟩ : ∃ r, About r ι ∧ (∀ _ : Model, Param r) ∧ ∀ N : ℕ, r N = ⌊(N : ℝ) ^ (ι : ℝ)⌋₊ :=
    ⟨_, about_floor_rpow pos, fun _ => param_floor_rpow pos, fun _ => rfl⟩
  have := about.grows
  have size : Grows (fun N => n₀ + (r N - n₀)) ι := .infer
  have param (model : Model) : Param fun N => n₀ + (r N - n₀) := have := known model; inferInstance
  obtain ⟨T, quick, computed⟩ := letI := programs; (KnownLength.limit ⟨(param programs).runs, size⟩).timed
  have length : WordRAM.Fast T Programs.Length.mk := (WordRAM.Fast.self.pair .self).same
  exact ⟨_, fun _ => Nat.le_add_right .., (about.exceeds (.const n₀) pos).mono fun N _ => by have := eq N; omega,
    about.of_le size fun _ => le_add_tsub, param, T, quick,
    computed.comp (length.pair (.unit (u := fun _ => ()))) fun _ => le_rfl⟩

end

theorem Cost.exists_model (cost : Cost) : ∃ (_ : Scale) (_ : Model), Implements cost :=
  letI := Scale.polynomial
  ⟨_, (cost.exists_model_knowing Grows.length .self Grows.length).imp fun _ => And.left⟩

/-- **To reduce `Q` to `R`,** we may work in a model that knows a size `n = N ^ ι` and the order `P n` of the solver's
group, and that can call the solver at this size. -/
theorem OrderBetween.reduces {k ρ ϑ x τ : ℝ} {P : ℕ → ℕ} {cost : Cost} {Q R : ℕ → Problem} (order : OrderBetween k ρ P)
    (ι : ℚ) (range : (ι : ℝ) ∈ Set.Ioo 0 1) (nonneg : 0 ≤ ρ ∧ 0 ≤ ϑ ∧ 0 ≤ x)
    (reduction : ∀ [Scale] [Model] [Implements cost] (good : Set ℕ) (n : ℕ → ℕ) [∀ N, NeZero (n N)] [Param n]
      [Param fun N => P (n N)], About n ι → Grows (fun N => P (n N)) (ι * ρ) →
      (∀ s > ι * ϑ, ∀ y > ι * x, SolverAt good (fun N => R (n N)) s y) → Reliably good cost Q τ) :
    Reduces cost Q τ R ϑ x ι := by
  let _ := Scale.polynomial
  obtain ⟨machine, C, prints⟩ := order.computed
  obtain ⟨n₀, prints⟩ := eventually_atTop.1 prints
  obtain ⟨n, large, eq, size, known, T, _, computed⟩ := exists_size range.1 (n₀ + 1)
  have elements := grows_comp order.upper nonneg.1 size.grows (size.tendsto range.1)
  have modulus := machine.fast (T := fun N => 1 + T N + C * n N) ((computed.mono (by omega)).cons .nil)
    (fun _ => by simp; omega) fun N => (prints _ (Nat.le_of_succ_le (large N))).mono (Nat.le_add_left ..)
  have := size.grows.mono range.2.le
  obtain ⟨model, _, _⟩ := cost.exists_model_knowing elements (modulus.headD (.const 0)) .infer
  have := known model
  have (N : ℕ) : NeZero (n N) := ⟨Nat.ne_zero_of_lt (large N)⟩
  intro A cheap
  obtain ⟨B, fast, correct⟩ := reduction _ n size elements fun _ slower _ weaker =>
    cheap.solverAt size.grows (size.tendsto range.1) nonneg.2 slower weaker
  refine ⟨B, fast, ?_⟩
  filter_upwards [correct, eq] with N correct eq
  rwa [← eq]

end AverageThreeSum
