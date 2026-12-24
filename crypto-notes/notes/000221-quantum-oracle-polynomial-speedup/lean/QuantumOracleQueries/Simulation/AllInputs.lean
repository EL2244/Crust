import QuantumOracleQueries.Statements.PartII
import Shared.LinearAlgebra.Logb
import Shared.Probability.Basic

/-!
# A short input cannot point to anything very rare

If an algorithm fails on far fewer than one oracle in `2 ^ S` for each input of `S` bits, then a typical oracle is not an
exception for any input. For such an oracle it does not matter who chooses the input.
-/

noncomputable section
namespace QuantumOracleQueries

/-- **The union bound** over all inputs. -/
theorem pr_exists_input_le {Ω In : Type} [Fintype In] {μ : Law Ω} {fails : In → Ω → Prop} {γ : ℝ} (S : ℕ) (c : ℝ)
    (inputs : Fintype.card In = 2 ^ S) (hγ : 0 < γ) (rare : ∀ a, μ.pr (fails a) ≤ c / 2 ^ (S + ⌈Real.logb 2 (c / γ)⌉₊)) :
    μ.pr (fun H => ∃ a, fails a H) ≤ γ := by
  refine (μ.pr_exists_le_card_mul_const rare).trans ?_
  rw [inputs, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity),
    div_le_iff₀ (by positivity), ← div_le_iff₀' hγ]
  exact Real.le_pow_natCeil_logb one_lt_two _

/-- If two payoffs are close for every choice `z`, except on a few oracles, then they are close however `z` is chosen. -/
theorem abs_payoff_sub_le {Ω Z : Type} {μ : Law Ω} (choose : Ω → Law Z) {f g : Ω → Z → ℝ} {ε γ : ℝ} (hε : 0 ≤ ε)
    (bounded : ∀ H z, |f H z - g H z| ≤ 1) (rare : μ.pr (fun H => ∃ z, ε < |f H z - g H z|) ≤ γ) :
    |(μ.ex fun H => (choose H).ex (f H)) - μ.ex fun H => (choose H).ex (g H)| ≤ ε + γ :=
  calc _ ≤ μ.ex fun H => |(choose H).ex (f H) - (choose H).ex (g H)| := μ.abs_ex_sub_le fun _ => le_rfl
    _ ≤ ε + μ.pr fun H => ∃ z, ε < |f H z - g H z| :=
        μ.ex_le_add_pr hε (fun H => Law.abs_ex_sub_le_const _ (bounded H))
          fun _ typical => Law.abs_ex_sub_le_const _ fun z => not_lt.1 fun far => typical ⟨z, far⟩
    _ ≤ ε + γ := add_le_add le_rfl rare

/-- **Corollary 6.2.** -/
theorem simulation_matches_success : SimulationMatchesSuccess := by
  intro n m S game A B ε γ hε simulates
  have complement (μ : Law Bool) : μ.mass false = 1 - μ.mass true := by
    rw [← μ.sum_mass, Fintype.sum_bool, add_sub_cancel_left]
  refine abs_payoff_sub_le game (f := fun H z => (A z.1 H).mass z.2) (g := fun H z => (B z.1 H).mass z.2) hε
    (fun _ _ => close_one _ _ _) (simulates.trans' (Law.pr_mono _ ?_))
  rintro H ⟨⟨a, _ | _⟩, far⟩
  · exact ⟨a, by rwa [complement, complement, sub_sub_sub_cancel_left, abs_sub_comm] at far⟩
  · exact ⟨a, far⟩

end QuantumOracleQueries
