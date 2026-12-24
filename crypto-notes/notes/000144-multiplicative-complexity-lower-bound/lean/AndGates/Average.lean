import AndGates.Average.Correlation
import AndGates.Average.Parameters
import AndGates.Circuits
import AndGates.Explicit
import AndGates.Statements

/-!
# Hardness on average (Section 5)

* `Gates`: the output of a circuit is a function of `2 t + 1` wires `ψ` of its early gates, if `t` gates are late.
* `Record`: the inputs that fit a blurred record are tiled by cells, on which `ψ` is affine with one linear part.
* `Tables`: the cells are arranged in tables, whose rows are grouped into blocks.
* `GoodPositions` and `Block`: no function of the column predicts the construction on a block.
* `Correlation`: almost all entries lie in blocks, which gives Theorem 5.3.

The three tools are in `SquareRoot`, `ListRecovery` and `Hash`, and the choice that gives 1.065 is in `Parameters`.
As in the paper, the comments write `ε` for `2^(-τ)`.
-/

namespace AndGates

open Average

/-- **Theorem 5.3.** -/
theorem correlation_bound : CorrelationBound := by
  intro q m χ e s γ τ A P adm g gates
  obtain ⟨join, function_join⟩ := P.exists_split
  -- There are `M = q - k` early gates and `t = A - M` late ones.
  obtain ⟨M, t, early, rfl⟩ : ∃ M t, M + (e * χ + s) = q ∧ A = M + t :=
    ⟨q - (e * χ + s), A - (q - (e * χ + s)), by have := adm.room; have := adm.gates; omega⟩
  have enough : (s + 1) * 2 ^ (M + (2 * t + 1) + xi χ s γ τ + τ) ≤ M.choose s * 2 ^ q := by
    have count := Nat.mul_le_mul_right (2 ^ q) adm.count
    have := adm.gates
    rw [mul_assoc, ← pow_add] at count
    convert count using 3 <;> omega
  obtain ⟨G, ψ, rest, output⟩ := exists_early_gates ((MC_le_iff.1 gates).comp_linear join.toLinearMap)
  -- Neither the circuit nor its negation agrees with the function much more often than not.
  have agreement (b : 𝔽₂) : ((unif _).ex fun w => bitSign (P.function w + g w)) * bitSign b ≤ 6 / 2 ^ τ := by
    rw [← Law.ex_mul_const, ← ex_unif_equiv join.toEquiv, ex_unif_pair]
    simpa [← output, function_join, bitSign_add, mul_assoc] using ex_agreement_le P adm G early ψ (rest · + b) enough
  exact abs_le'.2 ⟨by simpa using agreement 0, by simpa using agreement 1⟩

/-- The function of Theorem 5.1 is that of Construction 5.2, over fields that are built in polynomial time. -/
theorem construction_hard_on_average : ∃ (f : ∀ n, Vec n → 𝔽₂) (δ : ℝ), Explicit f ∧ 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (∃ (q m χ e : ℕ) (P : Construction q m χ e), n = q + 2 * m ∧ f n = P.function) ∧
      ∀ g : Vec n → 𝔽₂, MC g ≤ (1.065 * n : ℝ) → correlation (f n) g ≤ 2 ^ (-δ * n) := by
  obtain ⟨q, m, χ, e, δ, hq, hm, hχ, he, pos, parameters⟩ := exists_parameters
  obtain ⟨f, explicit, isConstruction⟩ := exists_explicit_construction hq hm hχ he
  refine ⟨f, δ, explicit, pos, parameters.mono ?_⟩
  rintro n ⟨length, odd_m, odd_χ, odd_e, large, s, γ, τ, adm, small⟩
  obtain ⟨P, eq⟩ := isConstruction n odd_m odd_χ odd_e large
  refine ⟨⟨_, _, _, _, P, length, eq⟩, fun g gates => ?_⟩
  have bound := correlation_bound _ _ _ _ _ _ _ _ P adm
  rw [← length, ← eq] at bound
  exact (bound g (Nat.le_floor gates)).trans small

/-- **Theorem 5.1.** -/
theorem hard_on_average : HardOnAverage :=
  let ⟨f, δ, explicit, pos, hard⟩ := construction_hard_on_average
  ⟨f, δ, explicit, pos, hard.mono fun _ h => h.2⟩

/-- **Remark 5.4.** -/
theorem correlation_example : CorrelationExample :=
  ⟨example_admissible, fun P g gates =>
    (correlation_bound _ _ _ _ _ _ _ _ P example_admissible g gates).trans_lt (by norm_num)⟩

end AndGates
