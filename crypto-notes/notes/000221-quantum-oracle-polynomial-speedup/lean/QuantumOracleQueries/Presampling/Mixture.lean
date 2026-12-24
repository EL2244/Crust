import QuantumOracleQueries.Presampling.Pieces

/-!
# The mixture of bit-fixing sources

Given the advice, the real oracle is a uniform element of a random piece. The mixture draws the same piece, keeps only the
positions that it fixes, and fills in the others at random. So the two can be compared one piece at a time.
-/

noncomputable section
namespace QuantumOracleQueries

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Z] {B P : ℕ} {ζ : (X → Y) → Z}

/-- The advantage with which `A`, given the advice `z`, tells the real oracle from `source z`. -/
def presamplingAdvantage (ζ : (X → Y) → Z) (source : Z → Law (X → Y)) (A : Z → QuantumQueryAlgorithm X Y Bool) : ℝ :=
  |((unif (X → Y)).bind fun H => (A (ζ H)).run H).mass true -
    ((unif (X → Y)).bind fun H => (source (ζ H)).bind (A (ζ H)).run).mass true|

namespace Decomposition
variable (D : Decomposition B P ζ)

/-- The paper's `Y_z`. Draw an oracle with the advice `z`, keep the positions that its piece fixes, and draw the rest again. -/
def source (z : Z) : Law (X → Y) := ((unif (X → Y)).cond (ζ · = z)).bind fun H => fake ((D.label H).getD [])

theorem isBitFixingMixture (z : Z) : IsBitFixingMixture P (D.source z) := by
  refine ⟨((unif (X → Y)).cond (ζ · = z)).map fun H => (D.label H).getD [], fun ρ hρ => ?_, rfl⟩
  obtain ⟨H, -, rfl⟩ := Law.mem_support_map.1 hρ
  cases label : D.label H with
  | none => exact P.zero_le
  | some σ => exact (D.isPiece H σ label).short

/-- **It is enough to bound the advantage on each piece,** since a piece has the same probability in both experiments. -/
theorem advantage_le {A : Z → QuantumQueryAlgorithm X Y Bool} {δ : ℝ} (hδ : 0 ≤ δ)
    (each : ∀ z σ piece, IsPiece B P σ piece →
      |(((unif (X → Y)).cond piece).bind (A z).run).mass true - ((fake σ).bind (A z).run).mass true| ≤ δ) :
    presamplingAdvantage ζ D.source A ≤ δ + Fintype.card Z / 2 ^ B := by
  let piece (H : X → Y) := (unif (X → Y)).cond fun G => ζ G = ζ H ∧ D.label G = D.label H
  have real : ((unif (X → Y)).bind fun H => (A (ζ H)).run H).mass true =
      (unif (X → Y)).ex fun H => ((piece H).bind (A (ζ H)).run).mass true := by
    simpa only [Law.ex_map, Prod.mk.injEq, Law.mass_bind] using
      ((unif (X → Y)).ex_ex_cond (fun H => (ζ H, D.label H)) fun p H => ((A p.1).run H).mass true).symm
  have presampled : ((unif (X → Y)).bind fun H => (D.source (ζ H)).bind (A (ζ H)).run).mass true =
      (unif (X → Y)).ex fun H => ((fake ((D.label H).getD [])).bind (A (ζ H)).run).mass true :=
    (unif (X → Y)).ex_ex_cond ζ fun z H => ((fake ((D.label H).getD [])).bind (A z).run).mass true
  rw [presamplingAdvantage, real, presampled]
  refine (Law.abs_ex_sub_le _ fun _ => le_rfl).trans
    ((Law.ex_le_add_pr _ hδ (fun _ => close_one _ _ _) fun H covered => ?_).trans (add_le_add le_rfl D.leftover))
  obtain ⟨σ, label⟩ := Option.ne_none_iff_exists'.1 covered
  simpa only [piece, label, Option.getD_some, Law.mass] using each (ζ H) σ _ (D.isPiece H σ label)

end Decomposition
end QuantumOracleQueries
