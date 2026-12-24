import SumOfPermutations.Simulator.Solution

/-! # The weights exist and are unique (Lemma 9.1) -/

noncomputable section
namespace SumOfPermutations.Table.Valid
variable {Γ : Graph} {T : Table Γ}

/-- **Lemma 9.1.** -/
theorem existsUnique_weights (hT : T.Valid) (sparse : T.θ ≤ 1 / 128) : ∃! w : (Γ.V → ℝ) × (Γ.Z → ℝ), T.Weights w.1 w.2 := by
  obtain rfl | nonempty := T.eq_empty_or_nonempty
  · refine ⟨(fun _ => 1, fun _ => 1), ?_, fun w hw => Prod.ext (hw.eq_one rfl).1 (hw.eq_one rfl).2⟩
    constructor <;> simp [θ, used, demand, Graph.conv]
  have large : 128 ≤ Γ.L := by
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast nonempty.card_pos
    linarith [(div_le_iff₀ Γ.L_pos).1 sparse]
  obtain ⟨l, nodup, rfl⟩ : ∃ l, l.Nodup ∧ Sim.table l = T := ⟨T.toList, T.nodup_toList, by ext; simp⟩
  have hl : Sim.Sparse l := ⟨nodup, hT, sparse, large⟩
  obtain ⟨s, hs, -⟩ := Poly.existsUnique_solves hl.load_rule
  exact ⟨(_, _), hl.weights_of_solves hs, fun w hw => Prod.ext (hl.eq_of_weights hs hw).1 (hl.eq_of_weights hs hw).2⟩

theorem weights (hT : T.Valid) (sparse : T.θ ≤ 1 / 128) : T.Weights T.α T.h :=
  Classical.epsilon_spec (hT.existsUnique_weights sparse).exists

end SumOfPermutations.Table.Valid
