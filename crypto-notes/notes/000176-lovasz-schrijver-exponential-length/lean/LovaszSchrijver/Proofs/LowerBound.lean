import LovaszSchrijver.Statements
import LovaszSchrijver.NodeTheorem
import LovaszSchrijver.Proofs.Formula
import LovaszSchrijver.Proofs.ToNodes
import LovaszSchrijver.Proofs.Simulations

/-!
# The lower bound for lifted Tseitin formulas

A short refutation would give a short sequence of nodes that ends in one that fails everywhere, and there is no such
sequence. The matching upper bound comes from resolution.
-/

namespace LSLowerBound
open ProofSystems

/-- LS_bc is the strongest of the three systems. -/
theorem NeedsMoreLines.of_branchAndCut {W : Type} [DecidableEq W] {Φ : CNF W} {s : ℕ}
    (h : ∀ lines, BranchAndCut.Refutation Φ lines → s < lines.length) : NeedsMoreLines Φ s where
  ls _ refutation := by simpa using h _ (.ofPlus refutation.plus)
  plus _ refutation := by simpa using h _ (.ofPlus refutation)
  branchAndCut := h

theorem NeedsMoreLines.mono {W : Type} [DecidableEq W] {Φ : CNF W} {r s : ℕ} (h : NeedsMoreLines Φ s) (le : r ≤ s) :
    NeedsMoreLines Φ r :=
  .of_branchAndCut fun lines refutation => le.trans_lt (h.branchAndCut lines refutation)

/-- The bound holds however the lifted formula is written, provided that each variable belongs to the row or to the
column, and that each clause is false only where one fixed vertex is violated. -/
theorem Setting.needsMoreLines {V E W : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq W] {G : Multigraph V E}
    {d t : ℕ} {h : ℝ} (setting : Setting G d h t) {charge : V → ZMod 2} {point : Row E t → Column E t → W → Bool}
    (split : SplitsVariables point) {Φ : CNF W}
    (leaves : ∀ C ∈ Φ, ∃ u, ∀ x y, ¬C.Holds (point x y) → Violates G charge u x y) :
    NeedsMoreLines Φ (4 ^ Fintype.card E) := by
  refine .of_branchAndCut fun lines refutation => ?_
  by_contra! short
  obtain ⟨nodes, derivation, few, g, hg, fails⟩ := split.refutation leaves refutation short
  obtain ⟨x, y, holds⟩ := node_holds_somewhere setting charge derivation few g hg
  exact holds (fails x y)

theorem splitsVariables_assignment {E : Type} {t : ℕ} : SplitsVariables (assignment (E := E) (t := t))
  | .address e i => .inl ⟨fun x => (x e).1 i, fun _ _ => rfl⟩
  | .bit e => .inl ⟨fun x => (x e).2, fun _ _ => rfl⟩
  | .entry e a => .inr ⟨fun y => y e a, fun _ _ => rfl⟩

theorem lifted_tseitin_is_hard : LiftedTseitinIsHard := by
  intro V E _ _ _ G d h t setting charge odd
  have : Nonempty V := by
    by_contra empty
    simp [not_nonempty_iff.1 empty] at odd
  exact ⟨not_satisfiable_liftedTseitin odd,
    (setting.needsMoreLines splitsVariables_assignment fun _ => exists_vertex_of_mem_liftedTseitin).mono
      (Nat.pow_le_pow_left (by decide) _)⟩

/-- The variables of a refutation in LS can be renamed. -/
theorem refutation_rename {W V : Type} [DecidableEq W] [DecidableEq V] {e : W → V} (injective : e.Injective) {Φ : CNF W}
    {lines : List (MvPolynomial W ℝ)} (h : LovaszSchrijver.Refutation Φ lines) :
    LovaszSchrijver.Refutation (Φ.map (·.map (Prod.map e id))) (lines.map (MvPolynomial.rename e)) := by
  have lit (w : Literal W) :
      MvPolynomial.rename e (LovaszSchrijver.literal w) = LovaszSchrijver.literal (Prod.map e id w) := by
    obtain ⟨v, _ | _⟩ := w <;> simp [LovaszSchrijver.literal]
  refine ⟨h.1.map _ fun ps f rule => ⟨_, ?_, List.Subset.refl _⟩, List.mem_map.2 ⟨_, h.2, by simp⟩⟩
  cases rule with
  | @clause A hA =>
    have image : (A.map (Prod.map e id)).toFinset = A.toFinset.image (Prod.map e id) := by ext; simp
    have := LovaszSchrijver.Infers.clause (List.mem_map_of_mem (f := List.map (Prod.map e id)) hA)
    rw [image, Finset.sum_image (injective.prodMap Function.injective_id).injOn] at this
    simpa [lit] using this
  | bound w => exact lit w ▸ .bound _
  | sq_ge v => simpa using LovaszSchrijver.Infers.sq_ge (e v)
  | sq_le v => simpa using LovaszSchrijver.Infers.sq_le (e v)
  | combine terms nonneg =>
    simpa [map_list_sum, Function.comp_def] using LovaszSchrijver.Infers.combine
      (terms.map fun t => (t.1, MvPolynomial.rename e t.2)) (List.forall_mem_map.2 nonneg)
  | multiply w linear =>
    simpa [lit] using LovaszSchrijver.Infers.multiply (Prod.map e id w) ((MvPolynomial.totalDegree_rename_le e _).trans linear)

/-- Resolution can try all the assignments, and LS simulates resolution. -/
theorem exponential_length_suffices : ExponentialLengthSuffices := by
  refine ⟨4, fun V _ Φ vars inside unsatisfiable => ?_⟩
  have lift {α β : Type} (f : α → β) (l : List β) (h : ∀ b ∈ l, ∃ a, f a = b) : ∃ l' : List α, l'.map f = l := by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons b l ih =>
      obtain ⟨⟨a, rfl⟩, rest⟩ := List.forall_mem_cons.1 h
      obtain ⟨l', rfl⟩ := ih rest
      exact ⟨a :: l', rfl⟩
  obtain ⟨Φ, rfl⟩ := lift (List.map (Prod.map (Subtype.val : vars → V) id)) Φ fun C hC =>
    lift _ C fun w hw => ⟨(⟨w.1, inside C hC w hw⟩, w.2), rfl⟩
  replace unsatisfiable : ¬CNF.Satisfiable Φ := fun ⟨x, holds⟩ => unsatisfiable
    ⟨Function.extend Subtype.val x default, List.forall_mem_map.2 fun C hC => (holds C hC).elim fun w hw =>
      ⟨_, List.mem_map_of_mem hw.1, (Subtype.val_injective.extend_apply x default w.1).trans hw.2⟩⟩
  obtain ⟨R, resolution, short⟩ := Resolution.exists_refutation_length_lt unsatisfiable Finset.univ.nodup_toList (by simp)
  obtain ⟨lines, refutation, length⟩ := resolution.toLovaszSchrijver
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_coe] at short
  rw [Fintype.card_coe] at length
  have := vars.card.lt_two_pow_self
  refine ⟨_, refutation_rename Subtype.val_injective refutation, (List.length_map _).trans_le (length.trans ?_)⟩
  calc (8 * vars.card + 4) * R.length ≤ 8 * 2 ^ vars.card * (2 * 2 ^ vars.card) := Nat.mul_le_mul (by omega) short.le
    _ = 2 ^ (2 * vars.card + 4) := by ring
    _ ≤ _ := Nat.pow_le_pow_right Nat.two_pos (by omega)

end LSLowerBound
