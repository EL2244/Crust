import QuantumIdealCipher.SymbolicExecution
import QuantumIdealCipher.TestCircuits.PlacedOperators
import Shared.LinearAlgebra.Projections

/-! # Circuits that are only checked on some inputs

Our circuits are understood only on symbolic states that hold a proper database. A *guard* is a test circuit that
recognizes such states. We run it, note its verdict in an extra register, undo it, and run our circuit only if the
verdict was yes. The whole is then trivial on every symbolic input, and the theorem on symbolic execution applies. This
is the device that the paper uses with Procedure 13.1. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {C W V : Type} {n : ℕ}

/-- The identity may always be counted among the symmetries. -/
def Symmetries.withOne (G : Symmetries C W) : Symmetries C W := fun c c' τ => G c c' τ ∨ c' = c ∧ τ = 1

theorem Symmetries.Invariant.withOne {G : Symmetries C W} {C₀ : Set C} {ψ : Ket (C × (W → Word n))}
    (h : G.Invariant C₀ ψ) : G.withOne.Invariant C₀ ψ := by
  refine ⟨?_, h.support⟩
  rintro c c' τ (symmetry | ⟨rfl, rfl⟩) x
  · exact h.symmetric _ _ _ symmetry x
  · rfl

variable [Fintype W] [AddCommGroup V] [Module F2 V]

theorem Symmetries.alike_self (G : Symmetries C W) (K : Submodule F2 V) (s : C × (W → V)) : G.withOne.Alike K s s :=
  ⟨1, .inr ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- A test circuit, after which the control value gives a verdict on the input. -/
structure Guard (C W : Type) [Fintype W] [DecidableEq W] where
  circuit : TestCircuit C W
  verdict : C → Bool

namespace Guard
variable [DecidableEq W] (g : Guard C W)

/-- The verdict on a symbolic state. -/
def accepts (K : Submodule F2 V) (s : C × (W → V)) : Bool := g.verdict (g.circuit.run K s).1

/-- The guard with the opposite verdict. -/
def not : Guard C W := ⟨g.circuit, fun c => !g.verdict c⟩

/-! ## Noting the verdict, on symbolic states -/

/-- Adds a register with three values for notes. -/
def noted : Placement C W (Fin 3) Empty (C × Fin 3) W := ⟨.refl _, Equiv.sumEmpty W Empty⟩

/-- The state `s` with the note `a`. -/
abbrev withNote {A : Type} (s : C × (W → A)) (a : Fin 3) : (C × Fin 3) × (W → A) := ((s.1, a), s.2)

theorem run_noted (T : TestCircuit C W) (cond : Fin 3 → Bool) (K : Submodule F2 V) (s : C × (W → V)) (a : Fin 3) :
    (T.placeIf noted cond).run K (withNote s a) = withNote (if cond a then T.run K s else s) a := by
  have placed := T.run_placeIf noted cond K s (a, Empty.elim)
  rwa [Set.range_eq_empty, Submodule.span_empty, sup_bot_eq] at placed

/-- Applies `π` to the note if the verdict is yes. -/
def note (π : Equiv.Perm (Fin 3)) : Step (C × Fin 3) W :=
  .linear (.prodShear (.refl C) fun c => if g.verdict c then π else .refl _) fun _ => 1

variable [Fintype C]

/-- Runs the guard, applies `π` to the note if it accepts, and undoes it. -/
def mark (π : Equiv.Perm (Fin 3)) : TestCircuit (C × Fin 3) W :=
  g.circuit.place noted ++ [g.note π] ++ g.circuit.inv.place noted

theorem run_mark (π : Equiv.Perm (Fin 3)) (K : Submodule F2 V) (s : C × (W → V)) (a : Fin 3) :
    (g.mark π).run K (withNote s a) = withNote s (if g.accepts K s then π a else a) := by
  have middle (t : C × (W → V)) :
      TestCircuit.run [g.note π] K (withNote t a) = withNote t (if g.verdict t.1 then π a else a) :=
    Prod.ext (Prod.ext rfl (apply_ite (fun e : Equiv.Perm (Fin 3) => e a) _ _ _)) (act_one _)
  rw [mark, TestCircuit.run_append, TestCircuit.run_append, run_noted, ite_eq_left rfl, middle, run_noted, ite_eq_left rfl,
    TestCircuit.run_inv_run]
  rfl

theorem cost_mark (π : Equiv.Perm (Fin 3)) (kind : TestKind) : (g.mark π).cost kind ≤ 2 * g.circuit.cost kind := by
  simp only [mark, TestCircuit.cost_append, note, TestCircuit.cost_linear]
  linarith [g.circuit.cost_placeIf noted (fun _ => true) kind, g.circuit.inv.cost_placeIf noted (fun _ => true) kind,
    g.circuit.cost_inv kind]

theorem costs_mark {C₁ : Set C} (preserves : g.circuit.Preserves C₁) (π : Equiv.Perm (Fin 3)) :
    (g.mark π).Costs {c | c.1 ∈ C₁} {c | c.1 ∈ C₁} (2 * g.circuit.cost ·) := by
  have middle : TestCircuit.Costs [g.note π] {c | c.1 ∈ C₁} {c | c.1 ∈ C₁} _ :=
    TestCircuit.costs_singleton (fun _ => 0) (fun _ hc _ => hc) fun _ _ _ => le_rfl
  exact (((preserves.costs.place noted).append middle).append (preserves.inv.costs.place noted)).le
    fun kind => by simp [two_mul]

/-! ## Noting the verdict, on quantum states -/

/-- The state whose part with the note `a` is `f a`. -/
def stack (f : Fin 3 → Ket (C × (W → Word n))) : Ket ((C × Fin 3) × (W → Word n)) := fun z => f z.1.2 (z.1.1, z.2)

theorem normSq_stack (f : Fin 3 → Ket (C × (W → Word n))) : normSq (stack f) = ∑ a, normSq (f a) := by
  simp only [normSq, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem norm₂_le_stack (f : Fin 3 → Ket (C × (W → Word n))) (a : Fin 3) : ‖f a‖₂ ≤ ‖stack f‖₂ := by
  rw [norm₂_le_norm₂, normSq_stack]
  exact Finset.single_le_sum (f := fun a => normSq (f a)) (fun _ _ => normSq_nonneg _) (Finset.mem_univ a)

variable [DecidableEq C]

/-- The projector on the quantum states that the guard accepts. -/
def op (n : ℕ) : Op (C × (W → Word n)) := (g.circuit.op n)ᴴ * proj (fun z => g.verdict z.1 = true) * g.circuit.op n

theorem isProjection_op : IsStarProjection (g.op n) := by
  have conjugate := (isProjection_proj fun z : C × (W → Word n) => g.verdict z.1 = true).isometry_conj
    g.circuit.isUnitary_op.conjTranspose
  rwa [conjTranspose_conjTranspose] at conjugate

theorem op_not_mulVec (ψ : Ket (C × (W → Word n))) : g.not.op n *ᵥ ψ = ψ - g.op n *ᵥ ψ := by
  rw [eq_sub_iff_add_eq', ← add_mulVec, op, op]
  simp only [not, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [← Matrix.add_mul, ← Matrix.mul_add, proj_add_proj_not, Matrix.mul_one, g.circuit.isUnitary_op.conjTranspose_mul,
    one_mulVec]

theorem op_noted (T : TestCircuit C W) (cond : Fin 3 → Bool) (f : Fin 3 → Ket (C × (W → Word n))) :
    (T.placeIf noted cond).op n *ᵥ stack f = stack fun a => if cond a then T.op n *ᵥ f a else f a := by
  funext ⟨⟨c, a⟩, x⟩
  exact (T.op_placeIf_mulVec noted cond (stack f) (c, x) (a, Empty.elim)).trans (ite_apply _ _ (f a) _).symm

theorem op_mark (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Ket (C × (W → Word n))) :
    (g.mark π).op n *ᵥ stack f = stack fun a => g.op n *ᵥ f (π.symm a) + g.not.op n *ᵥ f a := by
  have middle (f : Fin 3 → Ket (C × (W → Word n))) : (g.note π).op n *ᵥ stack f = stack fun a =>
      proj (fun z => g.verdict z.1 = true) *ᵥ f (π.symm a) + proj (fun z => g.not.verdict z.1 = true) *ᵥ f a := by
    funext z
    obtain ⟨⟨⟨c, a⟩, x⟩, rfl⟩ := ((g.note π).classical n).surjective z
    have image : (g.note π).classical n ((c, a), x) = ((c, (if g.verdict c then π else .refl _) a), x) :=
      Prod.ext rfl (act_one x)
    refine (basisMap_mulVec_image ((g.note π).classical n).injective _ _).trans ?_
    by_cases verdict : g.verdict c <;> simp [image, stack, proj_mulVec_eq_keep, keep_apply, not, verdict]
  simp only [mark, TestCircuit.op_append, TestCircuit.op_singleton, ← mulVec_mulVec, op_noted, middle, ite_true,
    mulVec_add, TestCircuit.op_inv, op]
  rfl

/-! ## The guarded forms of the theorem -/

variable {g} {C₀ C₁ : Set C} {G : Symmetries C W} {ψ : Ket (C × (W → Word n))} {a cost : TestKind → ℝ}
  {Y : TestCircuit (C × Fin 3) W}

variable (g) in
/-- `Y` gives back every symbolic input, and its verdict, when the note is 1 for the accepted inputs and 0 for the
others. -/
def RestoresNoted (Y : TestCircuit (C × Fin 3) W) (C₀ : Set C) (G : Symmetries C W) : Prop :=
  ∀ K : Submodule F2 FormalSum, K.FG → ∀ s, s.1 ∈ C₀ → ∃ t, G.Alike K s t ∧ g.accepts K t = g.accepts K s ∧
    Y.run K (withNote s (if g.accepts K s then 1 else 0)) = withNote t (if g.accepts K s then 1 else 0)

/-- Between making the note and erasing it, such a circuit gives back every symbolic input. -/
theorem RestoresNoted.restores (h : g.RestoresNoted Y C₀ G) :
    (g.mark (.swap 0 1) ++ Y ++ (g.mark (.swap 0 1)).inv).Restores {c | c.1 ∈ C₀ ∧ c.2 = 0}
      fun c c' τ => c'.2 = c.2 ∧ G c.1 c'.1 τ := by
  rintro K fg ⟨⟨c, _⟩, x⟩ ⟨hc, rfl⟩
  have marks (s : C × (W → FormalSum)) :
      (g.mark (.swap 0 1)).run K (withNote s 0) = withNote s (if g.accepts K s then 1 else 0) := by
    rw [g.run_mark, Equiv.swap_apply_left]
  obtain ⟨t, ⟨τ, symmetry, fixes⟩, same, run⟩ := h K fg (c, x) hc
  rw [TestCircuit.run_append, TestCircuit.run_append, marks (c, x), run, ← same, ← marks, TestCircuit.run_inv_run]
  exact ⟨τ, ⟨rfl, symmetry⟩, fixes⟩

/-- So it almost fixes the quantum state that is noted in the same way, and in particular its part with the note 1. -/
theorem RestoresNoted.close (h : g.RestoresNoted Y C₀ G) (subset : C₀ ⊆ C₁) (preserves : g.circuit.Preserves C₁)
    (costs : Y.Costs {c | c.1 ∈ C₁} .univ a) (one_le : ∀ kind, 1 ≤ cost kind)
    (total : ∀ kind, a kind + 4 * g.circuit.cost kind ≤ cost kind) (invariant : G.Invariant C₀ ψ)
    {f : Fin 3 → Ket (C × (W → Word n))} (result : Y.op n *ᵥ stack ![g.not.op n *ᵥ ψ, g.op n *ᵥ ψ, 0] = stack f) :
    ‖f 1 - g.op n *ᵥ ψ‖₂ ≤ errorBound n cost * ‖ψ‖₂ := by
  let M := g.mark (.swap 0 1)
  let unnoted := stack fun a => if a = 0 then ψ else 0
  have all : (M ++ Y ++ M.inv).Costs {c | c.1 ∈ C₀ ∧ c.2 = 0} .univ cost := by
    refine (((g.costs_mark preserves _).append costs).append M.inv.preserves_univ.costs).mono
      (fun _ start => subset start.1) (fun _ h => h) fun kind => ?_
    linarith [M.cost_inv kind, g.cost_mark (.swap 0 1) kind, total kind]
  have close : ‖(M ++ Y ++ M.inv).op n *ᵥ unnoted - unnoted‖₂ ≤ errorBound n cost * ‖unnoted‖₂ := by
    refine h.restores.close one_le all.costAtMost ⟨fun c c' τ ⟨note, symmetry⟩ x => ?_, fun z outside => ?_⟩
    · by_cases blank : c.2 = 0 <;> simp [unnoted, stack, note, blank, invariant.symmetric _ _ _ symmetry]
    · by_cases blank : z.1.2 = 0
      · simpa [unnoted, stack, blank] using invariant.support (z.1.1, z.2) fun inside => outside ⟨inside, blank⟩
      · simp [unnoted, stack, blank]
  have marked : M.op n *ᵥ unnoted = stack ![g.not.op n *ᵥ ψ, g.op n *ᵥ ψ, 0] := by
    refine (g.op_mark _ _).trans (congrArg stack (funext fun a => ?_))
    fin_cases a <;> simp [Equiv.swap_apply_def]
  have length : ‖unnoted‖₂ = ‖ψ‖₂ := by simp [unnoted, norm₂_eq_sqrt, normSq_stack, apply_ite normSq]
  rw [length, ← M.isUnitary_op.norm₂_mulVec, mulVec_sub, TestCircuit.op_append, TestCircuit.op_append,
    TestCircuit.op_inv, mulVec_mulVec, ← Matrix.mul_assoc, M.isUnitary_op.mul_conjTranspose, Matrix.one_mul,
    ← mulVec_mulVec, marked, result] at close
  exact (norm₂_le_stack (f - ![g.not.op n *ᵥ ψ, g.op n *ᵥ ψ, 0]) 1).trans close

/-- **A circuit that gives back the accepted symbolic inputs almost fixes the accepted part of a quantum state.** Its
cost need only be bounded from a set `C₁` of control values that the guard does not leave. -/
theorem almost_fixes {X : TestCircuit C W} (subset : C₀ ⊆ C₁) (preserves : g.circuit.Preserves C₁)
    (costs : X.Costs C₁ .univ a) (one_le : ∀ kind, 1 ≤ cost kind)
    (total : ∀ kind, a kind + 4 * g.circuit.cost kind ≤ cost kind)
    (restores : ∀ K : Submodule F2 FormalSum, K.FG → ∀ s, s.1 ∈ C₀ → g.accepts K s →
      G.Alike K s (X.run K s) ∧ g.accepts K (X.run K s))
    (invariant : G.Invariant C₀ ψ) : ‖X.op n *ᵥ g.op n *ᵥ ψ - g.op n *ᵥ ψ‖₂ ≤ errorBound n cost * ‖ψ‖₂ := by
  have conditional : g.RestoresNoted (X.placeIf noted (· = 1)) C₀ G.withOne := by
    intro K fg s start
    rw [run_noted]
    cases verdict : g.accepts K s
    · exact ⟨s, G.alike_self K s, verdict, rfl⟩
    · obtain ⟨⟨τ, symmetry, fixes⟩, again⟩ := restores K fg s start verdict
      exact ⟨_, ⟨τ, .inl symmetry, fixes⟩, again, rfl⟩
  refine conditional.close (f := ![g.not.op n *ᵥ ψ, X.op n *ᵥ g.op n *ᵥ ψ, 0]) subset preserves
    ((costs.placeIf noted _ .univ).mono (fun _ h => ⟨h, trivial⟩) (Set.subset_univ _) fun _ => le_rfl) one_le total
    invariant.withOne ((op_noted ..).trans (congrArg stack (funext fun a => ?_)))
  fin_cases a <;> simp

/-- **If one guard implies another on symbolic states, it almost does so on quantum states.** -/
theorem almost_implies {g' : Guard C W} (one_le : ∀ kind, 1 ≤ cost kind)
    (total : ∀ kind, 2 * g'.circuit.cost kind + 4 * g.circuit.cost kind ≤ cost kind)
    (implies : ∀ K : Submodule F2 FormalSum, K.FG → ∀ s, s.1 ∈ C₀ → g.accepts K s → g'.accepts K s)
    (invariant : G.Invariant C₀ ψ) : ‖g'.op n *ᵥ g.op n *ᵥ ψ - g.op n *ᵥ ψ‖₂ ≤ errorBound n cost * ‖ψ‖₂ := by
  -- Change the note from 1 to 2 if the second guard rejects. On symbolic states that never happens.
  have never : g.RestoresNoted (g'.not.mark (.swap 1 2)) C₀ G.withOne := by
    refine fun K fg s start => ⟨s, G.alike_self K s, rfl, ?_⟩
    rw [run_mark, show g'.not.accepts K s = !g'.accepts K s from rfl]
    cases verdict : g.accepts K s
    · simp [Equiv.swap_apply_def]
    · simp [implies K fg s start verdict]
  have close := never.close (Set.subset_univ C₀) g.circuit.preserves_univ
    (g'.not.costs_mark (C₁ := .univ) (TestCircuit.preserves_univ _) _) one_le total invariant.withOne (op_mark ..)
  change ‖g'.not.op n *ᵥ 0 + g'.not.not.op n *ᵥ g.op n *ᵥ ψ - _‖₂ ≤ _ at close
  rwa [mulVec_zero, zero_add, op_not_mulVec, op_not_mulVec, sub_sub_cancel] at close

end Guard
end QuantumIdealCipher
