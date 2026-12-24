import QuantumIdealCipher.Square.Check

/-! # The memory before the first query

The tables are empty, and the dice and the fresh words are in uniform superposition. This state passes the check with
certainty: the words that should be zero are zero, and the state does not depend on the value of a fresh word. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker

section
variable {C W : Type} [Fintype C] [Fintype W] [DecidableEq W] {n : ℕ}

/-- If the tests of a step lead to the same result wherever the state has amplitude, the step does not disturb the
words. -/
theorem Step.op_mulVec_of_certain [DecidableEq C] (S : Step C W) (tests : ∀ c, S.matrix c = 1) (π : Equiv.Perm C)
    {ψ : Ket (Registers C W n)}
    (certain : ∀ c x, (S.kind.basis n *ᵥ fun x => ψ (c, x)) x ≠ 0 → S.next (fun _ a => combine x a = 0) c = π c) :
    S.op n *ᵥ ψ = fun z => ψ (π.symm z.1, z.2) := by
  have middle : basisMap (S.classical n) *ᵥ (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ ψ =
      basisMap (π.prodCongr (.refl _)) *ᵥ (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ ψ := by
    funext z
    refine Finset.sum_congr rfl fun u _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun amplitude => ?_)
    rw [one_kronecker_mulVec] at amplitude
    have result : S.classical n u = (π u.1, u.2) := (S.run_eq _ u).trans (by rw [certain _ _ amplitude, tests, act_one])
    simp only [basisMap_apply, result]
    rfl
  funext z
  rw [op_eq, ← mulVec_mulVec, ← mulVec_mulVec, middle, basisMap_equiv_mulVec, one_kronecker_mulVec]
  simp only [Function.comp_apply, one_kronecker_mulVec]
  change (S.kind.basis n *ᵥ S.kind.basis n *ᵥ fun x => ψ (π.symm z.1, x)) z.2 = _
  rw [mulVec_mulVec, TestKind.basis_mul_self, one_mulVec]

/-- In a cleared memory, each fresh word passes its uniformity test with certainty. -/
theorem uniform_of_cleared {E : C → Prop} {fresh : W → Prop} {w : W} (hw : fresh w) (c : C) (χ : W → Word n)
    (amplitude : (fourier n *ᵥ fun x => evenOver (Cleared E fresh) (c, x)) χ ≠ 0) : combine χ (.reg w) = 0 := by
  refine vanishing_fourier_iff.2 (fun d along x => ?_) χ amplitude _ (Submodule.mem_span_singleton_self (Form.reg w))
  refine evenOver_congr (and_congr_right' (forall₂_congr fun i other => ?_))
  have different : i ≠ w := fun same => other (same ▸ hw)
  have unmoved : d i = 0 := by
    funext j
    obtain ⟨a, multiple⟩ := Submodule.mem_span_singleton.1 (along j)
    simpa [Form.reg_apply, different] using (congrFun multiple i).symm
  simp [unmoved]

end

/-- The word is an output word of its cell. -/
def IsOutput {σ : Shape} {s : ℕ} (c : Cells σ s) : Prop := ∃ l, c.2 = σ.answered false l

namespace Joint
variable {net : Network} {J : Joint net} {t n : ℕ}

/-- The control values before the first query. They differ only in their dice. -/
structure Control.Starts (c : J.Control) : Prop extends c.Rests where
  real : ∀ i, c.real.1.1 i = none

/-- The words that are fresh before the first query. -/
def Register.StartsFresh : J.Register → Prop
  | .real c => IsOutput c
  | .ciphers c => IsOutput c
  | .pool p => 0 ≤ p.position
  | _ => False

variable (J) in
/-- The state of the memory before the first query. -/
def start (n : ℕ) : Ket (Registers J.Control J.Register n) := evenOver (Cleared Control.Starts Register.StartsFresh)

variable (J) in
theorem exists_starts : ∃ c : J.Control, c.Starts := by
  obtain ⟨work, idle⟩ := J.work.nonempty
  exact ⟨⟨(noLabels, none), noLabels, (noLabels, none), Pool.flags J.pool 0, work, fun _ => false⟩,
    ⟨rfl, fun _ => rfl, Hidden.unused_noLabels, rfl, idle, rfl⟩, fun _ => rfl⟩

theorem isState_start : IsState (J.start n) :=
  have ⟨c, starts⟩ := J.exists_starts
  isState_evenOver ⟨(c, 0), starts, fun _ _ => rfl⟩

theorem Control.Starts.fresh_iff {c : J.Control} (h : c.Starts) (w : J.Register) : c.Fresh w ↔ w.StartsFresh := by
  cases w <;>
    simp [Fresh, Spare, Labels.Spare, Register.StartsFresh, IsOutput, h.real, h.ciphers.1, h.pool, Pool.flags,
      -Prod.exists]

theorem looksReal_of_cleared {c : J.Control} {x : J.Register → Word n}
    (h : Cleared Control.Starts Register.StartsFresh (c, x)) :
    LooksReal t c fun i => combine x (equalityTest c i) = 0 := by
  obtain ⟨starts : c.Starts, zero⟩ := h
  refine ⟨starts.toRests, fun w _ named => ?_,
    F2, _, inferInstance, 0, ∅, Table.holds_nothing starts.real, proper_empty, fun q => ?_⟩
  · simpa [equalityTest] using zero w (mt (starts.fresh_iff w).2 named)
  · have nothing {A : Type} [AddCommGroup A] : fourSum (fun _ => (0 : A)) q = 0 :=
      Finset.sum_eq_zero fun j _ => by cases q j <;> rfl
    refine iff_of_true ?_ nothing
    simp only [equalityTest, Sum.elim_inr, starts.real, ite_true, nothing, map_zero]

/-- On the initial state, the check only records two successes. -/
theorem check_mulVec_start : (J.check t).circuit.op n *ᵥ J.start n =
    fun z => J.start n ((Control.pass .proper).symm ((Control.pass .reduced).symm z.1), z.2) := by
  have unchecked {c : J.Control} (starts : c.Starts) : c.unchecked = c := by rw [Control.unchecked, ← starts.passed]
  simp only [check, TestCircuit.op_append, TestCircuit.op_singleton, ← mulVec_mulVec]
  rw [Step.op_mulVec_of_certain (ψ := J.start n) _ (fun _ => rfl) (Control.pass .proper),
    Step.op_mulVec_of_certain _ (fun _ => rfl) (Control.pass .reduced)]
  · intro c χ amplitude
    obtain ⟨c, rfl⟩ := (Control.pass .proper).surjective c
    simp only [Equiv.symm_apply_apply] at amplitude
    have starts : c.Starts := by_contra fun no => amplitude <| by
      have zero (x) : J.start n (c, x) = 0 := by_contra fun nonzero => no (of_evenOver_ne_zero nonzero).1
      rw [funext zero]
      exact congrFun (mulVec_zero _) χ
    rw [next_checkStep, ite_eq_left]
    exact ⟨fun w fresh => uniform_of_cleared ((starts.fresh_iff w).1 fresh) c χ amplitude,
      fun i occupied => absurd (starts.real i) occupied⟩
  · intro c x amplitude
    have cleared := of_evenOver_ne_zero fun zero : J.start n (c, x) = 0 =>
      amplitude ((congrFun (one_mulVec _) x).trans zero)
    rw [next_checkStep, unchecked cleared.1, ite_eq_left (looksReal_of_cleared cleared)]

/-- **The check accepts the initial state with certainty.** -/
theorem check_start : (J.check t).op n *ᵥ J.start n = J.start n := by
  have accepted : proj (fun z => (J.check t).verdict z.1 = true) *ᵥ (J.check t).circuit.op n *ᵥ J.start n =
      (J.check t).circuit.op n *ᵥ J.start n := by
    rw [check_mulVec_start, proj_mulVec_eq_keep]
    refine keep_eq_self fun z amplitude => ?_
    have passed := congrFun (of_evenOver_ne_zero amplitude).1.passed
    simpa [check, Control.pass_symm, Control.pass_apply] using And.intro (passed .proper) (passed .reduced)
  rw [Guard.op, ← mulVec_mulVec, ← mulVec_mulVec, accepted, mulVec_mulVec,
    (TestCircuit.isUnitary_op _).conjTranspose_mul, one_mulVec]

end Joint
end QuantumIdealCipher
