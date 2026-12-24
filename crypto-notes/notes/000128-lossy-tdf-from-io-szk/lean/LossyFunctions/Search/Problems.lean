import LossyFunctions.Search.Finders
import LossyFunctions.Sorting.Numbering

/-!
# Collisions and claws of a given circuit

One small circuit evaluates every instance, and so it can check a proposed collision or claw.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

/-- The strings `y` begin with a collision of `f`. -/
def IsCollision (s : ℕ) (f : AnyCircuit) (y : Str s × Str s) : Prop := Collides f.run (fit f.1 y.1, fit f.1 y.2)

/-- Two circuits from `m` bits to `m` bits. -/
abbrev TwoCircuits : Type := Σ m : ℕ, Netlist (Fin m) (Fin m) × Netlist (Fin m) (Fin m)

instance : Nonempty TwoCircuits :=
  let empty : Netlist (Fin 0) (Fin 0) := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  ⟨⟨0, empty, empty⟩⟩

/-- The function that the first or the second circuit computes. -/
def TwoCircuits.run (f : TwoCircuits) (b : Bool) : Str f.1 → Str f.1 := (cond b f.2.2 f.2.1).run

/-- The strings `y` begin with a claw of the two circuits. -/
def IsClaw (s : ℕ) (f : TwoCircuits) (y : Str s × Str s) : Prop := f.run false (fit f.1 y.1) = f.run true (fit f.1 y.2)

theorem clawsHard_iff :
    ClawsHard ↔ NoCircuitSolves fun s (f : TwoCircuits) y => (∀ b, Bijective (f.run b)) → IsClaw s f y := by
  simp only [Bool.forall_bool, and_imp]
  rfl

/-- The numbers of inputs and outputs are written in unary. -/
theorem add_le_codeLength {β : ℕ → Type} [∀ m, Coded (β m)] (f : Σ m, β m) : f.1 + codeLength f.2 ≤ codeLength f := by
  rw [codeLength_eq, codeLength_eq]
  show _ ≤ (enc f.1).size + (enc f.2).size + 1
  rw [size_enc_nat]
  omega

theorem arities_le {f : AnyCircuit} {s : ℕ} (short : codeLength f ≤ s) : f.1 ≤ s ∧ f.2.1 ≤ s := by
  have := add_le_codeLength f
  have := add_le_codeLength f.2
  omega

variable [Regime] {u s : Scale}

/-- A small circuit evaluates every instance, on inputs and outputs that are padded to `v` and `m` bits. -/
theorem exists_evaluator {α : Type} [Coded α] (circuit : α → AnyCircuit) (h : PTime enc circuit) (le : u ≤ s)
    (v m : Index → ℕ) (hv : Poly s v) (hm : Poly s m) :
    ∃ (inputs : ∀ i, Str (u i) → ℕ) (U : ∀ i, Str (u i) → Str (v i) → Str (m i)), SmallNat s inputs ∧ Small₂ s U ∧
      ∀ i a, codeLength a ≤ u i → inputs i (input (u i) a) = (circuit a).1 ∧
        ∀ w, U i (input (u i) a) w = fit (m i) ((circuit a).run (fit _ w)) := by
  obtain ⟨M, inputs, U, hinputs, hU, spec⟩ := exists_universal (fun p : α × ℕ => circuit p.1)
    (PTime.polyTime (by ptime [called h])) le
  refine ⟨inputs, fun i a w => fit (m i) (U i a (fit (M i) w)), hinputs, by small, fun i a short => ?_⟩
  obtain ⟨ins, outs, count, run⟩ := spec i a short
  exact ⟨count, fun w => by simp only [run, fit_fit (.inl outs), fit_fit (.inr ins)]⟩

/-- The same for either one of two circuits. -/
theorem exists_evaluator_of_two (le : u ≤ s) (v : Index → ℕ) (hv : Poly s v) (b : Bool) :
    ∃ (inputs : ∀ i, Str (u i) → ℕ) (U : ∀ i, Str (u i) → Str (v i) → Str (v i)), SmallNat s inputs ∧ Small₂ s U ∧
      ∀ i (f : TwoCircuits), codeLength f ≤ u i → inputs i (input (u i) f) = f.1 ∧
        ∀ w, U i (input (u i) f) w = fit (v i) (f.run b (fit f.1 w)) :=
  exists_evaluator (fun f : TwoCircuits => ⟨f.1, f.1, cond b f.2.2 f.2.1⟩)
    (PTree.node PTree.self.fst (PTree.node PTree.self.fst
      (by cases b; exacts [PTree.self.snd.fst, PTree.self.snd.snd]))) le v v hv hv

theorem checkable_isCollision : Checkable u IsCollision := by
  obtain ⟨inputs, U, hinputs, hU, spec⟩ :=
    exists_evaluator (fun f => f) (by ptime) (le_refl u) (fun i => u i) (fun i => u i) (by small) (by small)
  refine ⟨fun i a y => (¬ ∀ j : Fin (u i), j.val < inputs i a → y.1 j = y.2 j) ∧ U i a y.1 = U i a y.2, by small,
    fun i f y short => ?_⟩
  simp only [spec i f short]
  exact and_congr (not_congr fit_eq_iff.symm) (fit_injective (arities_le short).2).eq_iff

theorem checkable_isClaw : Checkable u IsClaw := by
  choose _ U _ hU spec using exists_evaluator_of_two (le_refl u) (fun i => u i) (by small)
  refine ⟨fun i a y => U false i a y.1 = U true i a y.2, by small [hU false, hU true], fun i f y short => ?_⟩
  simp only [fun b => (spec b i f short).2]
  exact (fit_injective (by have := add_le_codeLength f; omega)).eq_iff

end LossyFunctions.Search
