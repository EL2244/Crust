import QuantumIdealCipher.Background.MeasuredRuns
import QuantumSponge.Definitions.Model

/-! # Our distinguishers are distinguishers in the sense of the sponge paper (note 000094)

In its Lean project, a distinguisher is a tree of general measurements, calls and hash queries. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Matrix Shared.Quantum
open QuantumSponge (Distinguisher Party applyOuter)
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {Q R W W' : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W']

/-- A world of the sponge paper in which the memory does not grow. -/
structure World (Q R : Type) : Type 1 where
  {K Memory : Type}
  [fintype : Fintype Memory] [decidableEq : DecidableEq Memory]
  start : Memory
  call : K → ℕ → Op (Q × Memory)
  oracle : K
  hash : Op R

attribute [instance] World.fintype World.decidableEq

@[reducible] def World.stateful (w : World Q R) : StatefulOracle Q := ⟨w.Memory, ket w.start, w.call w.oracle⟩

/-- Some tree with at most `r` queries on every branch accepts with probability `v`, from any state in any world. A call
costs it one unit, and a hash query at least one. -/
def ByTree (r : ℕ) (v : ∀ w : World Q R, ℕ → Ket (W × w.Memory) → ℝ) : Prop :=
  ∃ T : Distinguisher Q (fun _ : Unit => R) W, (∀ price, T.cost 1 (fun _ => price + 1) ≤ r * (price + 1)) ∧
    ∀ (w : World Q R) j ψ, T.probFrom (.fixed w.start w.call) w.oracle (fun _ => w.hash) true j ψ = v w j ψ

namespace ByTree
variable {r : ℕ} {v v' : ∀ w : World Q R, ℕ → Ket (W × w.Memory) → ℝ}

theorem congr (h : ByTree r v) (same : ∀ w j ψ, v w j ψ = v' w j ψ) : ByTree r v' := funext₃ same ▸ h

theorem output (b : Bool) : ByTree (Q := Q) (R := R) (W := W) r fun _ _ ψ => if b then normSq ψ else 0 :=
  ⟨.output b, fun _ => Nat.zero_le _, fun _ _ _ => rfl⟩

theorem call {v : ∀ w : World Q R, ℕ → Ket ((Q × W) × w.Memory) → ℝ} :
    ByTree r v → ByTree (r + 1) fun w j ψ => v w (j + 1) (applyOuter (w.call w.oracle j) ψ)
  | ⟨T, cost, accepts⟩ =>
    ⟨.call T, fun price => (Nat.add_le_add_left (cost price) 1).trans (by grind), fun w j _ => accepts w (j + 1) _⟩

theorem hash {v : ∀ w : World Q R, ℕ → Ket ((R × W) × w.Memory) → ℝ} :
    ByTree r v → ByTree (r + 1) fun w j ψ => v w j (applyOuter (w.hash ⊗ₖ (1 : Op w.Memory)) ψ)
  | ⟨T, cost, accepts⟩ =>
    ⟨.hash () T, fun price => (Nat.add_le_add_left (cost price) _).trans (by grind), fun w j _ => accepts w j _⟩

theorem measure {ι : Type} [Fintype ι] {v : ι → ∀ w : World Q R, ℕ → Ket (W × w.Memory) → ℝ} (h : ∀ i, ByTree r (v i))
    (M : ι → Matrix W W' ℂ) (complete : ∀ ψ, ∑ i, normSq (M i *ᵥ ψ) = normSq ψ) :
    ByTree r fun w j ψ => ∑ i, v i w j (M i ⊗ₖ (1 : Op w.Memory) *ᵥ ψ) := by
  choose T cost accepts using h
  exact ⟨.measure M complete T, fun price => Finset.sup_le fun i _ => cost i price,
    fun w j ψ => Finset.sum_congr rfl fun i _ => accepts i w j _⟩

theorem isometry (h : ByTree r v) {V : Matrix W W' ℂ} (hV : IsIsometry V) :
    ByTree r fun w j ψ => v w j (V ⊗ₖ (1 : Op w.Memory) *ᵥ ψ) :=
  (measure (fun _ : Unit => h) (fun _ => V) fun ψ => by rw [Fintype.sum_unique, hV.normSq_mulVec]).congr
    fun _ _ _ => Fintype.sum_unique _

/-- A measurement of one bit. -/
theorem branch (bit : W → Bool) (h : ByTree r v) (h' : ByTree r v') :
    ByTree r fun w j ψ => v w j (fun z => if bit z.1 then ψ z else 0) + v' w j fun z => if bit z.1 then 0 else ψ z := by
  refine (measure (v := fun b => cond b v v') (Bool.rec h' h) (fun b => proj (bit · = b)) fun ψ => ?_).congr
    fun w j ψ => (Fintype.sum_bool _).trans (congrArg₂ (v w j · + v' w j ·) ?_ ?_)
  · simp only [← outcomeProb_eq_normSq, Fintype.sum_bool, ← Bool.not_eq_true, outcomeProb_add_not]
  all_goals
    funext z
    by_cases set : bit z.1 <;> simp [kronecker_one_mulVec, proj_mulVec, set]

/-- The tree rejects unless the state lies in the range of `ι`. -/
theorem restrict [Nonempty W] (h : ByTree r v) {ι : W → W'} (injective : ι.Injective) :
    ByTree r fun w j ψ => v w j fun z => ψ (ι z.1, z.2) := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  -- The measurement has one outcome for the range, and one for each value outside it.
  let M (i : Option W') : Matrix W W' ℂ := i.elim (of fun w x => if x = ι w then 1 else 0)
    fun y => if y ∈ Finset.univ.image ι then 0 else of fun w x => if w = w₀ ∧ x = y then 1 else 0
  have inside (ψ) : M none *ᵥ ψ = fun w => ψ (ι w) := funext fun w => by simp [M, mulVec, dotProduct]
  have outside (y ψ) : normSq (M (some y) *ᵥ ψ) = if y ∈ Finset.univ.image ι then 0 else ‖ψ y‖ ^ 2 := by
    simp only [M, Option.elim_some]
    split_ifs <;> simp [mulVec, dotProduct, normSq, ite_and, apply_ite fun z : ℂ => ‖z‖ ^ 2]
  have complete (ψ) : ∑ i, normSq (M i *ᵥ ψ) = normSq ψ := by
    simp only [Fintype.sum_option, inside, outside]
    rw [normSq, normSq, ← Finset.sum_image (f := fun y => ‖ψ y‖ ^ 2) injective.injOn, ← Fintype.sum_ite_mem,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  refine (measure (v := fun i : Option W' => i.elim v fun _ _ _ _ => 0) (Option.rec h fun _ => output false) M
    complete).congr fun w j ψ => ?_
  simpa [Fintype.sum_option] using congrArg (v w j) (funext fun z => by rw [kronecker_one_mulVec, inside])

end ByTree

variable [Nonempty Q] [Nonempty R]

theorem byTree_measuredFrom [Nonempty W] {step : ℕ → Op ((Q ⊕ R) × W)} (unitary : ∀ t, IsUnitary (step t))
    (output : (Q ⊕ R) × W → Bool) (r : ℕ) :
    ByTree r fun w j ψ => measuredFrom w.stateful w.hash step (output · = true) r j ψ := by
  induction r with
  | zero =>
    refine (ByTree.branch output (.output true) (.output false)).congr fun w j ψ => (add_zero _).trans ?_
    exact Finset.sum_congr rfl fun z _ => by by_cases accepted : output z.1 <;> simp [accepted]
  | succ r ih =>
    have left := (Sum.inl_injective (α := Q) (β := R)).prodMap (Function.injective_id (α := W))
    have right := (Sum.inr_injective (α := Q) (β := R)).prodMap (Function.injective_id (α := W))
    have next := ih.isometry (unitary r)
    refine (ByTree.branch (·.1.isLeft) ((next.isometry (isIsometry_basisMap left)).call.restrict left)
      ((next.isometry (isIsometry_basisMap right)).hash.restrict right)).congr fun w j ψ => ?_
    rw [measuredFrom, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (congrArg _ (congrArg _ (funext ?_))) (congrArg _ (congrArg _ (funext ?_)))
    all_goals
      rintro ⟨⟨x | x, y⟩, m⟩ <;> simp only [kronecker_one_mulVec, answerTo_inl (S := w.stateful),
        answerTo_inr (S := w.stateful)] <;>
        simp [applyOuter, mulVec, dotProduct, basisMap_apply, Fintype.sum_prod_type, ite_and, Matrix.one_apply]

/-- Each of our distinguishers is a tree with the same queries. -/
theorem exists_tree (D : QueryAlgorithm (Q ⊕ R) Bool) :
    ∃ T : Distinguisher Q (fun _ : Unit => R) Unit, (∀ price, T.cost 1 (fun _ => price + 1) ≤ D.queries * (price + 1)) ∧
      ∀ w : World Q R,
        T.acceptance (.fixed w.start w.call) w.oracle (fun _ => w.hash) = measuredAcceptance D w.stateful w.hash := by
  have : Nonempty D.Work := not_isEmpty_iff.1 fun _ => by simpa [IsState, normSq] using D.start_isState
  have prepare : IsIsometry (of fun z (_ : Unit) => D.start z) := isIsometry_of_normSq fun ψ => by
    have state : ∑ z, ‖D.start z‖ ^ 2 = 1 := D.start_isState
    simp [normSq, mulVec, dotProduct, mul_pow, ← Finset.sum_mul, state]
  obtain ⟨T, cost, accepts⟩ :=
    (byTree_measuredFrom (fun r => D.step_isUnitary (D.queries - (r + 1))) D.output D.queries).isometry prepare
  refine ⟨T, cost, fun w => (accepts w 0 _).trans ?_⟩
  rw [measuredAcceptance_eq_measuredFrom D (fun r => D.step (D.queries - (r + 1))) fun _ _ _ => congrArg _ (by omega)]
  refine congrArg _ (funext fun z => ?_)
  rw [kronecker_one_mulVec]
  simp [mulVec, dotProduct, ket_def, tensor]

end QuantumIdealCipher.MerkleDamgard
