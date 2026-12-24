import QuantumIdealCipher.Background.DecisionTrees
import QuantumIdealCipher.Background.Forms
import Shared.LinearAlgebra.Subspaces
import Shared.LinearAlgebra.Determinant

/-! # Building and running test circuits

The steps from which circuits are made, inverse circuits, and the first facts about symbolic execution. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix
variable {C W V V' I : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V]
  [AddCommGroup V'] [Module F2 V']

/-! ## Matrices acting on words -/

/-- Row `i` of the matrix says which of the words add up to the new word `i`. This is Mathlib's `M • x`, whose
instance is scoped. -/
def act (M : (Matrix W W F2)ˣ) (x : W → V) : W → V := fun i => combine x (M.val i)

theorem combine_act (M : (Matrix W W F2)ˣ) (x : W → V) (a : Form W) : combine (act M x) a = combine x (a ᵥ* M.val) := by
  rw [vecMul_eq_sum]
  exact (map_combine M.val (combine x) a).symm

section
open scoped Matrix.Module
variable (M N : (Matrix W W F2)ˣ) (x : W → V)

theorem act_mul : act (M * N) x = act M (act N x) := mul_smul M N x

@[simp] theorem act_one : act 1 x = x := one_smul (Matrix W W F2) x

@[simp] theorem act_inv_act : act M⁻¹ (act M x) = x := inv_smul_smul M x

@[simp] theorem act_act_inv : act M (act M⁻¹ x) = x := smul_inv_smul M x

end

theorem map_act (f : V →ₗ[F2] V') (M : (Matrix W W F2)ˣ) (x : W → V) :
    (fun i => f (act M x i)) = act M fun i => f (x i) := funext fun _ => map_combine x f _

/-- The invertible matrix with given rows. It is enough that it lose no information on single bits. -/
def matrixOf (M : W → Form W) (h : Function.Injective fun (x : W → F2) i => combine x (M i)) : (Matrix W W F2)ˣ :=
  ((mulVec_injective_iff_isUnit (A := of M)).1 h).unit

@[simp] theorem act_matrixOf (M : W → Form W) (h) (x : W → V) : act (matrixOf M h) x = fun i => combine x (M i) := rfl

/-- The matrix that moves the word `τ i` to register `i`. -/
def matrixOfPerm (τ : Equiv.Perm W) : (Matrix W W F2)ˣ :=
  matrixOf (fun i => .reg (τ i)) fun x y h => funext fun i => by simpa using congrFun h (τ.symm i)

@[simp] theorem act_matrixOfPerm (τ : Equiv.Perm W) (x : W → V) : act (matrixOfPerm τ) x = x ∘ τ :=
  funext fun i => combine_reg x (τ i)

theorem matrixOfPerm_inv_val (τ : Equiv.Perm W) : (matrixOfPerm τ)⁻¹.val = fun i => Form.reg (τ.symm i) := by
  have rows (M : (Matrix W W F2)ˣ) : act M Form.reg = M.val := by
    funext i j
    simp [act, combine_eq_sum, Form.reg_apply]
  have undo := act_inv_act (matrixOfPerm τ) fun i => Form.reg (τ.symm i)
  simp only [act_matrixOfPerm, Function.comp_def, Equiv.symm_apply_apply] at undo
  exact (rows _).symm.trans undo

/-! ## Steps -/

namespace Step

/-- The next control value, given the outcomes of the tests. -/
def next (passes : TestKind → Form W → Prop) (c : C) : Step C W → C
  | .linear π _ => π c
  | .test kind tree _ => (tree c).leafAt (passes kind) c

/-- The matrix that a step applies to the words. -/
def matrix (c : C) : Step C W → (Matrix W W F2)ˣ
  | .linear _ M => M c
  | .test _ _ _ => 1

variable (passes : TestKind → (W → V) → Form W → Prop)

theorem run_eq (S : Step C W) (s : C × (W → V)) :
    S.run passes s = (S.next (passes · s.2) s.1, act (S.matrix s.1) s.2) := by
  cases S
  · rfl
  · simp [run, next, matrix]

/-- Permutes the control values, and replaces each word by a sum of words that the old control value selects. -/
def ofForms (π : Equiv.Perm C) (M : C → W → Form W)
    (h : ∀ c, Function.Injective fun (x : W → F2) i => combine x (M c i)) : Step C W :=
  .linear π fun c => matrixOf (M c) (h c)

@[simp] theorem run_ofForms (π : Equiv.Perm C) (M : C → W → Form W) (h) (s : C × (W → V)) :
    (ofForms π M h).run passes s = (π s.1, fun i => combine s.2 (M s.1 i)) := rfl

/-- Permutes the control values, and permutes the words as the old control value says. -/
def ofPerms (π : Equiv.Perm C) (τ : C → Equiv.Perm W) : Step C W := .linear π fun c => matrixOfPerm (τ c)

@[simp] theorem run_ofPerms (π : Equiv.Perm C) (τ : C → Equiv.Perm W) (s : C × (W → V)) :
    (ofPerms π τ).run passes s = (π s.1, s.2 ∘ τ s.1) := by
  rw [run_eq]
  exact Prod.ext rfl (act_matrixOfPerm _ _)

/-- Makes the tests with indices in `active c`, and applies a permutation that depends on their outcomes. -/
def batch (kind : TestKind) (active : C → Finset I) (test : C → I → Form W) (π : C → (I → Bool) → Equiv.Perm C)
    (stays : ∀ c o, active (π c o c) = active c ∧ test (π c o c) = test c ∧ π (π c o c) = π c) : Step C W :=
  .test kind (fun c => .testAll (test c) (active c).toList (π c)) fun c passes => by
    simp only [leafAt_testAll, stays]

open Classical in
theorem run_batch (kind : TestKind) (active : C → Finset I) (test : C → I → Form W) (π stays) (s : C × (W → V)) :
    (batch kind active test π stays).run passes s =
      (π s.1 (fun i => i ∈ active s.1 ∧ passes kind s.2 (test s.1 i)) s.1, s.2) := by
  simp [batch, run, leafAt_testAll]

theorem depth_batch (kind k : TestKind) (active : C → Finset I) (test : C → I → Form W) (π stays) (c : C) :
    (batch kind active test π stays).depth k c = if kind = k then (active c).card else 0 := by
  simp [batch, depth, depth_testAll]

/-- For fixed outcomes of the tests, a step permutes the control values. This is what the blocks are for. -/
theorem next_injective (S : Step C W) (o : TestKind → Form W → Prop) : Function.Injective (S.next o ·) := by
  rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
  · exact π.injective
  · intro c c' (h : (tree c).leafAt _ c = (tree c').leafAt _ c')
    have same : tree c = tree c' := by rw [← stays c (o kind), h, stays]
    exact ((tree c').leafAt (o kind)).injective (same ▸ h)

/-- The inverse of a permutation at a leaf also stays in the block. -/
theorem stays_symm [Finite C] {tree : C → DecisionTree (Form W) (Equiv.Perm C)}
    (stays : ∀ c passes, tree ((tree c).leafAt passes c) = tree c) (c : C) (o : Form W → Prop) :
    tree (((tree c).leafAt o).symm c) = tree c := by
  obtain ⟨c', h⟩ := Finite.surjective_of_injective (next_injective (.test .equality tree stays) fun _ => o) c
  obtain rfl : (tree c').leafAt o c' = c := h
  rw [stays, Equiv.symm_apply_apply]

variable [Finite C]

/-- The inverse step makes the same tests, and applies the inverse permutations. -/
def inv : Step C W → Step C W
  | .linear π M => .linear π.symm fun c => (M (π.symm c))⁻¹
  | .test kind tree stays => .test kind (fun c => (tree c).relabel id Equiv.symm) fun c o => by
    simp only [leafAt_relabel, stays_symm stays]

@[simp] theorem run_inv_run (S : Step C W) (s : C × (W → V)) : S.inv.run passes (S.run passes s) = s := by
  rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩ <;> simp [run_eq, inv, next, matrix, *]

@[simp] theorem run_run_inv (S : Step C W) (s : C × (W → V)) : S.run passes (S.inv.run passes s) = s := by
  rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
  · simp [run_eq, inv, next, matrix]
  · simp [run_eq, inv, next, matrix, stays_symm stays]

@[simp] theorem depth_inv (S : Step C W) (kind : TestKind) (c : C) : S.inv.depth kind c = S.depth kind c := by
  cases S <;> simp [inv, depth]

/-- Under any rule for the tests, a step permutes the states. -/
def perm (S : Step C W) : Equiv.Perm (C × (W → V)) :=
  ⟨S.run passes, S.inv.run passes, run_inv_run passes S, run_run_inv passes S⟩

end Step

/-! ## Symbolic execution -/

omit [DecidableEq W] in
/-- A uniformity test passes if and only if it is orthogonal to every sum of words that is known outside. This is
the first part of Lemma 8.3(a). -/
theorem passes_uniformity_iff {K : Submodule F2 V} {x : W → V} {u : Form W} :
    Passes K .uniformity x u ↔ ∀ a, combine x a ∈ K → a ⬝ᵥ u = 0 := by
  classical
  constructor
  · rintro ⟨f, hK, hx⟩ a ha
    rw [← hK _ ha, map_combine, funext hx]
    rfl
  · intro h
    let U : Submodule F2 (Form W) :=
      { carrier := {u | Passes K .uniformity x u}
        zero_mem' := ⟨0, fun _ _ => rfl, fun _ => rfl⟩
        add_mem' := fun ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩ =>
          ⟨f + g, fun v hv => by simp [hf v hv, hg v hv], fun i => by simp [hf', hg']⟩
        smul_mem' := fun c _ ⟨f, hf, hf'⟩ => ⟨c • f, fun v hv => by simp [hf v hv], fun i => by simp [hf']⟩ }
    -- A test that fails is separated from those that pass by a sum of words, which cannot be known.
    by_contra hu
    obtain ⟨a, ha, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (S := U) hu
    have unknown : combine x a ∉ K := fun known => by
      rw [dotProduct_comm, h a known] at one
      exact zero_ne_one one
    obtain ⟨f, hf, hK⟩ := Submodule.exists_dual_eq_one_of_notMem unknown
    have zero := Submodule.mem_perp'.1 ha (fun i => f (x i)) ⟨f, hK, fun _ => rfl⟩
    rw [map_combine] at hf
    exact zero_ne_one (zero.symm.trans hf)

namespace TestCircuit
variable (T T' : TestCircuit C W) (K : Submodule F2 V) (s : C × (W → V))

@[simp] theorem run_nil : run ([] : TestCircuit C W) K s = s := rfl

@[simp] theorem run_cons (S : Step C W) : run (S :: T) K s = T.run K (S.run (Passes K) s) := rfl

@[simp] theorem run_append : run (T ++ T') K s = T'.run K (T.run K s) := List.foldl_append

variable [Finite C]

/-- The inverse circuit. -/
def inv : TestCircuit C W := (T.map Step.inv).reverse

@[simp] theorem inv_nil : inv ([] : TestCircuit C W) = [] := rfl

theorem inv_cons (S : Step C W) : inv (S :: T) = T.inv ++ [S.inv] := by simp [inv]

@[simp] theorem run_inv_run : T.inv.run K (T.run K s) = s := by
  induction T generalizing s with
  | nil => rfl
  | cons S T ih => simp [inv_cons, ih]

@[simp] theorem run_run_inv : T.run K (T.inv.run K s) = s := by
  induction T generalizing s with
  | nil => rfl
  | cons S T ih => simp [inv_cons, ih]

end TestCircuit

end QuantumIdealCipher
