import TwoWeak.Circuits.Access
import TwoWeak.Programs.Classical

/-!
# Simulating the oracles of an element

A machine *simulates* an element if it can run every oracle that the access model has for it. For a function or a permutation
this means that the function, and perhaps its inverse, can be computed in superposition.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum
open Equiv (Perm)
variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {N : Type} {G : α → Type}

/-- The environment in which a circuit may query `g`, and may make the error `δ`. -/
def env {G : Type} (A : Access N G) (unitary : A.HasUnitaryOracles) (g : G) (δ : ℝ) : Env N :=
  ⟨fun m => ⟨A.arity m, A.oracle g m⟩, unitary g, |δ|, abs_nonneg δ⟩

/-- Every oracle for `g` runs in polynomial time. -/
def Simulates (e : α → Tree) (E : α → Env Name) (A : ∀ a, Access N (G a)) (g : ∀ a, G a) : Prop :=
  ∀ m, Runs e E fun a => (A a).oracle (g a) m

namespace Simulates
variable {A : ∀ a, Access N (G a)} {g g' : ∀ a, G a}

protected theorem oracle {A : ∀ a, Access Name (G a)} (unitary : ∀ a, (A a).HasUnitaryOracles) (g : ∀ a, G a) (δ : α → ℝ)
    (arity : ∀ m, PTime e fun a => (A a).arity m) : Simulates e (fun a => env (A a) (unitary a) (g a) (δ a)) A g :=
  fun m => Runs.oracle (E := fun a => env (A a) (unitary a) (g a) (δ a)) m (arity m)

protected theorem congr (h : Simulates e E A g) (eq : ∀ a, g' a = g a) : Simulates e E A g' := funext eq ▸ h

protected theorem pull {α' : Type} {e' : α' → Tree} (h : Simulates e E A g) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Simulates e' (fun a => E (φ a)) (fun a => A (φ a)) fun a => g (φ a) := fun m => (h m).pull φ hφ

theorem branch {c : α → Prop} (hc : PDec e c) (yes : Simulates (sub e c) (fun a => E a.1) (fun a => A a.1) fun a => g a.1)
    (no : Simulates (sub e fun a => ¬c a) (fun a => E a.1) (fun a => A a.1) fun a => g a.1) : Simulates e E A g :=
  fun m => .branch hc (yes m) (no m)

protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : Simulates e E A g) (h' : Simulates e E A g') :
    Simulates e E A fun a => if c a then g a else g' a :=
  branch hc ((h.pull Subtype.val ptree_sub).congr fun a => ite_eq_left a.2) ((h'.pull Subtype.val ptree_sub).congr fun a => ite_eq_right a.2)

end Simulates

/-! ## Functions and permutations -/

variable {n ℓ : α → ℕ} {sides : Sides} {f : ∀ a, Block (n a) → Block (ℓ a)} {π : ∀ a, Perm (Block (n a))}
  {u u' : ∀ a, Block (n a)}

theorem runs_standardOracle_iff (hn : PTime e n) (hℓ : PTime e ℓ) :
    (Runs e E fun a => onQubits (standardOracle (f a))) ↔ Computes e E f := by
  simp only [onQubits_standardOracle]
  exact ⟨fun h => (h.onWires (fun _ => finSumFinEquiv.symm.toEmbedding) (.finSumFinEquiv_symm hn.weaken .var) (by ptime)).congr
      fun _ => (onWires_symm_onWires ..).symm,
    fun h => Runs.onWires h _ (.finSumFinEquiv hn.weaken .var) (by ptime)⟩

theorem simulates_function_iff (hn : PTime e n) (hℓ : PTime e ℓ) :
    Simulates e E (fun a => functionAccess (n a) (ℓ a)) f ↔ Computes e E f :=
  (forall_const Unit).trans (runs_standardOracle_iff hn hℓ)

/-- A two-sided oracle gives each direction when its first qubit is fixed, and is put together from the two
by a test of that qubit. -/
theorem simulates_permutation_iff (hn : PTime e n) : Simulates e E (fun a => permutationAccess sides (n a)) π ↔
    (Computes e E fun a x => π a x) ∧ (sides = .twoSided → Computes e E fun a x => (π a).symm x) := by
  cases sides
  · exact (forall_const Unit).trans ((runs_standardOracle_iff hn hn).trans (and_iff_left nofun).symm)
  refine (forall_const Unit).trans ((runs_standardOracle_iff (n := fun a => n a + 1) hn.succ hn).trans
    ⟨fun both => ?_, fun h => ?_⟩)
  · have direction (b : Bool) : Computes e E fun a (x : Block (n a)) => (Fin.cons b x : Block (n a + 1)) :=
      .of_ptime (by ptime) (by ptime) (by ptime)
    exact ⟨(both.comp (direction false)).congr (by simp [bothWays]),
      fun _ => (both.comp (direction true)).congr (by simp [bothWays])⟩
  · have rest : Computes e E fun a (z : Block (n a + 1)) => Fin.tail z := .of_ptime (by ptime) (by ptime) (by ptime)
    exact .test (c := fun a (z : Block (n a + 1)) => z 0 = true) (by ptime) (.id rest.inputs) ((h.2 rfl).comp rest)
      (h.1.comp rest)

/-! ## Whitening keys -/

theorem Computes.offset (hu : PTime e u) : Computes e E fun a x => x + u a :=
  (Computes.id hu.listed).add (.const hu hu.listed)

protected theorem Simulates.withOffset (h : Simulates e E (fun a => functionAccess (n a) (ℓ a)) f) (hu : PTime e u) :
    Simulates e E (fun a => functionAccess (n a) (ℓ a)) fun a => withOffset (u a) (f a) :=
  have hn : PTime e n := .of_listed_fin hu.listed
  have hℓ : PTime e ℓ := ((PTime.of_listed_fin (h ()).listed).subNat hn).congr fun _ => (Nat.add_sub_cancel_left ..).symm
  (simulates_function_iff hn hℓ).2 (((simulates_function_iff hn hℓ).1 h).comp (.offset hu))

protected theorem Simulates.withOffsets (h : Simulates e E (fun a => permutationAccess sides (n a)) π) (hu : PTime e u)
    (hu' : PTime e u') : Simulates e E (fun a => permutationAccess sides (n a)) fun a => withOffsets (u a) (u' a) (π a) := by
  rw [simulates_permutation_iff (.of_listed_fin hu.listed)] at h ⊢
  exact ⟨((Computes.offset hu').comp (h.1.comp (.offset hu))).congr fun a x => add_comm (u' a) _, fun two =>
    ((Computes.offset hu).comp ((h.2 two).comp (.offset hu'))).congr fun a x => congrArg ((π a).symm · + u a) (add_comm (u' a) x)⟩

end TwoWeak.Programs
