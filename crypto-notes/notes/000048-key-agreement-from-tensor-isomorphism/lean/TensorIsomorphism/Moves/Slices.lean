import TensorIsomorphism.Moves.Feasible

/-!
# Lists of slices

Tensors and spaces of forms are both lists of slices from a vector space. What does not depend on that space is done
once.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography

/-- Uniform slices are rarely dependent, if their space has `n` dimensions to spare. -/
theorem pr_dependent_le {F : GF} {V : Type} [AddCommGroup V] [Module F V] [Fintype V] {k n : ℕ}
    (le : k + n ≤ Module.finrank F V) : (unif (Fin k → V)).pr (¬LinearIndependent F ·) ≤ 1 / F.q ^ n := by
  refine pr_not_linearIndependent_le.trans (le_of_eq_of_le ?_ (F.inv_pow_anti (Nat.le_sub_of_add_le' le)))
  rw [GF.card, Fintype.card_fin, pow_sub₀ _ F.cast_pos.ne' (by omega), ← div_eq_mul_inv, one_div_div]

/-- Dependence of matrices can be tested in polynomial time. -/
@[ptime] theorem pdec_independent_matrices {α : Type} {e : α → Tree} {F : α → GF} {k m n : α → ℕ}
    {M : ∀ a, Fin (k a) → Mat (F a) (m a) (n a)} (hF : PTime e F) (hk : PTime e k) (hm : PTime e m) (hn : PTime e n)
    (hM : PTime e M) : PDec e fun a => LinearIndependent (F a) (M a) := by
  have flat : PTime e fun a i (p : Fin (m a) × Fin (n a)) => M a i p.1 p.2 := by polytime
  refine (PDec.linearIndependent (pField_field hF) flat).congr fun a => ?_
  simp [Fintype.linearIndependent_iff, ← Matrix.ext_iff, funext_iff, Matrix.sum_apply]

variable {α : Type} [Coded α]

/-- One can compute in the vector spaces `V a`, and sample from them, in polynomial time. -/
structure Slices (F : α → GF) (V : α → Type) [∀ a, AddCommGroup (V a)] [∀ a, Module (F a) (V a)] [∀ a, Coded (V a)]
    [∀ a, Bits (V a)] [∀ a, Inhabited (V a)] : Prop where
  field : PTime enc F
  add : PAdd enc V
  smul : PTime (ext enc fun a => F a × V a) fun p => p.2.1 • p.2.2
  uniform : PUniform enc V
  blank : PTime enc fun a => (default : V a)
  written : Written V

variable {F : α → GF} {k k' : α → ℕ}
variable {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (F a) (V a)] [∀ a, Finite (V a)]
  [∀ a, Inhabited (V a)] [∀ a, Coded (V a)] [∀ a, Bits (V a)]
variable {V' : α → Type} [∀ a, AddCommGroup (V' a)] [∀ a, Module (F a) (V' a)] [∀ a, Finite (V' a)]
  [∀ a, Inhabited (V' a)] [∀ a, Coded (V' a)] [∀ a, Bits (V' a)]

omit [∀ a, Finite (V a)] in
theorem Slices.neg (h : Slices F V) : PNeg enc V :=
  have ⟨_, _, _, _, _, _⟩ := h
  ⟨.congr (f := fun p : Σ a, V a => (-1 : F p.1) • p.2) (by polytime) fun _ => (neg_one_smul ..).symm⟩

omit [∀ a, Finite (V a)] in
open scoped Matrix.Module in
theorem Slices.mix (h : Slices F V) (hk : PTime enc k) :
    PTime (ext enc fun a => GLn (F a) (k a) × (Fin (k a) → V a)) fun p => p.2.1 • p.2.2 := by
  have ⟨_, _, _, _, _, _⟩ := h
  simp only [Units.smul_def, Matrix.Module.smul_def]
  polytime

/-- Cut and both Drops have no coins. Their exact preimage samplers draw a fresh parent and correct it by a lift. -/
theorem Slices.feasible_of_lift (hV : Slices F V) (hV' : Slices F V') (hk : PTime enc k) (hk' : PTime enc k')
    {Child : α → Type} [∀ a, Fintype (Child a)] [∀ a, Coded (Child a)]
    {child : ∀ a, Child a → (Fin (k a) → V a) → Fin (k' a) → V' a}
    {lift : ∀ a, Child a → (Fin (k a) → V a) → (Fin (k' a) → V' a) → Fin (k a) → V a}
    (lifts : ∀ a u, Move.Lifts (child a u) (lift a u))
    (correct : ∀ a, (Fin (k a) → V a) → (Fin (k a) → F a) → Child a × (Fin (k' a) → F a)) (children : Listed enc Child)
    (hchild : PTime (ext enc fun a => Child a × (Fin (k a) → V a)) fun p => child p.1 p.2.1 p.2.2)
    (hlift : PTime (ext enc fun a => Child a × (Fin (k a) → V a) × (Fin (k' a) → V' a)) fun p =>
      lift p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hcorrect : PTime (ext enc fun a => (Fin (k a) → V a) × (Fin (k a) → F a)) fun p => correct p.1 p.2.1 p.2.2) :
    Move.Feasible (fun a => ⟨Unit, Child a, .pure (), fun u y _ => child a u y, fun y w _ => correct a y w⟩)
      fun _ => 0 := by
  have := hV.add
  have := hV.add.bounded
  have := hV'.add
  have := hV'.neg
  refine .of_sampler (Seed := fun a => Fin (k a) → V a) (fun a u y x => (y + lift a u y (x - child a u y), ()))
    (fun a u => .of_eq (congrArg (Law.map · (Prod.map (·, ()) id)) (lifts a u).law_eq :) le_rfl) ?_ (by efficiently)
    ⟨PTime.polyTime children, ?_, .const Unit, ?_, ?_, ?_, ?_⟩ (hV.written.arrow (.fin hk))
      (hV'.written.arrow (.fin hk'))
  all_goals dsimp +instances only; efficiently

end TensorIsomorphism
