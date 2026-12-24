import NoisyXor.Notions
import Shared.Probability.Basic

/-! # Tuples in a product of disjoint sets

If each position of a tuple is confined to a set of its own, then the positions are distinct anyway. So the two models of
tuples agree there, and the positions are independent and uniform on their sets. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography

variable {k : ℕ} {X Y B : Type}

theorem pr_joint_fst (pub : Law X) (out : X → Law Y) (E : X → Prop) : ((joint pub out).pr fun p => E p.1) = pub.pr E := by
  classical
  rw [joint, Law.pr_bind, Law.pr_eq pub E]
  exact pub.ex_congr fun x => by by_cases hx : E x <;> simp [hx]

theorem joint_cond_fst {pub : Law X} (out : X → Law Y) {E : X → Prop} (h : 0 < pub.pr E) :
    ((joint pub out).cond fun p => E p.1) = joint (pub.cond E) out := Law.ext' fun φ => by
  classical
  rw [Law.ex_cond (h.trans_eq (pr_joint_fst pub out E).symm), pr_joint_fst, joint, joint, Law.ex_bind, Law.ex_bind,
    Law.ex_cond h]
  exact congrArg (· / _) (pub.ex_congr fun x => by by_cases hx : E x <;> simp [hx])

variable [Finite X] [Nonempty X]

section
variable {C : Fin k → X → Prop} (disjoint : ∀ l l' a, C l a → C l' a → l = l') (model : Positions)
include disjoint

omit [Finite X] [Nonempty X] in
theorem injective_and_mem : (fun a : Fin k → X => Function.Injective a ∧ ∀ l, C l (a l)) = fun a => ∀ l, C l (a l) :=
  funext fun a => propext (and_iff_right_of_imp fun h l l' same => disjoint l l' (a l) (h l) (same ▸ h l'))

theorem prod_le_pr_tuple : ∏ l, (unif X).pr (C l) ≤ (model.tuple k X).pr fun a => ∀ l, C l (a l) := by
  rw [← Law.pr_pi_forall (fun _ => unif X), ← unif_pi]
  cases model
  · exact le_rfl
  · have split := (unif (Fin k → X)).pr_mul_pr_cond Function.Injective fun a => ∀ l, C l (a l)
    rw [injective_and_mem disjoint] at split
    exact split.ge.trans (mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _))

theorem tuple_cond (nonempty : ∀ l, 0 < (unif X).pr (C l)) :
    ((model.tuple k X).cond fun a => ∀ l, C l (a l)) = Law.pi fun l => (unif X).cond (C l) := by
  have pos : 0 < (unif (Fin k → X)).pr fun a => ∀ l, C l (a l) := by
    rw [unif_pi, Law.pr_pi_forall]
    exact Finset.prod_pos fun l _ => nonempty l
  rw [← Law.pi_cond nonempty, ← unif_pi]
  cases model
  · rfl
  · rw [Positions.tuple, Law.cond_cond (by rwa [injective_and_mem disjoint]), injective_and_mem disjoint]

end

/-! ## A set of positions inside one block -/

variable [Fintype B] [Finite Y] [Nonempty Y] (e : B × Y ≃ X) (h : B) (I : Finset Y)

/-- The position `a` lies in block `h`, at one of the places `I`. -/
def InBlock (a : X) : Prop := (e.symm a).1 = h ∧ (e.symm a).2 ∈ I

theorem pr_inBlock : (unif X).pr (InBlock e h I) = 1 / Fintype.card B * (unif Y).pr (· ∈ I) := by
  have : Nonempty B := ⟨h⟩
  rw [← pr_unif_eq h, ← Law.pr_prod_and, unif_prod_unif]
  exact pr_unif_equiv e.symm fun p => p.1 = h ∧ p.2 ∈ I

theorem cond_inBlock (nonempty : 0 < (unif Y).pr (· ∈ I)) :
    (unif X).cond (InBlock e h I) = ((unif Y).cond (· ∈ I)).map fun v => e (h, v) := by
  have : Nonempty B := ⟨h⟩
  have pos : 0 < (unif B).pr (· = h) := pr_unif_pos ⟨h, rfl⟩
  rw [← law_bijective e.bijective, law, Law.cond_map, ← unif_prod_unif]
  simp only [InBlock, Equiv.symm_apply_apply]
  rw [Law.prod_cond pos nonempty, Law.prod, Law.bind_map]
  refine (Law.bind_congr_support _ fun h' hh => ?_).trans (Law.bind_const ((unif B).cond (· = h)) _)
  obtain rfl : h' = h := ((Law.mem_support_cond pos).1 hh).2
  rfl

end NoisyXor.Parities
