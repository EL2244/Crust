import SymmetricActions.Protocol.Lines

/-! # The products of two shares

Every rule is a quadratic map of the shares. So Bob first obtains all products of two shares, each split at every point. These
*terms* form a line, the square of the formula. The new shares are sums of terms, and the parties find out which by Gaussian
elimination. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {V : Type} [Fintype V] [Coded V]

/-- The variables of a derivation, with their claims. One of them is the secret. -/
structure Variables (n : ℕ) (V : Type) where
  claim : V → Claim n
  secret : V

/-- A product of two variables, or a part of one. -/
abbrev Term (n : ℕ) (V : Type) : Type := Leaf n (V × V)

/-- The sums of terms that have the coefficients `M`. -/
def combine (M : V × Term n V → F2) (d : Term n V → F2) (z : V) : F2 := ∑ t, M (z, t) * d t

namespace Variables
variable (vars : Variables n V) (E E' : List (List V))

/-- A product is held under the claim of its first factor. -/
def termClaim (t : Term n V) : Claim n := t.2.elim (vars.claim t.1.1) (insert · (vars.claim t.1.1))

/-- The products form a symmetric matrix whose columns solve the equations. -/
def square : Line n (V × V) where
  claim := vars.termClaim
  secret := [((vars.secret, vars.secret), none)]
  equations := (allOf (V × V)).map (fun k => [(k, none), ((k.2, k.1), none)]) ++
    (allOf V).flatMap fun y => E.map fun q => q.map fun x => ((x, y), none)

theorem solves_square_iff (d : Term n V → F2) : Solves (vars.square E).equations d ↔
    (∀ x y, d ((x, y), none) = d ((y, x), none)) ∧ ∀ y, Solves E fun x => d ((x, y), none) := by
  have eq : ∀ a b : F2, a + (b + 0) = 0 ↔ a = b := by decide
  rw [square, solves_append]
  simp only [Solves, List.forall_mem_map, List.forall_mem_flatMap, mem_allOf, true_implies, Prod.forall, total_cons,
    total_nil, total_map, eq]

/-- The claim `τ` is trivial, or part of the claim of the term, or part of the quotient of the claims of its factors. -/
def Follows (τ : Claim n) (t : Term n V) : Prop :=
  (∀ l ∈ τ, l.1 = l.2) ∨ τ ⊆ vars.termClaim t ∨
    t.2 = none ∧ ∀ l ∈ τ, ∃ o, (o, l.1) ∈ vars.claim t.1.1 ∧ (o, l.2) ∈ vars.claim t.1.2

/-- The coefficients `M` turn the terms of the formula `E` into a sharing of the same secret for the formula `E'`. -/
structure Justifies (M : V × Term n V → F2) : Prop where
  follows : ∀ z t, ¬vars.Follows (vars.claim z) t → M (z, t) = 0
  maps : ∀ s d, (vars.square E).IsSharing s d → Solves E' (combine M d) ∧ combine M d vars.secret = s

/-! ## This is a linear system in the coefficients -/

variable [DecidableEq V]

/-- These sharings span all sharings of the square. -/
def generator (i : Term n V) : Term n V → F2 := project (vars.square E).system (Pi.single i 1)

theorem isSharing_generator (i : Term n V) :
    (vars.square E).IsSharing (total (vars.square E).secret (vars.generator E i)) (vars.generator E i) :=
  (Line.isSharing_iff _).2 ⟨solves_project _ _, rfl⟩

theorem eq_sum_generator {s : F2} {d : Term n V → F2} (h : (vars.square E).IsSharing s d) {f : (Term n V → F2) → F2}
    (add : ∀ d d', f (d + d') = f d + f d') : f d = ∑ i, f (vars.generator E i) * d i :=
  (congrArg f ((Line.isSharing_iff _).1 h).1.project_eq).symm.trans
    (additive_eq_sum (f := fun r => f (project (vars.square E).system r)) (by simp [project_add, add]) d)

/-- There is one condition for each coefficient, and one for each generator and each equation of `E'` or the secret. -/
abbrev Condition (n : ℕ) (E' : List (List V)) : Type := (V × Term n V) ⊕ (Option (Fin E'.length) × Term n V)

open Classical in
/-- The side of each condition that is linear in the coefficients. -/
def leftSide (M : V × Term n V → F2) : Condition n E' → F2 :=
  Sum.elim (fun k => if vars.Follows (vars.claim k.1) k.2 then 0 else M k)
    fun k => total (k.1.elim [vars.secret] fun j => E'[j.1]) (combine M (vars.generator E k.2))

/-- The constant side of each condition. -/
def rightSide : Condition n E' → F2 :=
  Sum.elim (fun _ => 0) fun k => if k.1 = none then total (vars.square E).secret (vars.generator E k.2) else 0

theorem leftSide_add (M M' : V × Term n V → F2) (k : Condition n E') :
    vars.leftSide E E' (M + M') k = vars.leftSide E E' M k + vars.leftSide E E' M' k := by
  have add (d) : combine (M + M') d = combine M d + combine M' d := funext fun z => by
    simp [combine, add_mul, Finset.sum_add_distrib]
  rcases k with k | k
  · by_cases h : vars.Follows (vars.claim k.1) k.2 <;> simp [leftSide, h]
  · simp [leftSide, add]

theorem justifies_iff (M : V × Term n V → F2) : vars.Justifies E E' M ↔ vars.leftSide E E' M = vars.rightSide E E' := by
  refine ⟨fun h => funext ?_, fun h => ⟨fun z t no => ?_, fun s d hd => ?_⟩⟩
  · rintro (k | ⟨_ | j, i⟩)
    · simpa [leftSide, rightSide] using h.follows k.1 k.2
    · simpa [leftSide, rightSide] using (h.maps _ _ (vars.isSharing_generator E i)).2
    · exact (h.maps _ _ (vars.isSharing_generator E i)).1 _ (List.getElem_mem _)
  · simpa [leftSide, rightSide, no] using congrFun h (.inl (z, t))
  have add (d d') : combine M (d + d') = combine M d + combine M d' := funext fun z => by
    simp [combine, mul_add, Finset.sum_add_distrib]
  have expand (j : Option (Fin E'.length)) : total (j.elim [vars.secret] fun j => E'[j.1]) (combine M d) =
      ∑ i, vars.rightSide E E' (.inr (j, i)) * d i :=
    h ▸ vars.eq_sum_generator E hd (f := fun d => total _ (combine M d)) (by simp [add])
  refine ⟨List.forall_mem_iff_getElem.2 fun j lt => (expand (some ⟨j, lt⟩)).trans (by simp [rightSide]), ?_⟩
  rw [← hd.secret, vars.eq_sum_generator E hd (total_add _)]
  simpa [rightSide] using expand none

end Variables
end SymmetricActions.Cards
