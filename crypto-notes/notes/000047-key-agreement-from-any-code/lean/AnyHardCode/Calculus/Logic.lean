import AnyHardCode.Calculus.Sums

/-! # Conjunctions and disjunctions

The usual rules of positive logic, apart from distributivity, which needs products of shares. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι : Type} [Fintype ι] [Coded ι] {Γ Θ : Line F}

/-- A gate with a sharing of 1 is true if all its inputs are. -/
@[efficient] def spread (Ξ : Gate F ι) (A : Line F) (c : ι → F) (witness : Ξ.Shares 1 c) : A ⊢ gate Ξ fun _ => A :=
  .convert _ _ (fun d => (Law.pi fun i => A.rewrite (c i) 0 d).map fun r => join Ξ (fun _ => A) 0 r) fun v d h _ mem => by
    obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 mem
    exact holds_join ((witness.mul v).congr (by ring) fun _ => rfl) fun i => h.rewrite (Law.mem_support_pi.1 hr i)

/-- A gate with no sharing of 1 is false. The paper calls it absent. -/
@[efficient] def absent (Ξ : Gate F ι) (A : ι → Line F) (Θ : Line F) (none : ∀ s c, Ξ.Shares s c → s = 0) : gate Ξ A ⊢ Θ :=
  .convert _ _ (fun d => Θ.write (inClear d)) fun v d h _ mem => by
    obtain ⟨c, shares, -⟩ := holds_parts h
    rwa [sub_eq_zero.1 (none _ _ shares)]

/-! ## Any number of lines -/

/-- To derive a conjunction, derive each conjunct. -/
@[efficient] def each {B : ι → Line F} (d : ∀ i, Γ ⊢ B i) : Γ ⊢ ⋀ i, B i :=
  spread (.all F ι) Γ (fun _ => 1) (by simp) ≫ inGate _ fun i => d i

/-- Dropping all conjuncts but one. -/
@[efficient] def conjunct (A : ι → Line F) (i : ι) : (⋀ i, A i) ⊢ A i :=
  getInput _ (fun i => A i) i 1 fun s c h => by simp [Gate.shares_all.1 h]

open Classical in
/-- Weakening. -/
@[efficient] def disjunct (A : ι → Line F) (i : ι) : A i ⊢ ⋁ i, A i :=
  .convert _ _ (fun d => (Law.pi fun j => (A j).write 0).map fun zero => join _ (fun i => A i) 0 (Function.update zero i d))
    fun v d h _ mem => by
    obtain ⟨zero, isZero, rfl⟩ := Law.mem_support_map.1 mem
    refine holds_join (c := fun j => if j = i then v else 0) (by simp) fun j => ?_
    rcases eq_or_ne j i with rfl | ne
    · simpa using h
    · simpa [ne] using Law.mem_support_pi.1 isZero j

/-- Case analysis. -/
@[efficient] def byCases {A : ι → Line F} (d : ∀ i, A i ⊢ Θ) : (⋁ i, A i) ⊢ Θ := (inGate _ fun i => d i) ≫ contract ι Θ

/-! ## Two lines -/

/-- The conjunction of two lines. -/
@[efficient] abbrev Line.and (A B : Line F) : Line F := ⋀ b, cond b A B

/-- The disjunction of two lines. -/
@[efficient] abbrev Line.or (A B : Line F) : Line F := ⋁ b, cond b A B

@[inherit_doc] scoped infixl:35 " ⋏ " => Line.and
@[inherit_doc] scoped infixl:32 " ⋎ " => Line.or

variable {A A' B B' : Line F}

def both (d : Γ ⊢ A) (d' : Γ ⊢ B) : Γ ⊢ A ⋏ B :=
  each fun b => Derivation.onBool (fun _ => Γ) (cond · A B) d d' b

def either (d : A ⊢ Θ) (d' : B ⊢ Θ) : A ⋎ B ⊢ Θ :=
  byCases fun b => Derivation.onBool (cond · A B) (fun _ => Θ) d d' b

efficient both by
  clear hΓ
  have := hd.source
  polytime

efficient either by
  clear hΘ
  have := hd.target
  polytime

@[efficient] def left : A ⋏ B ⊢ A := conjunct (cond · A B) true
@[efficient] def right : A ⋏ B ⊢ B := conjunct (cond · A B) false
@[efficient] def inLeft : A ⊢ A ⋎ B := disjunct (cond · A B) true
@[efficient] def inRight : B ⊢ A ⋎ B := disjunct (cond · A B) false

/-- Two derivations side by side in a conjunction. -/
@[efficient] def inAnd (d : A ⊢ A') (d' : B ⊢ B') : A ⋏ B ⊢ A' ⋏ B' :=
  inGate _ fun b => Derivation.onBool (cond · A B) (cond · A' B') d d' b

/-- Two derivations side by side in a disjunction. -/
@[efficient] def inOr (d : A ⊢ A') (d' : B ⊢ B') : A ⋎ B ⊢ A' ⋎ B' :=
  inGate _ fun b => Derivation.onBool (cond · A B) (cond · A' B') d d' b

/-- The writings of the two conjuncts. -/
def partsOfAnd (A B : Line F) (d : (A ⋏ B).Data) : A.Data × B.Data := (part d true, part d false)

efficient partsOfAnd by
  exact PTree.node (part.efficient (.const Bool) hd (.const true)) (part.efficient (.const Bool) hd (.const false))

/-- An inference from two lines that Bob could make by himself. -/
@[efficient] def convertPair (A B C : Line F) (f : A.Data → B.Data → C.Data)
    (holds : ∀ v d d', A.Holds v d → B.Holds v d' → C.Holds v (f d d')) : A ⋏ B ⊢ C :=
  .convert _ _ (fun d => C.rewrite 1 (inClear d) (f (partsOfAnd A B d).1 (partsOfAnd A B d).2)) fun v d h _ mem => by
    obtain ⟨c, same, parts⟩ := holds_parts h
    simp only [Gate.shares_all.1 same] at parts
    exact (holds _ _ _ (parts true) (parts false)).rewrite mem

end AnyHardCode
