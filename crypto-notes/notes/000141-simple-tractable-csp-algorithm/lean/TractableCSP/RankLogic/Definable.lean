import TractableCSP.RankLogic.Definitions
import TractableCSP.RankLogic.Ranks

/-!
# Definable properties

We do not write formulas by hand. A property is *definable* if some formula expresses it, and the rules of this file build
the formula from the shape of the property. Besides the connectives and quantifiers, they cover finite conjunctions and
disjunctions, fixed points, and the solvability of linear systems that are made of finitely many definable blocks.
-/

noncomputable section
namespace TractableCSP.RankLogic
open Function Sum

/-- A property of a finite structure and of values for the variables in X. -/
abbrev Query (σ : Vocabulary) (X : Type) := ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → (X → V) → Prop

variable {σ : Vocabulary} {X Y ι : Type} {Q Q' : Query σ X}

/-- Some formula expresses the property, under any names for its variables. -/
def Definable (Q : Query σ X) : Prop :=
  ∀ (Y : Type) (name : X → Y), ∃ φ : Formula σ Y,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (M : σ.Structure V) (a : Y → V), φ.Holds M a ↔ Q V M fun x => a (name x)

namespace Definable

theorem congr (h : Definable Q) (same : ∀ V [Fintype V] [DecidableEq V] M a, Q V M a ↔ Q' V M a) : Definable Q' :=
  fun Y name => (h Y name).imp fun _ holds V _ _ M a => (holds V M a).trans (same V M _)

theorem rename (h : Definable Q) (f : X → Y) : Definable fun V _ _ M (a : Y → V) => Q V M fun x => a (f x) :=
  fun _ name => h _ fun x => name (f x)

/-! ## First-order logic -/

theorem rel {n : ℕ} (R : σ.Relations n) (x : Fin n → X) : Definable fun _ _ _ M a => M.RelMap R fun i => a (x i) :=
  fun _ name => ⟨.rel R fun i => name (x i), fun _ _ _ _ _ => Iff.rfl⟩

theorem eq (x y : X) : Definable (σ := σ) fun _ _ _ _ a => a x = a y :=
  fun _ name => ⟨.eq (name x) (name y), fun _ _ _ _ _ => Iff.rfl⟩

theorem not (h : Definable Q) : Definable fun V _ _ M a => ¬ Q V M a := fun Y name =>
  let ⟨φ, holds⟩ := h Y name
  ⟨φ.not, fun V _ _ M a => not_congr (holds V M a)⟩

theorem and (h : Definable Q) (h' : Definable Q') : Definable fun V _ _ M a => Q V M a ∧ Q' V M a := fun Y name =>
  let ⟨φ, holds⟩ := h Y name
  let ⟨φ', holds'⟩ := h' Y name
  ⟨φ.and φ', fun V _ _ M a => and_congr (holds V M a) (holds' V M a)⟩

theorem imp (h : Definable Q) (h' : Definable Q') : Definable fun V _ _ M a => Q V M a → Q' V M a :=
  (h.and h'.not).not.congr fun _ _ _ _ _ => by simp

theorem or (h : Definable Q) (h' : Definable Q') : Definable fun V _ _ M a => Q V M a ∨ Q' V M a :=
  (h.not.imp h').congr fun _ _ _ _ _ => Classical.or_iff_not_imp_left.symm

theorem iff (h : Definable Q) (h' : Definable Q') : Definable fun V _ _ M a => Q V M a ↔ Q' V M a :=
  ((h.imp h').and (h'.imp h)).congr fun _ _ _ _ _ => iff_iff_implies_and_implies.symm

section
variable {Q : ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → (X → V) → V → Prop}

theorem ex (h : Definable fun V _ _ M (a : Option X → V) => Q V M (fun x => a (some x)) (a none)) :
    Definable fun V _ _ M a => ∃ v, Q V M a v := fun Y name =>
  let ⟨φ, holds⟩ := h (Option Y) (Option.map name)
  ⟨φ.ex, fun V _ _ M _ => exists_congr fun _ => holds V M _⟩

theorem all (h : Definable fun V _ _ M (a : Option X → V) => Q V M (fun x => a (some x)) (a none)) :
    Definable fun V _ _ M a => ∀ v, Q V M a v :=
  (ex (Q := fun V _ _ M a v => ¬ Q V M a v) h.not).not.congr fun _ _ _ _ _ => by simp

end

theorem const (P : Prop) : Definable (σ := σ) (X := X) fun _ _ _ _ _ => P := by
  have always : Definable (σ := σ) (X := X) fun V _ _ _ _ => ∀ v : V, v = v := all (eq none none)
  by_cases holds : P
  · exact always.congr fun _ _ _ _ _ => by simp [holds]
  · exact always.not.congr fun _ _ _ _ _ => by simp [holds]

theorem finiteOr [Finite ι] {Q : ι → Query σ X} (h : ∀ i, Definable (Q i)) :
    Definable fun V _ _ M a => ∃ i, Q i V M a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Definable fun V _ _ M a => ∃ i ∈ s, Q i V M a by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const False
  | insert i s _ ih => simpa using (h i).or ih

theorem finiteAnd [Finite ι] {Q : ι → Query σ X} (h : ∀ i, Definable (Q i)) :
    Definable fun V _ _ M a => ∀ i, Q i V M a :=
  (finiteOr fun i => (h i).not).not.congr fun _ _ _ _ _ => by simp

/-- A case distinction on the outcomes of finitely many definable tests. -/
theorem cases [Finite ι] {test : ι → Query σ X} (tests : ∀ i, Definable (test i)) {Q : (ι → Prop) → Query σ X}
    (h : ∀ outcome, Definable (Q outcome)) : Definable fun V _ _ M a => Q (fun i => test i V M a) V M a :=
  (finiteOr fun outcome => (finiteAnd fun i => (const (outcome i)).iff (tests i)).and (h outcome)).congr
    fun V _ _ M a => by simp only [← eq_iff_iff, ← funext_iff, exists_eq_left]

section
variable {n : ℕ} {Q : ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → (X → V) → (Fin n → V) → Prop}

theorem exTuple (h : Definable fun V _ _ M (a : X ⊕ Fin n → V) => Q V M (fun x => a (inl x)) fun i => a (inr i)) :
    Definable fun V _ _ M a => ∃ y, Q V M a y := by
  induction n generalizing X with
  | zero => exact (h.rename (Sum.elim id Fin.elim0)).congr fun V _ _ M a =>
      ⟨fun holds => ⟨_, holds⟩, fun ⟨y, holds⟩ => (congrArg (Q V M a) (Subsingleton.elim y _)).mp holds⟩
  | succ n ih =>
    simp only [Fin.exists_fin_succ_pi]
    refine ex (ih ((h.rename (Sum.elim (inl ∘ some) (Fin.cons (inl none) inr))).congr fun V _ _ M a => ?_))
    exact iff_of_eq (congrArg (Q V M _) (funext fun i => Fin.cases rfl (fun _ => rfl) i))

theorem allTuple (h : Definable fun V _ _ M (a : X ⊕ Fin n → V) => Q V M (fun x => a (inl x)) fun i => a (inr i)) :
    Definable fun V _ _ M a => ∀ y, Q V M a y :=
  (exTuple (Q := fun V _ _ M a y => ¬ Q V M a y) h.not).not.congr fun _ _ _ _ _ => by simp

end

/-! ## Fixed points and ranks -/

theorem fixedPoint {n : ℕ} {Q : Query (σ.add n) (Fin n)} (h : Definable Q) :
    Definable fun V _ _ (M : σ.Structure V) x => ∃ stage, x ∈ (fun S => S ∪ {y | Q V (expand M S) y})^[stage] ∅ := by
  intro Y name
  obtain ⟨φ, holds⟩ := h (Y ⊕ Fin n) inr
  refine ⟨.ifp n φ name, fun V _ _ M a => ?_⟩
  simp only [Formula.Holds, holds V]
  rfl

variable {p : ℕ} {E U R C : Type} [Finite R] [Fintype C] [DecidableEq C]

theorem sameRank (prime : p.Prime) {Q Q' : Query σ (X ⊕ R ⊕ C)} (h : Definable Q) (h' : Definable Q') :
    Definable fun V _ _ M a => rankMod p (fun row column => Q V M (Sum.elim a (Sum.elim row column))) =
      rankMod p (fun row column => Q' V M (Sum.elim a (Sum.elim row column))) := by
  intro Y name
  -- Number the variables of the rows and of the columns.
  obtain ⟨m, ⟨r⟩⟩ := Finite.exists_equiv_fin R
  obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin C
  obtain ⟨φ, holds⟩ := h _ (Sum.map name (Sum.map r c))
  obtain ⟨φ', holds'⟩ := h' _ (Sum.map name (Sum.map r c))
  refine ⟨.sameRank p prime m n φ φ', fun V _ _ M a => ?_⟩
  have rows : Surjective fun x : Fin m → V => x ∘ r := r.bijective.comp_right.surjective
  have columns : Surjective fun x : Fin n → V => x ∘ c := c.bijective.comp_right.surjective
  refine Eq.congr (rankMod_repeat prime rows columns fun _ _ => ?_) (rankMod_repeat prime rows columns fun _ _ => ?_)
  · simp only [holds V, Sum.elim_map, comp_def]
  · simp only [holds' V, Sum.elim_map, comp_def]

end Definable

/-- Proves that a property is definable by following its connectives and quantifiers, down to equations between variables
and to the given facts. -/
macro "first_order" "[" facts:term,* "]" : tactic => `(tactic| repeat' with_reducible first
  | exact Definable.const _ | exact Definable.eq _ _ $[| exact $facts]*
  | apply Definable.not | apply Definable.and | apply Definable.or | apply Definable.iff | apply Definable.imp
  | apply Definable.ex | apply Definable.all | apply Definable.exTuple | apply Definable.allTuple
  | refine Definable.finiteOr fun _ => ?_ | refine Definable.finiteAnd fun _ => ?_)

/-! ## Systems that are made of blocks

The rows and columns of a definable matrix are tuples of elements. If there are two elements, then a tuple can also name one
of finitely many blocks, by the equations that hold between some extra entries. -/

variable {V E U R C : Type} {p : ℕ}

/-- Reads a block and a shorter tuple from a tuple. -/
def readBlock [Nonempty E] (x : Option E ⊕ R → V) : E × (R → V) :=
  (Classical.epsilon fun e => x (inl (some e)) = x (inl none), fun i => x (inr i))

theorem readBlock_surjective [Nonempty E] [Nontrivial V] : Surjective (readBlock : (Option E ⊕ R → V) → E × (R → V)) := by
  classical
  intro (e, x)
  obtain ⟨u, v, distinct⟩ := exists_pair_ne V
  refine ⟨Sum.elim (Option.elim · v fun e' => if e' = e then v else u) x, Prod.ext ?_ rfl⟩
  simp [readBlock, distinct, Classical.epsilon_singleton]

/-- **If each block of a linear system is definable, then so is its solvability modulo p,** on structures that have at
least two elements. -/
theorem Definable.solvable [Finite E] [Nonempty E] [Fintype U] [Finite R] [Fintype C] [DecidableEq C] (prime : p.Prime)
    (occurs : ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → (X → V) → E × (R → V) → U × (C → V) → Prop)
    (one : ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → (X → V) → E × (R → V) → Prop)
    (left : ∀ e u, Definable fun V _ _ M (a : X ⊕ R ⊕ C → V) =>
      occurs V M (fun x => a (inl x)) (e, fun i => a (inr (inl i))) (u, fun j => a (inr (inr j))))
    (right : ∀ e, Definable fun V _ _ M (a : X ⊕ R → V) => one V M (fun x => a (inl x)) (e, fun i => a (inr i))) :
    Definable fun V _ _ M a => Nontrivial V → SolvableMod p (occurs V M a) (one V M a) := by
  classical
  -- With any definable further column, the whole matrix is definable: distinguish cases by the blocks of row and column.
  have matrix (last : ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → (X → V) → E × (R → V) → Prop)
      (h : ∀ e, Definable fun V _ _ M (a : X ⊕ R → V) => last V M (fun x => a (inl x)) (e, fun i => a (inr i))) :
      Definable fun V _ _ M (a : X ⊕ (Option E ⊕ R) ⊕ (Option (Option U) ⊕ C) → V) =>
        let row := readBlock fun i => a (inr (inl i))
        let column := readBlock fun j => a (inr (inr j))
        column.1.elim (last V M (a ∘ inl) row) fun u => occurs V M (a ∘ inl) row (u, column.2) := by
    have block (e : E) (u : Option U) :
        Definable fun V _ _ M (a : X ⊕ (Option E ⊕ R) ⊕ (Option (Option U) ⊕ C) → V) =>
          let row := (e, fun i => a (inr (inl (inr i))))
          u.elim (last V M (a ∘ inl) row) fun u => occurs V M (a ∘ inl) row (u, fun j => a (inr (inr (inr j)))) :=
      match u with
      | none => (h e).rename (Sum.map id (inl ∘ inr))
      | some u => (left e u).rename (Sum.map id (Sum.map inr inr))
    exact Definable.cases (fun e => .eq (inr (inl (inl (some e)))) (inr (inl (inl none)))) fun rowTests =>
      Definable.cases (fun u => .eq (inr (inr (inl (some u)))) (inr (inr (inl none)))) fun columnTests =>
        block (Classical.epsilon rowTests) (Classical.epsilon columnTests)
  have two : Definable (σ := σ) (X := X) fun V _ _ _ _ => Nontrivial V := by
    simp only [nontrivial_iff, ne_eq]
    first_order []
  refine (two.imp (.sameRank prime (matrix (fun _ _ _ _ _ _ => False) fun _ => .const _) (matrix one right))).congr
    fun V _ _ M a => forall_congr' fun _ => ?_
  -- These are the two matrices of the rank test, with repeated rows and columns.
  have forget : Surjective fun c : Option U × (C → V) => c.1.map (·, c.2) := fun
    | none => ⟨(none, Classical.arbitrary _), rfl⟩
    | some (u, x) => ⟨(some u, x), rfl⟩
  rw [solvableMod_iff_rank prime]
  apply Eq.congr <;> exact rankMod_repeat prime readBlock_surjective (forget.comp readBlock_surjective) fun _ _ => by
    simp only [comp_apply, Option.elim_map]
    rfl

end TractableCSP.RankLogic
