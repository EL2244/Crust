import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorAtPrescribedCut
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PolynomialsInSymbols
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.TreeOfQuadraticGenerators

/-! # Forests

Definitions 23.6 and 23.9 and Lemma 23.10. A forest fixes from the start how every table will be opened. A vertex stands
for a table, and its children stand for the tables of the quadratic generator that outputs it. The vertices at some
depth are drawn at random and the others are computed from them. Then every root looks uniform
(`Forest.root_indist_uniform`), and can be opened again and again down to that depth.

The vertices have the type `Forest.Node`. They have nothing to do with the nodes `Nd` of the set system. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

/-- A class of vertices is a root class and the string of the roles along the path. -/
abbrev NodeClass (Rc Ty : Type) : Type := Rc × List (Role Ty)

/-- No class in the multiset occurs twice or lies below another. The symbols of a monomial with such a multidegree can
be opened with different sources, and so can their descendants. -/
def Antichain {Rc Ty : Type} (T : Multiset (NodeClass Rc Ty)) : Prop :=
  T.Pairwise fun c c' => ¬(c.1 = c'.1 ∧ (c.2 <+: c'.2 ∨ c'.2 <+: c.2))

/-- **Definition 23.6,** a forest over the generator family `L`, with the roots `Rt` and the root classes `Rc`. The
generator that opens a vertex is given by the source of its class, its own name, and its cut. -/
structure Forest (L : CutLaw σ Src Ty Cmp) (Rt Rc : Type) : Type where
  /-- The class of a root. -/
  cls : Rt → Rc
  /-- The window of a root. -/
  rootWin : Rt → Finset X
  /-- The prescribed cut of a root, if it has one. -/
  rootCut : Rt → Option (Finset X)
  /-- The name of a vertex. -/
  name : Rt × List (Role Ty × Cmp) → C.Area → C.Chunk
  /-- The source of the generators at the vertices of a class. -/
  src : NodeClass Rc Ty → Src
  /-- The region code in which the names of a class give their cuts. -/
  code : NodeClass Rc Ty → C.Region

namespace Forest
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc : Type} (F : Forest L Rt Rc)

/-- A vertex is a root and a path. Each step of the path chooses a role in the generator and a component of that
role. -/
abbrev Node (_ : Forest L Rt Rc) : Type := Rt × List (Role Ty × Cmp)

/-- The class of a vertex forgets the components along its path, and keeps only the class of its root. -/
def cl (ν : F.Node) : NodeClass Rc Ty := (F.cls ν.1, ν.2.map Prod.fst)

/-- The cut at which a vertex is opened. A root may have a prescribed cut, and otherwise the cut is the set of the name
of the vertex in the region code of its class. -/
noncomputable def cut (ν : F.Node) : Finset X :=
  ((if ν.2 = [] then F.rootCut ν.1 else none).getD (σ.coded true (F.code (F.cl ν)) (F.name ν)))

/-- The generators at the vertices below the root `r`. -/
noncomputable def tree (r : Rt) : QTree X Ty (Role Ty × Cmp) :=
  ⟨Prod.fst, fun β => L.win (F.src (F.cl (r, β))) (F.name (r, β)) (F.cut (r, β))⟩

/-- The window of a vertex is that of its root together with the windows of all the steps on its path. -/
noncomputable def win (ν : F.Node) : Finset X := F.rootWin ν.1 ∪ (F.tree ν.1).ta ν.2

/-- The vertices as a set of symbols. -/
noncomputable def symbols : Symbols X F.Node (NodeClass Rc Ty) := ⟨F.win, F.cl⟩

/-- The child of a vertex for a role and a component. -/
def child (ν : F.Node) (c : Role Ty × Cmp) : F.Node := (ν.1, ν.2 ++ [c])

omit [Fintype X] in
/-- Windows grow along paths. -/
theorem _root_.Pke.IndependentFactors.QTree.ta_subset_append {Pr Co : Type} (T : QTree X Pr Co) (β β' : List Co) :
    T.ta β ⊆ T.ta (β ++ β') := by
  induction β generalizing T with
  | nil => simp
  | cons γ β ih => exact Finset.union_subset_union_right (ih _)

/-- A child has the window of its parent together with its own window in the parent's generator. -/
theorem win_child (ν : F.Node) (c) :
    F.win (F.child ν c) = F.win ν ∪ L.win (F.src (F.cl ν)) (F.name ν) (F.cut ν) c := by
  simp [win, child, QTree.ta_append_singleton, tree, Finset.union_assoc]

/-- The class of a child is that of its parent with one more role. -/
theorem cl_child (ν : F.Node) (c) : F.cl (F.child ν c) = ((F.cl ν).1, (F.cl ν).2 ++ [c.1]) := by
  simp [cl, child]

variable [Fintype Ty] [Fintype Cmp]

/-- The role sum of a vertex is the sum of its children with the role `ρ`. It is the first summand of the generator
(`none`) or one factor of one of its products. -/
noncomputable def word (ν : F.Node) (ρ : Role Ty) : Poly X F.Node := ∑ w, MvPolynomial.X (F.child ν (ρ, w))

/-- The opened form of a vertex is the quadratic generator applied to its children. -/
noncomputable def opened (ν : F.Node) : Poly X F.Node :=
  F.word ν none + ∑ ty, F.word ν (some (ty, 0)) * F.word ν (some (ty, 1))

/-- The opened form is `Quadratic.value` at the symbols of the children. -/
theorem opened_eq_value (ν : F.Node) :
    F.opened ν = Quadratic.value Prod.fst fun c => MvPolynomial.X (F.child ν c) := by
  simp only [opened, word, Quadratic.value, Quadratic.total, Finset.sum_filter, Fintype.sum_prod_type_right,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The relation of the vertex holds for the tables `val`: its table is the value of its opened form. -/
def Opens (val : F.Node → Table X) (ν : F.Node) : Prop := val ν = eval val (F.opened ν)

/-- **Definition 23.9.** A key of depth `e` for the root `r` has a table for each vertex at that depth, blind to its
window. -/
abbrev Key (e : ℕ) (r : Rt) : Type := ∀ α : Fin e → Role Ty × Cmp, Bl (F.win (r, .ofFn α))

variable {e s : ℕ} {ε : ℝ}

/-- The table that a key gives to a path of length `e`. Other paths get zero. -/
noncomputable def leaf {r : Rt} (a : F.Key e r) (β : List (Role Ty × Cmp)) : Table X :=
  if h : β.length = e then a fun i => β[i.1] else 0

/-- The tables that keys assign to the vertices, computed upward from depth `e`. Deeper vertices get zero. -/
noncomputable def value (k : ∀ r, F.Key e r) (ν : F.Node) : Table X :=
  Quadratic.tower Prod.fst (e - ν.2.length) fun α => F.leaf (k ν.1) (ν.2 ++ .ofFn α)

omit [Fintype Ty] [Fintype Cmp] in
/-- At a path of length `e`, `leaf` looks up the key. -/
theorem leaf_ofFn {r : Rt} (a : F.Key e r) (α : Fin e → Role Ty × Cmp) : F.leaf a (.ofFn α) = a α := by
  rw [leaf, dite_eq_left List.length_ofFn]
  congr with i <;> simp

omit [Fintype Ty] [Fintype Cmp] in
/-- The tables of a key are blind to the windows of their vertices. -/
theorem leaf_mem {r : Rt} (a : F.Key e r) (β : List (Role Ty × Cmp)) : F.leaf a β ∈ Bl (F.win (r, β)) := by
  by_cases h : β.length = e
  · obtain ⟨α, rfl⟩ : ∃ α : Fin e → _, List.ofFn α = β := h ▸ ⟨_, List.ofFn_get β⟩
    exact F.leaf_ofFn a α ▸ (a α).2
  · rw [leaf, dite_eq_right h]
    exact zero_mem _

/-- The definition of `value`, for a vertex that is `d` steps above the leaves. -/
theorem value_eq (k : ∀ r, F.Key e r) {ν : F.Node} {d : ℕ} (h : e - ν.2.length = d) :
    F.value k ν = Quadratic.tower Prod.fst d fun α => F.leaf (k ν.1) (ν.2 ++ .ofFn α) := h ▸ rfl

/-- **Lemma 23.10(a).** The table at every vertex is blind to its window. -/
theorem valid_value (k : ∀ r, F.Key e r) : F.symbols.Valid (F.value k) := fun ν =>
  Quadratic.tower_mem_Bl fun _ => Bl.mono (F.leaf_mem (k ν.1) _)
    (Finset.union_subset_union_right ((F.tree ν.1).ta_subset_append ..))

/-- **Lemma 23.10(b).** The relation of every vertex above the leaves holds. -/
theorem opens_value (k : ∀ r, F.Key e r) {ν : F.Node} (h : ν.2.length < e) : F.Opens (F.value k) ν := by
  have below (c) := F.value_eq k (ν := F.child ν c) (d := e - (ν.2.length + 1)) (by simp [child])
  have step : F.value k ν = Quadratic.value Prod.fst fun c => F.value k (F.child ν c) := by
    rw [F.value_eq k (d := e - (ν.2.length + 1) + 1) (by omega), _root_.funext below]
    simp [Quadratic.tower, child]
  simp only [Opens, step, opened_eq_value, Quadratic.map_value, eval_X]

/-- The table at a vertex depends only on the key of its root, a form of Lemma 23.10(c). -/
theorem value_congr {k k' : ∀ r, F.Key e r} {ν : F.Node} (h : k ν.1 = k' ν.1) : F.value k ν = F.value k' ν := by
  rw [value, value, h]

open Classical in
/-- **Lemma 23.10(d).** If the generator family is secure and the key of a root is uniform, then the table at that root
looks uniform. -/
theorem root_indist_uniform (h : L.Holds s ε) (k : ∀ r, F.Key e r) (r : Rt) :
    (law fun a : F.Key e r => F.value (Function.update k r a) (r, [])) ≈[s,
      (Fintype.card (Role Ty × Cmp) + 1) ^ e * ε] law fun t : Bl (F.rootWin r) => (t : Table X) := by
  have holds : (F.tree r).Holds e s ε := fun β _ => h _ _ _
  have := (holds.tower_indist (F.rootWin r)).mono le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (QTree.sum_pow_le ..)) (h (F.src (F.cl (r, []))) (F.name (r, [])) ∅).nonneg)
  simp only [value, Function.update_self, List.nil_append, leaf_ofFn]
  exact_mod_cast this

end Forest

end Pke.IndependentFactors
