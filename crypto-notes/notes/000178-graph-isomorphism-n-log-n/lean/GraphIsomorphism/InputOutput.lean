import GraphIsomorphism.Algorithms
import Shared.Complexity.Machines.Time

/-!
# Input and output

Inside the proof, a coset is a set of permutations and time `n ^ O(log n)` is polynomial time on a padded input. This
file translates to and from the lists of generators, adjacency matrices and running times of the statements.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups

section
variable {n : ℕ} {L : Type}

/-- A list of generators of a group. -/
def generatorList (G : Subgroup (Perm (Fin n))) : List (Perm (Fin n)) := sorted (generators (G : Set (Perm (Fin n))))

theorem generated_generatorList (G : Subgroup (Perm (Fin n))) : generated (generatorList G) = G := by
  simp only [generated, generatorList, mem_sorted, Finset.setOfPred_mem]
  rw [← closure_hull, hull_generators, closure_hull, Subgroup.closure_eq]

open Classical in
/-- The description of a coset. -/
def describe (C : Set (Perm (Fin n))) : Description n :=
  if C.Nonempty then some (pick C, generatorList (groupOf C)) else none

open Pointwise in
theorem described_eq (C : Description n) :
    described C = C.elim ∅ fun C => C.1 • (generated C.2 : Set (Perm (Fin n))) := by
  cases C <;> rfl

theorem isCoset_described (C : Description n) : IsCoset (described C) := by
  rw [described_eq]
  cases C
  exacts [isCoset_empty, (isCoset_coe _).smul _]

theorem described_describe {C : Set (Perm (Fin n))} (h : IsCoset C) : described (describe C) = C := by
  rw [described_eq, describe]
  split
  next ne => rw [Option.elim_some, generated_generatorList, ← h.eq_smul (pick_mem ne)]
  next empty => exact (Set.not_nonempty_iff_eq_empty.1 empty).symm

/-- An input of string isomorphism as an instance. -/
def StringInput.toInstance (I : StringInput) : Instance (Fin I.n) (Fin I.n) (List Bool) :=
  ⟨generated I.generators, .univ, I.x, I.y⟩

theorem StringInput.described_solution (I : StringInput) :
    described (describe I.toInstance.solution) = I.isomorphisms :=
  (described_describe (isCoset_isos invariant_univ)).trans
    (Set.ext fun _ => and_congr_right' ⟨fun h p => h p (Finset.mem_univ p), fun h p _ => h p⟩)

open Classical in
/-- The adjacency matrix. -/
def adjacency (X : SimpleGraph (Fin n)) : Fin n → Fin n → Bool := fun v w => X.Adj v w

open Classical in
theorem maxDegree_eq (X : SimpleGraph (Fin n)) :
    X.maxDegree = Finset.univ.sup fun v => ({w | adjacency X v w} : Finset _).card := by
  have same (v) : ({w | adjacency X v w} : Finset _).card = X.degree v :=
    congrArg Finset.card (by ext; simp [adjacency])
  simp only [same]
  exact le_antisymm
    (X.maxDegree_le_of_forall_degree_le _ fun v => Finset.le_sup (f := fun v => X.degree v) (Finset.mem_univ v))
    (Finset.sup_le fun v _ => X.degree_le_maxDegree v)

/-- The permutations that take one matrix to another. -/
def matrixIsos (X Y : Fin n → Fin n → L) : Set (Perm (Fin n)) := {g | ∀ v w, Y (g v) (g w) = X v w}

theorem mem_matrixIsos {X Y : SimpleGraph (Fin n)} {g : Perm (Fin n)} :
    g ∈ matrixIsos (adjacency X) (adjacency Y) ↔ ∀ v w, Y.Adj (g v) (g w) ↔ X.Adj v w :=
  forall₂_congr fun _ _ => decide_eq_decide

theorem nonempty_matrixIsos {X Y : SimpleGraph (Fin n)} :
    (matrixIsos (adjacency X) (adjacency Y)).Nonempty ↔ Nonempty (X ≃g Y) :=
  ⟨fun ⟨g, h⟩ => ⟨g, mem_matrixIsos.1 h _ _⟩, fun ⟨f⟩ => ⟨f.toEquiv, mem_matrixIsos.2 fun _ _ => f.map_rel_iff⟩⟩

/-- Isomorphism of matrices is string isomorphism for the symmetric group on the pairs. -/
theorem matrixIsos_eq (X Y : Fin n → Fin n → L) :
    matrixIsos X Y = Instance.solution ⟨⊤, .univ, fun p : Fin n × Fin n => X p.1 p.2, fun p => Y p.1 p.2⟩ :=
  Set.ext fun _ => ⟨fun h => ⟨trivial, fun p _ => h p.1 p.2⟩, fun h v w => h.2 (v, w) (Finset.mem_univ _)⟩

end

section
variable {α : Type} {e : α → Tree} {n d : α → ℕ}

/-- Time `n ^ O(log d)` is polynomial time on an input that has been padded to this length. -/
theorem polyTimeIn_of_padded [Coded α] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (hn : PTime enc n)
    (hd : PTime enc d) (h : ∀ e : α → Tree, PTime e (fun a => a) → HasTime e n d → PTime e f) :
    PolyTimeIn (fun a => n a ^ Nat.log 2 (d a)) f := by
  have padded : PTime (paddedBy fun a => n a ^ Nat.log 2 (d a)) fun a => (a, n a ^ Nat.log 2 (d a)) := PTree.self
  exact (polyTimeIn_pow_iff hn (.log (.const 2) hd)).2
    (h _ padded.fst (.of_pow (hn.pull id padded.fst).pbound (hd.pull id padded.fst).pbound padded.snd.pbound))

theorem ptime_adjacency {X : ∀ a, SimpleGraph (Fin (n a))} (h : PTime e X) : PTime e fun a => adjacency (X a) := h

open Classical in
theorem ptime_maxDegree {X : ∀ a, SimpleGraph (Fin (n a))} (h : PTime e X) : PTime e fun a => (X a).maxDegree := by
  have rows {A : ∀ a, Fin (n a) → Fin (n a) → Bool} (hA : PTime e A) :
      PTime e fun a => Finset.univ.sup fun v => ({w | A a v w} : Finset _).card := by
    have := hA.listed
    polytime
  simpa only [maxDegree_eq] using rows (ptime_adjacency h)

theorem ptime_described {C : ∀ a, Description (n a)} (hn : PTime e n) (hC : PTime e C) :
    PTime e fun a => described (C a) := by
  simp only [described_eq]
  polytime [PTime.smulCoset]

/-- In time `n ^ O(log n)`, all the isomorphisms between two `n × n` matrices can be computed. -/
theorem ptime_matrixIsos (schreier : Schreier) (cameron : Cameron) {L : Type} [Coded L]
    {X Y : ∀ a, Fin (n a) → Fin (n a) → L} (time : HasTime e n n) (hn : PTime e n) (hX : PTime e X) (hY : PTime e Y) :
    PTime e fun a => matrixIsos (X a) (Y a) := by
  simp only [matrixIsos_eq]
  exact ptime_solution schreier cameron (n := fun a => (n a + 2) ^ 2) (time.mono 1 (fun _ => le_rfl) fun _ => le_rfl)
    (by polytime) (by polytime) (.prod .self .self) (by polytime)
    (fun _ => by simp only [Fintype.card_prod, Fintype.card_fin]; constructor <;> nlinarith) fun _ => invariant_univ

/-- So can the intersection of two cosets. -/
theorem ptime_inter (schreier : Schreier) (cameron : Cameron) {C D : ∀ a, Set (Perm (Fin (n a)))} (time : HasTime e n n)
    (hn : PTime e n) (hC : PTime e C) (hD : PTime e D) (cosets : ∀ a, IsCoset (C a) ∧ IsCoset (D a)) :
    PTime e fun a => C a ∩ D a :=
  have solved := ptime_solution schreier cameron (n := fun a => (n a + n a + 1) ^ 2)
    (time.mono 2 (fun _ => by grind) fun _ => by grind) (by polytime) (by polytime) (.prod .self .self)
    (Intersection.ptime_problem hC hD)
    (fun _ => by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; constructor <;> nlinarith)
    fun _ => invariant_univ
  (Intersection.computes (c := fun _ => 0) hC hD cosets solved.computes).ptime

end

end GraphIsomorphism
