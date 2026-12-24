import Shared.Quantum.Circuits.Uniform

/-!
# Circuits as data, on named qubits

A machine writes a circuit as a list of instructions, each with the name of a gate and a list of qubits. In the definitions, the
qubits have numbers. Here they have names in any type, which makes circuits easier to assemble, and the two forms are translated
into each other.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum
variable {Name N ι ι' : Type} {n : ℕ}

/-- A list of instructions. Each names a standard gate or an oracle, and the qubits on which it acts. -/
abbrev Code (Name ι : Type) : Type := List ((ℕ ⊕ Name) × List ι)

/-- The same instructions, on other qubits. -/
def relabel (w : ι → ι') (C : List (N × List ι)) : List (N × List ι') := C.map fun c => (c.1, c.2.map w)

/-- The instructions that mention only qubits below `n`. -/
def below (n : ℕ) (C : List (N × List ℕ)) : List (N × List (Fin n)) :=
  (C.filter fun c => ∀ i ∈ c.2, i < n).map fun c => (c.1, c.2.filterMap fun i => if h : i < n then some ⟨i, h⟩ else none)

/-! ## One instruction -/

section Placed
variable [Fintype ι] [Fintype ι'] {g : QGate} {l : List ι}

open Classical in
/-- The gate `g` on the qubits `l`. It does nothing unless they are distinct and their number is right. -/
def placed (g : QGate) (l : List ι) : Op (ι → Bool) :=
  if h : ∃ w : Fin g.arity ↪ ι, l = List.ofFn w then onWires h.choose g.matrix else 1

theorem placed_ofFn (g : QGate) (w : Fin g.arity ↪ ι) : placed g (List.ofFn w) = onWires w g.matrix :=
  have h : ∃ u : Fin g.arity ↪ ι, List.ofFn w = List.ofFn u := ⟨w, rfl⟩
  (dite_eq_left h).trans (congrArg (onWires · g.matrix) (Embedding.ext (congrFun (List.ofFn_injective h.choose_spec).symm)))

theorem placed_of_invalid (invalid : ¬(l.length = g.arity ∧ l.Nodup)) : placed g l = 1 :=
  dite_eq_right fun ⟨w, eq⟩ => invalid (eq ▸ ⟨List.length_ofFn, List.nodup_ofFn.2 w.injective⟩)

omit [Fintype ι] in
theorem exists_eq_ofFn : l.length = n ∧ l.Nodup → ∃ w : Fin n ↪ ι, l = List.ofFn w := by
  rintro ⟨rfl, distinct⟩
  exact ⟨⟨l.get, List.nodup_iff_injective_get.1 distinct⟩, (List.ofFn_get l).symm⟩

theorem placed_map (w : ι ↪ ι') (g : QGate) (l : List ι) : placed g (l.map w) = onWires w (placed g l) := by
  by_cases valid : l.length = g.arity ∧ l.Nodup
  · obtain ⟨u, rfl⟩ := exists_eq_ofFn valid
    rw [placed_ofFn, onWires_onWires, ← placed_ofFn, List.map_ofFn]
    rfl
  · rw [placed_of_invalid valid, onWires_one, placed_of_invalid (by rwa [List.length_map, List.nodup_map_iff w.injective])]

theorem gateAt_map_val (g : QGate) (l : List (Fin n)) : gateAt n g (l.map Fin.val) = placed g l := by
  by_cases valid : ∃ w : Fin g.arity ↪ Fin n, l = List.ofFn w
  · obtain ⟨w, rfl⟩ := valid
    rw [placed_ofFn, ← gateAt_ofFn, List.map_ofFn]
    rfl
  · rw [placed, dite_eq_right valid]
    exact dite_eq_right fun ⟨w, eq⟩ => valid ⟨w, (List.map_inj_right fun _ _ => Fin.ext).1 (eq.trans (List.map_ofFn ..).symm)⟩

end Placed

/-! ## Running the instructions -/

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (O : Name → QGate)

/-- The operator that the instructions apply, with the oracles `O`. The first instruction acts first. -/
def run (C : Code Name ι) : Op (ι → Bool) := (C.reverse.map fun c => placed (Sum.elim numberedGate O c.1) c.2).prod

@[simp] theorem run_nil : run O ([] : Code Name ι) = 1 := rfl

theorem run_cons (c : (ℕ ⊕ Name) × List ι) (C : Code Name ι) :
    run O (c :: C) = run O C * placed (Sum.elim numberedGate O c.1) c.2 := by simp [run]

theorem run_append (C C' : Code Name ι) : run O (C ++ C') = run O C' * run O C := by simp [run]

theorem run_flatMap {X : Type} (l : List X) (C : X → Code Name ι) :
    run O (l.flatMap C) = (l.reverse.map fun x => run O (C x)).prod := by
  induction l <;> simp [run_append, *]

theorem run_relabel (w : ι ↪ ι') (C : Code Name ι) : run O (relabel w C) = onWires w (run O C) := by
  induction C with
  | nil => exact (onWires_one w).symm
  | cons c C ih => rw [run_cons, onWires_mul, ← ih, ← placed_map]; exact run_cons ..

theorem isUnitary_numberedGate (k : ℕ) : IsUnitary (numberedGate k).matrix :=
  invertibleGates_standardGates.unitary _ (numberedGate_mem k)

theorem isUnitary_placed {g : QGate} (unitary : IsUnitary g.matrix) (l : List ι) : IsUnitary (placed g l) := by
  unfold placed
  split_ifs
  exacts [unitary.onWires _, isUnitary_one]

theorem isUnitary_run {O : Name → QGate} (unitary : ∀ m, IsUnitary (O m).matrix) : ∀ C : Code Name ι, IsUnitary (run O C)
  | [] => isUnitary_one
  | (.inl k, l) :: C => run_cons O _ C ▸ (isUnitary_run unitary C).mul (isUnitary_placed (isUnitary_numberedGate k) l)
  | (.inr m, l) :: C => run_cons O _ C ▸ (isUnitary_run unitary C).mul (isUnitary_placed (unitary m) l)

/-! ## Numbered qubits -/

theorem codeOp_relabel_val : ∀ C : Code Name (Fin n), codeOp (Sum.elim numberedGate O) n (relabel Fin.val C) = run O C
  | [] => rfl
  | c :: C => by rw [run_cons, ← codeOp_relabel_val C, ← gateAt_map_val]; rfl

theorem run_below (n : ℕ) (C : Code Name ℕ) : run O (below n C) = codeOp (Sum.elim numberedGate O) n C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [codeOp, ← ih]
    by_cases small : ∀ i ∈ c.2, i < n
    · rw [below, List.filter_cons_of_pos (by simpa using small), List.map_cons, run_cons, ← gateAt_map_val, List.map_filterMap,
        List.filterMap_congr (g := some) fun i hi => by simp [small i hi], List.filterMap_some, below]
    · rw [below, List.filter_cons_of_neg (by simpa using small), gateAt, dite_eq_right fun ⟨w, eq⟩ => small (by simp [eq]),
        mul_one, below]

/-! ## Writing the instructions -/

variable {α : Type} {e : α → Tree} {β β' γ γ' : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (β' a)] [∀ a, Coded (γ a)]
  [∀ a, Coded (γ' a)]

theorem ptime_relabel [Coded N] {C : ∀ a, List (N × List (β a))} {w : ∀ a, β a → γ a} (written : PTime e C)
    (hw : PTime (ext e β) fun p => w p.1 p.2) : PTime e fun a => relabel (w a) (C a) := by polytime

theorem ptime_below [Coded N] {C : α → List (N × List ℕ)} {n : α → ℕ} (written : PTime e C) (hn : PTime e n) :
    PTime e fun a => below (n a) (C a) := by polytime

theorem ptime_of_sum (w : ∀ a, β a ⊕ β' a ↪ γ a) (left : PTime (ext e β) fun p => w p.1 (.inl p.2))
    (right : PTime (ext e β') fun p => w p.1 (.inr p.2)) : PTime (ext e fun a => β a ⊕ β' a) fun p => w p.1 p.2 :=
  PTime.sumCases (f := fun (p : Σ a, β a ⊕ β' a) b => w p.1 b) .var (left.pull _ (ptree_ext.ext_map β))
    (right.pull _ (ptree_ext.ext_map β'))

theorem ptime_relabel_sumMap [Coded N] {C : ∀ a, List (N × List (β a ⊕ β' a))} {w : ∀ a, β a ↪ γ a} {u : ∀ a, β' a ↪ γ' a}
    (written : PTime e C) (hw : PTime (ext e β) fun p => w p.1 p.2) (hu : PTime (ext e β') fun p => u p.1 p.2) :
    PTime e fun a => relabel ((w a).sumMap (u a)) (C a) :=
  ptime_relabel written (ptime_of_sum (fun a => (w a).sumMap (u a)) hw.inl hu.inr)

/-- One polynomial bounds a computed number for all values of a short parameter. -/
theorem exists_ptime_bound {m : (Σ a, β a) → ℕ} (hm : PTime (ext e β) m) (short : Bounded e β) :
    ∃ n : α → ℕ, PTime e n ∧ ∀ x, m x ≤ n x.1 :=
  let ⟨_, hb, le⟩ := hm.pbound.exists_forall_le short
  hb.exists_ptime.imp fun _ h => ⟨h.1, fun x => (le x).trans (h.2 _)⟩

/-- A machine gives the same answer for parameters that have the same code. -/
theorem enc_eq_of_ptime {f : ∀ a, β a} (h : PTime e f) {a a' : α} (same : e a = e a') : enc (f a) = enc (f a') :=
  let ⟨_, _, _, eval⟩ := h
  (eval a).unique (same ▸ eval a')

end TwoWeak.Programs
