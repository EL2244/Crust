import Shared.Complexity.Circuit.Gates

/-! Acyclic graphs of gates with bounded fan-in, and how to turn them into lists of gates of fan-in two. -/

noncomputable section

namespace Complexity

/-- A graph with inputs `ι`, outputs `κ` and nodes `G`; every node applies an operation to a tuple of wires
indexed by `K`. -/
structure GateGraph (ι κ G K : Type) : Type where
  op : G → (K → F2) → F2
  arg : G → K → ι ⊕ F2 ⊕ G
  out : κ → ι ⊕ F2 ⊕ G

namespace GateGraph
variable {ι κ G K K' J : Type} {s n : ℕ} {rk : G → ℕ} {f : (ι → F2) → κ → F2}

/-- The nodes read by a node have smaller rank, and the outputs take the values given by `f`. -/
structure Computes (N : GateGraph ι κ G K) (rk : G → ℕ) (f : (ι → F2) → κ → F2) : Prop where
  acyclic : ∀ g k g', N.arg g k = .inr (.inr g') → rk g' < rk g
  value : ∀ x, ∃ val : G → F2, (∀ g, val g = N.op g fun k => (N.arg g k).elim x (Sum.elim id val)) ∧
    ∀ j, f x j = (N.out j).elim x (Sum.elim id val)

/-- A node with operation `l` becomes a copy of the graph `H l`, and its value is taken at the node `root`. -/
def expand (N : GateGraph ι κ G K) (H : ((K → F2) → F2) → GateGraph K Unit J K') (root : J) :
    GateGraph ι κ (G × J) K' where
  op p := (H (N.op p.1)).op p.2
  arg p b := ((H (N.op p.1)).arg p.2 b).elim (fun k => (N.arg p.1 k).map id (Sum.map id (·, root)))
    fun w => .inr (w.map id (p.1, ·))
  out j := (N.out j).map id (Sum.map id (·, root))

theorem Computes.expand {N : GateGraph ι κ G K} (h : N.Computes rk f) {H : ((K → F2) → F2) → GateGraph K Unit J K'}
    {root : J} {rk' : J → ℕ} (hH : ∀ l, (H l).Computes rk' fun z _ => l z) (lt : ∀ j, rk' j < s)
    (out : ∀ l, (H l).out () = .inr (.inr root)) : (N.expand H root).Computes (fun p => rk p.1 * s + rk' p.2) f := by
  refine ⟨fun p b p' e => ?_, fun x => ?_⟩
  · simp only [GateGraph.expand] at e
    rcases inner : (H (N.op p.1)).arg p.2 b with k | c | j <;> rw [inner] at e
    · rcases outer : N.arg p.1 k with i | c | g <;> simp only [Sum.elim_inl, outer] at e <;> cases e
      have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt (h.acyclic _ _ _ outer))
      have := lt root
      simp only [Nat.succ_mul] at *
      omega
    · cases e
    · cases e
      exact Nat.add_lt_add_left ((hH _).acyclic _ _ _ inner) _
  · obtain ⟨val, value, eq⟩ := h.value x
    choose val' value' eq' using fun g => (hH (N.op g)).value fun k => (N.arg g k).elim x (Sum.elim id val)
    have atRoot (w : ι ⊕ F2 ⊕ G) : w.elim x (Sum.elim id val) =
        (w.map id (Sum.map id (·, root))).elim x (Sum.elim id fun p : G × J => val' p.1 p.2) := by
      rcases w with i | c | g
      exacts [rfl, rfl, (value g).trans ((eq' g ()).trans (by rw [out]; rfl))]
    refine ⟨fun p => val' p.1 p.2, fun p => (value' ..).trans (congrArg _ (funext fun b => ?_)),
      fun j => (eq j).trans (atRoot _)⟩
    simp only [GateGraph.expand]
    rcases (H (N.op p.1)).arg p.2 b with k | c | j
    exacts [atRoot _, rfl, rfl]

/-- The list of the nodes of a graph of fan-in two, ordered by a given numbering. -/
def number (N : GateGraph ι κ G Bool) (φ : G ≃ Fin n) : Gates ι κ n where
  op i y z := N.op (φ.symm i) fun b => bif b then z else y
  left i := (N.arg (φ.symm i) false).map id (Sum.map id φ)
  right i := (N.arg (φ.symm i) true).map id (Sum.map id φ)
  out j := (N.out j).map id (Sum.map id φ)

theorem Computes.run_number {N : GateGraph ι κ G Bool} (h : N.Computes rk f) {φ : G ≃ Fin n}
    (mono : ∀ g g', rk g < rk g' → φ g < φ g') : (N.number φ).run = f := by
  funext x j
  obtain ⟨val, value, eq⟩ := h.value x
  have same (g) : (N.number φ).value x (φ g) = val g := by
    induction hr : rk g using Nat.strong_induction_on generalizing g with | _ r ih => ?_
    have read (b) : ((N.arg g b).map id (Sum.map id φ)).elim x (Sum.elim id fun i =>
        if i < φ g then (N.number φ).value x i else 0) = (N.arg g b).elim x (Sum.elim id val) := by
      rcases e : N.arg g b with i | c | g'
      exacts [rfl, rfl, (ite_eq_left (mono _ _ (h.acyclic _ _ _ e))).trans (ih _ (hr ▸ h.acyclic _ _ _ e) g' rfl)]
    rw [Gates.value, value]
    simp only [number, Equiv.symm_apply_apply]
    refine congrArg _ (funext fun b => ?_)
    cases b
    exacts [read false, read true]
  rw [eq]
  simp only [Gates.run, number]
  rcases N.out j with i | c | g
  exacts [rfl, rfl, same g]

end GateGraph

namespace Gates
variable {K : Type} {s : ℕ}

/-- A single-output list of gates viewed as a graph, with an additional node `none` for the output. -/
def graph (C : Gates K Unit s) : GateGraph K Unit (Option (Fin s)) Bool where
  op o z := o.elim (z false) fun j => C.op j (z false) (z true)
  arg o b := o.elim ((C.out ()).map id (Sum.map id some)) fun j => (bif b then C.right j else C.left j).map id
    (Sum.elim .inl fun i => if i < j then .inr (some i) else .inl 0)
  out _ := .inr (.inr none)

theorem computes_graph (C : Gates K Unit s) : C.graph.Computes (·.elim s Fin.val) C.run := by
  refine ⟨?_, fun z => ⟨fun o => o.elim (C.run z ()) (C.value z), ?_, fun _ => rfl⟩⟩
  · rintro (_ | j) b o e <;> simp only [graph, Option.elim] at e
    · rcases w : C.out () with k | c | i <;> rw [w] at e <;> cases e
      exact i.2
    · rcases w : bif b then C.right j else C.left j with k | c | i <;> rw [w] at e
      · cases e
      · cases e
      · by_cases lt : i < j <;> simp only [Sum.map_inr, Sum.elim_inr, lt, ite_true, ite_false] at e <;> cases e
        exact lt
  · rintro (_ | j) <;> simp only [graph, Option.elim]
    · rw [run]
      rcases C.out () with k | c | i <;> rfl
    · rw [value]
      congr 1
      · rcases C.left j with k | c | i
        exacts [rfl, rfl, by by_cases lt : i < j <;> simp [lt]]
      · rcases C.right j with k | c | i
        exacts [rfl, rfl, by by_cases lt : i < j <;> simp [lt]]

/-- There is a common length such that every operation on a finite tuple of bits has a list of gates of
that length. -/
theorem exists_table (K : Type) [Finite K] :
    ∃ (s : ℕ) (C : ((K → F2) → F2) → Gates K Unit s), ∀ l, (C l).run = fun z _ => l z := by
  classical
  have := Fintype.ofFinite K
  let _ : Bits (K → F2) := ⟨K, fun k z => z k⟩
  have : Faithful (K → F2) := ⟨fun _ _ h => h⟩
  choose C hC using fun l : (K → F2) → F2 => hasCirc_iff_gates.1 (HasCirc.table l)
  exact ⟨_, C, fun l => funext (hC l)⟩

end Gates

end Complexity
