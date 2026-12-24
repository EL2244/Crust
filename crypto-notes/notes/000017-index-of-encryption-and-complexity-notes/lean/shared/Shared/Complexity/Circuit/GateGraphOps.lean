import Shared.Complexity.Circuit.GateGraph

/-! Combining graphs of gates in parallel, in sequence, and in a chain, without adding any gate. -/

noncomputable section

namespace Complexity

namespace GateGraph
variable {ι ι' κ μ G G' K I : Type} {rk : G → ℕ} {rk' : G' → ℕ} {b n : ℕ}

/-- A wire of a graph embedded in a larger graph: `σ` supplies the inputs and `φ` renames the nodes. -/
def plug (σ : ι → ι' ⊕ F2 ⊕ G') (φ : G → G') (w : ι ⊕ F2 ⊕ G) : ι' ⊕ F2 ⊕ G' := w.elim σ fun v => .inr (v.map id φ)

theorem elim_plug (σ : ι → ι' ⊕ F2 ⊕ G') (φ : G → G') (w : ι ⊕ F2 ⊕ G) (x : ι' → F2) (val : G' → F2) :
    (plug σ φ w).elim x (Sum.elim id val) =
      w.elim (fun i => (σ i).elim x (Sum.elim id val)) (Sum.elim id fun g => val (φ g)) := by
  rcases w with i | c | g <;> rfl

theorem plug_eq_node {σ : ι → ι' ⊕ F2 ⊕ G'} {φ : G → G'} {w : ι ⊕ F2 ⊕ G} {g' : G'}
    (h : plug σ φ w = .inr (.inr g')) : (∃ i, σ i = .inr (.inr g')) ∨ ∃ g, w = .inr (.inr g) ∧ φ g = g' := by
  rcases w with i | c | g
  · exact .inl ⟨i, h⟩
  · cases h
  · cases h
    exact .inr ⟨g, rfl, rfl⟩

/-- If inputs are kept as inputs, a wire that becomes a node was already a node. -/
theorem plug_inl_eq_node {φ : G → G'} {w : ι ⊕ F2 ⊕ G} {g' : G'} (h : plug .inl φ w = .inr (.inr g')) :
    ∃ g, w = .inr (.inr g) ∧ φ g = g' := (plug_eq_node h).resolve_left nofun

/-! ## Two graphs in sequence -/

/-- Input `i` of `M` is fed by `σ i`, an input or an output of `N`; the outputs of both graphs are kept. -/
def append (N : GateGraph ι κ G K) (M : GateGraph ι' μ G' K) (σ : ι' → ι ⊕ κ) : GateGraph ι (κ ⊕ μ) (G ⊕ G') K where
  op := Sum.elim N.op M.op
  arg := Sum.elim (fun g k => plug .inl .inl (N.arg g k))
    fun g k => plug (fun i => (σ i).elim .inl fun j => plug .inl .inl (N.out j)) .inr (M.arg g k)
  out := Sum.elim (fun j => plug .inl .inl (N.out j))
    fun j => plug (fun i => (σ i).elim .inl fun j => plug .inl .inl (N.out j)) .inr (M.out j)

theorem Computes.append {N : GateGraph ι κ G K} {M : GateGraph ι' μ G' K} {f : (ι → F2) → κ → F2}
    {g : (ι' → F2) → μ → F2} (hN : N.Computes rk f) (hM : M.Computes rk' g) (σ : ι' → ι ⊕ κ) (lt : ∀ v, rk v < b) :
    (N.append M σ).Computes (Sum.elim rk fun v => b + rk' v)
      fun x => Sum.elim (f x) (g fun i => (σ i).elim x (f x)) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro (v | v) k v' eq
    · obtain ⟨u, hu, rfl⟩ := plug_inl_eq_node eq
      exact hN.acyclic _ _ _ hu
    · obtain ⟨i, hi⟩ | ⟨u, hu, rfl⟩ := plug_eq_node eq
      · rcases hσ : σ i with i' | j <;> rw [hσ] at hi
        · cases hi
        · obtain ⟨u, -, rfl⟩ := plug_inl_eq_node hi
          exact (lt u).trans_le (Nat.le_add_right ..)
      · exact Nat.add_lt_add_left (hM.acyclic _ _ _ hu) b
  · obtain ⟨val, value, eq⟩ := hN.value x
    obtain ⟨val', value', eq'⟩ := hM.value fun i => (σ i).elim x (f x)
    have feed : (fun i => (σ i).elim x (f x)) = fun i => ((σ i).elim .inl fun j => plug .inl .inl (N.out j)).elim x
        (Sum.elim id (Sum.elim val val')) := funext fun i => by
      rcases σ i with i' | j
      exacts [rfl, by simpa only [Sum.elim_inl, Sum.elim_inr, elim_plug] using eq j]
    refine ⟨Sum.elim val val', ?_, ?_⟩
    · rintro (v | v) <;> simp only [GateGraph.append, Sum.elim_inl, Sum.elim_inr, elim_plug, ← feed]
      exacts [value v, value' v]
    · rintro (j | j) <;> simp only [GateGraph.append, Sum.elim_inl, Sum.elim_inr, elim_plug, ← feed]
      exacts [eq j, eq' j]

/-! ## A family of graphs with common inputs -/

/-- The disjoint union of the graphs. -/
def sigma {κ G : I → Type} (N : ∀ i, GateGraph ι (κ i) (G i) K) : GateGraph ι (Σ i, κ i) (Σ i, G i) K where
  op p := (N p.1).op p.2
  arg p k := plug .inl (Sigma.mk p.1) ((N p.1).arg p.2 k)
  out p := plug .inl (Sigma.mk p.1) ((N p.1).out p.2)

theorem Computes.sigma {κ G : I → Type} {N : ∀ i, GateGraph ι (κ i) (G i) K} {rk : ∀ i, G i → ℕ}
    {f : ∀ i, (ι → F2) → κ i → F2} (h : ∀ i, (N i).Computes (rk i) (f i)) :
    (sigma N).Computes (fun p => rk p.1 p.2) fun x p => f p.1 x p.2 := by
  refine ⟨fun p k p' eq => ?_, fun x => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := plug_inl_eq_node eq
    exact (h _).acyclic _ _ _ hu
  · choose val value eq using fun i => (h i).value x
    refine ⟨fun p => val p.1 p.2, fun p => ?_, fun p => ?_⟩ <;> simp only [GateGraph.sigma, elim_plug, Sum.elim_inl]
    exacts [value .., eq ..]

/-! ## A chain of graphs, each handing a state to the next -/
section Chain
variable {G : Fin n → Type}

/-- The wires holding the state once `i` steps are done. -/
def state (N : ∀ i, GateGraph (ι ⊕ κ) κ (G i) K) : ℕ → κ → (ι ⊕ κ) ⊕ F2 ⊕ Σ i, G i
  | 0 => fun j => .inl (.inr j)
  | i + 1 => fun j => if h : i < n then
      plug (Sum.elim (fun v => .inl (.inl v)) (state N i)) (Sigma.mk ⟨i, h⟩) ((N ⟨i, h⟩).out j) else state N i j

/-- Every graph reads the shared inputs together with the outputs of its predecessor. -/
def chain (N : ∀ i, GateGraph (ι ⊕ κ) κ (G i) K) : GateGraph (ι ⊕ κ) κ (Σ i, G i) K where
  op p := (N p.1).op p.2
  arg p k := plug (Sum.elim (fun v => .inl (.inl v)) (state N p.1)) (Sigma.mk p.1) ((N p.1).arg p.2 k)
  out := state N n

variable {N : ∀ i, GateGraph (ι ⊕ κ) κ (G i) K}

theorem lt_of_state_eq_node {i : ℕ} {j : κ} {p : Σ i, G i} (h : state N i j = .inr (.inr p)) : p.1 < i := by
  induction i generalizing j with
  | zero => cases h
  | succ i ih =>
    rw [state] at h
    split_ifs at h with lt
    · obtain ⟨v | v, hv⟩ | ⟨u, -, rfl⟩ := plug_eq_node h
      · cases hv
      · exact (ih hv).trans i.lt_succ_self
      · exact i.lt_succ_self
    · exact (ih h).trans i.lt_succ_self

/-- Every wire of the state is an input of the chain or an output wire of some graph in it. -/
theorem state_cases (i : ℕ) (j : κ) : (∃ j', state N i j = .inl (.inr j')) ∨
    ∃ p : Σ _ : Fin n, κ, state N i j = plug .inl (Sigma.mk p.1) ((N p.1).out p.2) := by
  induction i generalizing j with
  | zero => exact .inl ⟨j, rfl⟩
  | succ i ih =>
    simp only [state]
    split_ifs with lt
    · rcases out : (N ⟨i, lt⟩).out j with (v | v) | w
      exacts [.inr ⟨⟨⟨i, lt⟩, j⟩, by rw [out]; rfl⟩, ih v, .inr ⟨⟨⟨i, lt⟩, j⟩, by rw [out]; rfl⟩]
    · exact ih j

theorem Computes.chain {rk : ∀ i, G i → ℕ} {f : Fin n → (ι ⊕ κ → F2) → κ → F2}
    (h : ∀ i, (N i).Computes (rk i) (f i)) (lt : ∀ i v, rk i v < b) {st : ℕ → (ι ⊕ κ → F2) → κ → F2}
    (zero : ∀ x j, st 0 x j = x (.inr j))
    (succ : ∀ (i : Fin n) x, st (i + 1) x = f i (Sum.elim (fun v => x (.inl v)) (st i x))) :
    (chain N).Computes (fun p => p.1 * b + rk p.1 p.2) (st n) := by
  refine ⟨fun p k p' eq => ?_, fun x => ?_⟩
  · obtain ⟨v | v, hv⟩ | ⟨u, hu, rfl⟩ := plug_eq_node eq
    · cases hv
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (lt_of_state_eq_node hv))
      have := lt p'.1 p'.2
      simp only [Nat.succ_mul] at *
      omega
    · exact Nat.add_lt_add_left ((h _).acyclic _ _ _ hu) _
  · choose val value eq using fun i : Fin n => (h i).value (Sum.elim (fun v => x (.inl v)) (st i x))
    let ev (w : (ι ⊕ κ) ⊕ F2 ⊕ Σ i, G i) : F2 := w.elim x (Sum.elim id fun p => val p.1 p.2)
    have feed {i} (ih : ∀ j, st i x j = ev (state N i j)) : Sum.elim (fun v => x (.inl v)) (st i x) =
        fun v => ev (Sum.elim (fun v => .inl (.inl v)) (state N i) v) := funext fun v => by
      cases v
      exacts [rfl, ih _]
    have carried (i) (hi : i ≤ n) : ∀ j, st i x j = ev (state N i j) := by
      induction i with
      | zero => exact zero x
      | succ i ih =>
        intro j
        have lt : i < n := hi
        rw [succ ⟨i, lt⟩, eq, feed (ih lt.le)]
        simp only [state, lt, dite_true, ev, elim_plug]
    refine ⟨fun p => val p.1 p.2, fun p => ?_, carried n le_rfl⟩
    refine (value ..).trans ?_
    rw [feed (carried p.1 p.1.2.le)]
    simp only [GateGraph.chain, ev, elim_plug]

end Chain

end GateGraph

namespace Gates
variable {ι κ : Type} {s : ℕ}

/-- A list of gates viewed as a graph whose nodes are these gates. -/
def toGraph (C : Gates ι κ s) : GateGraph ι κ (Fin s) Bool where
  op j z := C.op j (z false) (z true)
  arg j b := (bif b then C.right j else C.left j).map id
    (Sum.elim .inl fun i => if i < j then .inr i else .inl 0)
  out := C.out

theorem computes_toGraph (C : Gates ι κ s) : C.toGraph.Computes Fin.val C.run := by
  refine ⟨fun j b i e => ?_, fun z => ⟨C.value z, fun j => ?_, fun _ => rfl⟩⟩
  · simp only [toGraph] at e
    rcases w : bif b then C.right j else C.left j with k | c | i' <;> rw [w] at e
    · cases e
    · cases e
    · by_cases lt : i' < j <;> simp only [Sum.map_inr, Sum.elim_inr, lt, ite_true, ite_false] at e <;> cases e
      exact lt
  · have read (v : ι ⊕ F2 ⊕ Fin s) : read z (C.value z) j v = (v.map id
        (Sum.elim .inl fun i => if i < j then .inr i else .inl 0)).elim z (Sum.elim id (C.value z)) := by
      rcases v with k | c | i
      exacts [rfl, rfl, by by_cases lt : i < j <;> simp [read, lt]]
    rw [value_eq, read, read]
    rfl

end Gates

end Complexity
