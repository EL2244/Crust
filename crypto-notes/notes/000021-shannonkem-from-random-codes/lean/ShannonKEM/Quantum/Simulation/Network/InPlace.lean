import ShannonKEM.Quantum.Simulation.Comparisons
/-!
# Circuits that work in place

A gadget keeps its input, so every step of it takes new qubits and a gate for each. A sorting network is
much cheaper if it overwrites its data: one controlled swap then moves two bits. This file has the rules
for circuits that may use up their input.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω Ω' W A J K Q ι ι' κ κ' μ : Type} {g g' d d' : ℝ}
  {x : Ω → Bits ι} {y : Ω → Bits κ} {z : Ω → Bits μ}

/-- One circuit of `g` gates in `d` layers turns `x ω` into `y ω`, for every `ω`. It may use ancillas, and
may leave anything on its other qubits. -/
def Turns (g d : ℝ) (x : Ω → Bits ι) (y : Ω → Bits κ) : Prop :=
  ∀ W : Type, ∃ (A : Type) (_ : Fintype A) (a : Action W (ι ⊕ A)) (out : κ ↪ ι ⊕ A),
    a.Costs g d (2 ^ 14 * g) ∧ (∀ R c u, a.phase R c (u ⧺ 0) = 0) ∧
      ∀ R c ω k, a.act R c (x ω ⧺ 0) (out k) = y ω k

/-- Shows that a wiring uses no qubit twice. -/
macro "distinct_qubits" : tactic => `(tactic| first | assumption | simp +contextual [Injective])

namespace Turns

theorem mono (h : Turns g d x y) (gates : g ≤ g') (depth : d ≤ d') : Turns g' d' x y := fun W =>
  let ⟨A, finite, a, out, costs, spec⟩ := h W
  ⟨A, finite, a, out, costs.mono gates depth (by linarith), spec⟩

/-- Giving new names to some of the qubits is free. -/
theorem wires (e : κ → ι) (same : ∀ ω k, x ω (e k) = y ω k)
    (distinct : Injective e := by distinct_qubits) : Turns 0 0 x y := fun _ =>
  ⟨Unit, inferInstance, .skip, ⟨inl ∘ e, inl_injective.comp distinct⟩, .nil le_rfl le_rfl (by simp),
    fun _ _ _ => rfl, fun _ _ => same⟩

/-- So is filling up with zeros. -/
theorem pad [Fintype κ] (e : ι → κ) (same : ∀ ω i, x ω i = y ω (e i))
    (zero : ∀ ω k, (∀ i, e i ≠ k) → y ω k = 0) : Turns 0 0 x y := by
  have source (k : κ) : ∃ p : ι ⊕ κ, (e ⧺ id) p = k ∧ ∀ ω, (x ω ⧺ 0) p = y ω k := by
    by_cases used : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := used
      exact ⟨inl i, rfl, (same · i)⟩
    · exact ⟨inr k, rfl, fun ω => (zero ω k fun i hi => used ⟨i, hi⟩).symm⟩
  choose out back spec using source
  exact fun _ => ⟨κ, ‹_›, .skip, ⟨out, LeftInverse.injective back⟩, .nil le_rfl le_rfl (by simp),
    fun _ _ _ => rfl, fun _ _ ω k => spec k ω⟩

/-- A gate that is its own inverse. -/
theorem gate [Fintype Q] (small : Fintype.card Q ≤ 3) {u v : Ω → Bits Q} (π : Bits Q → Bits Q)
    (undo : ∀ z, π (π z) = z) (spec : ∀ ω q, π (u ω) q = v ω q) : Turns 2 2 u v := fun W => by
  obtain ⟨a, costs, placed⟩ := (Action.IsBasic.gate (W := W) small none π undo).costs.place
    (Embedding.inl : Q ↪ Q ⊕ Unit)
  refine ⟨Unit, inferInstance, a, .inl, costs.mono le_rfl le_rfl (by norm_num),
    fun _ _ _ => (placed ..).2.2, fun R c ω q => ((placed R c _).1 q).trans ?_⟩
  dsimp only
  rw [ite_eq_left (by simp)]
  exact spec ω q

/-- The circuit can be run on the outputs of any other. -/
private theorem after [Fintype A] (h : Turns g' d' y z) {a : Action W (ι ⊕ A)}
    (costs : a.Costs g d (2 ^ 14 * g)) (out : κ ↪ ι ⊕ A) :
    ∃ (B : Type) (_ : Fintype B) (b : Action W (ι ⊕ B)) (out' : μ ↪ ι ⊕ B),
      b.Costs (g + g') (d + d') (2 ^ 14 * (g + g')) ∧
      (∀ R c u, b.phase R c (u ⧺ 0) = a.phase R c (u ⧺ 0)) ∧
      (∀ R c u ω, (∀ k, a.act R c (u ⧺ 0) (out k) = y ω k) → ∀ m, b.act R c (u ⧺ 0) (out' m) = z ω m) ∧
      ∀ i, (∀ k, out k ≠ inl i) →
        (∀ m, out' m ≠ inl i) ∧ ∀ R c u, b.act R c (u ⧺ 0) (inl i) = a.act R c (u ⧺ 0) (inl i) := by
  obtain ⟨B, _, b, out', costs', sign, spec⟩ := h W
  let e : ι ⊕ A ↪ ι ⊕ A ⊕ B := (Embedding.refl ι).sumMap Embedding.inl
  have new (p k) : e p ≠ inr (inr k) := by rcases p with p | p <;> nofun
  let e' : κ ⊕ B ↪ ι ⊕ A ⊕ B := ⟨(fun k => e (out k)) ⧺ fun k => inr (inr k), by
    rintro (p | p) (q | q) h
    exacts [congrArg inl (out.injective (e.injective h)), (new _ _ h).elim, (new _ _ h.symm).elim,
      congrArg inr (inr.inj (inr.inj h))]⟩
  obtain ⟨a', ha, placed⟩ := costs.place e
  obtain ⟨b', hb, placed'⟩ := costs'.place e'
  have start (u : Bits ι) : (u ⧺ 0 : Bits (ι ⊕ A ⊕ B)) ∘ e = u ⧺ 0 := by funext p; cases p <;> rfl
  have first (R c u p) : a'.act R c (u ⧺ 0) (e p) = a.act R c (u ⧺ 0) p := by rw [(placed ..).1, start]
  have middle (R c u) : a'.act R c (u ⧺ 0) ∘ e' = (fun k => a.act R c (u ⧺ 0) (out k)) ⧺ 0 :=
    funext fun | inl k => first R c u (out k) | inr k => (placed R c (u ⧺ 0)).2.1 _ (new · k)
  refine ⟨A ⊕ B, inferInstance, a'.andThen b', out'.trans e',
    (ha.andThen hb).mono le_rfl le_rfl (by linarith), fun R c u => ?_,
    fun R c u ω given m => ((placed' R c _).1 (out' m)).trans ?_, fun i unread => ?_⟩
  · show a'.phase R c _ + b'.phase R c _ = _
    rw [(placed ..).2.2, (placed' ..).2.2, middle, sign, start, add_zero]
  · rw [middle, funext given, spec]
  · have apart : ∀ p, e' p ≠ inl i
      | inl k => fun h => unread k (e.injective h)
      | inr _ => nofun
    exact ⟨fun _ => apart _, fun R c u => ((placed' R c _).2.1 _ apart).trans (first R c u (inl i))⟩

theorem trans (first : Turns g d x y) (second : Turns g' d' y z) : Turns (g + g') (d + d') x z := by
  intro W
  obtain ⟨A, _, a, out, costs, sign, spec⟩ := first W
  obtain ⟨B, _, b, out', costs, sign', spec', -⟩ := second.after costs out
  exact ⟨B, ‹_›, b, out', costs, fun R c u => (sign' R c u).trans (sign R c u),
    fun R c ω => spec' R c _ ω (spec R c ω)⟩

/-- A gadget followed by such a circuit is a gadget. -/
theorem gadget {f : RandomFunction → Bits W → Bits ι → Bits κ} (second : Turns g' d' y z)
    (first : Writes g d f) :
    ∃ f', Writes (g + g') (d + d') f' ∧ ∀ R c u ω, f R c u = y ω → f' R c u = z ω := by
  obtain ⟨A, _, a, out, costs, spec⟩ := first
  obtain ⟨B, _, b, out', costs, sign, spec', inputs⟩ :=
    second.after (costs.mono le_rfl le_rfl (sub_zero _).le) (out.trans .inr)
  replace inputs i := inputs i fun _ => inr_ne_inl
  have ancilla (m : μ) : ∃ p, out' m = inr p := by
    rcases h : out' m with i | p
    exacts [((inputs i).1 m h).elim, ⟨p, rfl⟩]
  choose place placed using ancilla
  exact ⟨fun R c u m => b.act R c (u ⧺ 0) (out' m), ⟨B, ‹_›, b,
    ⟨place, fun m m' h => out'.injective (by rw [placed, placed, h])⟩,
    costs.mono le_rfl le_rfl (sub_zero _).ge, fun R c u =>
      ⟨fun i => ((inputs i).2 R c u).trans ((spec R c u).1 i), fun m => congrArg _ (placed m).symm,
        (sign R c u).trans (spec R c u).2.2⟩⟩,
    fun R c u ω given => funext (spec' R c u ω (given ▸ (spec R c u).2.1))⟩

/-- Connect the inputs and the outputs to other qubits. -/
theorem rewire {x' : Ω → Bits ι'} {y' : Ω → Bits κ'} (h : Turns g d x y) (e : ι → ι') (e' : κ' → κ)
    (inputs : ∀ ω i, x' ω (e i) = x ω i) (outputs : ∀ ω k, y ω (e' k) = y' ω k)
    (distinct : Injective e := by distinct_qubits) (distinct' : Injective e' := by distinct_qubits) :
    Turns g d x' y' :=
  (((wires e inputs).trans h).trans (wires e' outputs)).mono (by simp) (by simp)

theorem congr {x' : Ω → Bits ι} {y' : Ω → Bits κ} (h : Turns g d x y) (inputs : ∀ ω i, x' ω i = x ω i)
    (outputs : ∀ ω k, y ω k = y' ω k) : Turns g d x' y' := h.rewire id id inputs outputs

theorem comap (h : Turns g d x y) (π : Ω' → Ω) : Turns g d (fun ω => x (π ω)) fun ω => y (π ω) := fun W =>
  let ⟨A, finite, a, out, costs, sign, spec⟩ := h W
  ⟨A, finite, a, out, costs, sign, fun R c ω => spec R c (π ω)⟩

/-- Other qubits wait. -/
theorem beside (h : Turns g d x y) (other : Ω → Bits K) :
    Turns g d (fun ω => other ω ⧺ x ω) fun ω => other ω ⧺ y ω := by
  intro W
  obtain ⟨A, _, a, out, costs, sign, spec⟩ := h W
  let e : ι ⊕ A ↪ (K ⊕ ι) ⊕ A := Embedding.inr.sumMap (.refl A)
  have apart (k p) : e p ≠ inl (inl k) := by rcases p with p | p <;> nofun
  have start (u : Bits (K ⊕ ι)) : (u ⧺ 0) ∘ e = u ∘ inr ⧺ 0 := by funext p; cases p <;> rfl
  obtain ⟨a', costs, placed⟩ := costs.place e
  refine ⟨A, ‹_›, a', ⟨(fun k => inl (inl k)) ⧺ fun k => e (out k), ?_⟩, costs,
    fun R c u => by rw [(placed ..).2.2, start, sign], ?_⟩
  · rintro (p | p) (q | q) h
    exacts [congrArg inl (inl.inj (inl.inj h)), (apart _ _ h.symm).elim, (apart _ _ h).elim,
      congrArg inr (out.injective (e.injective h))]
  · rintro R c ω (k | k)
    · exact (placed R c _).2.1 _ (apart k)
    · exact ((placed R c _).1 (out k)).trans (by rw [start]; exact spec R c ω k)

/-- Copies of the circuit run side by side. -/
theorem parallel [Fintype J] (h : Turns g d x y) (π : Ω' → J → Ω) :
    Turns (Fintype.card J * g) d (fun ω (p : J × ι) => x (π ω p.1) p.2)
      fun ω (p : J × κ) => y (π ω p.1) p.2 := by
  intro W
  obtain ⟨A, _, a, out, costs, sign, spec⟩ := h W
  let E : J × (ι ⊕ A) ↪ J × ι ⊕ J × A := ⟨fun p => p.2.map (Prod.mk p.1) (Prod.mk p.1), by
    rintro ⟨j, p | p⟩ ⟨j', q | q⟩ <;> simp⟩
  have start (u : Bits (J × ι)) (j : J) : (fun q => (u ⧺ 0) (E (j, q))) = (fun i => u (j, i)) ⧺ 0 := by
    funext p; cases p <;> rfl
  exact ⟨J × A, inferInstance, a.spread E fun _ => id, ((Embedding.refl J).prodMap out).trans E,
    (costs.spread E _).mono le_rfl le_rfl (by linarith),
    fun R c u => Finset.sum_eq_zero fun j _ => by rw [start, sign],
    fun R c ω p => (a.spread_inside E _ R c _ p.1 (out p.2)).trans
      (by rw [start]; exact spec R c (π ω p.1) p.2)⟩

/-- A circuit changes some of the qubits and leaves the others. -/
theorem inside {x' : Ω → Bits ι} {u v : Ω → Bits Q} (h : Turns g d x x') (e : ι → Q)
    (distinct : Injective e) (changed : ∀ ω i, u ω (e i) = x ω i ∧ v ω (e i) = x' ω i)
    (kept : ∀ ω q, (∀ i, e i ≠ q) → u ω q = v ω q) : Turns g d u v := by
  let Rest := {q // ∀ i, e i ≠ q}
  have source (q : Q) : ∃ p : Rest ⊕ ι, (Subtype.val ⧺ e) p = q := by
    by_cases used : ∃ i, e i = q
    exacts [used.imp' inr fun _ => id, ⟨inl ⟨q, fun i hi => used ⟨i, hi⟩⟩, rfl⟩]
  choose out back using source
  refine (h.beside fun ω (q : Rest) => u ω q.1).rewire (Subtype.val ⧺ e) out
    (fun ω => by rintro (q | i); exacts [rfl, (changed ω i).1]) (fun ω q => ?_) ?_
    (LeftInverse.injective back)
  · refine Eq.trans ?_ (congrArg (v ω) (back q))
    rcases out q with q | i
    exacts [kept ω q.1 q.2, (changed ω i).2.symm]
  · rintro (p | i) (q | j) h
    exacts [congrArg inl (Subtype.ext h), (p.2 j h.symm).elim, (q.2 i h).elim, congrArg inr (distinct h)]

/-- Add one register to another. -/
theorem add [Fintype ι] (u v : Ω → Bits ι) :
    Turns (Fintype.card ι * 2) 2 (fun ω => u ω ⧺ v ω) fun ω => u ω ⧺ fun i => u ω i + v ω i := by
  have one : Turns 2 2 (fun (p : Bit × Bit) b => cond b p.1 p.2) fun p b => cond b p.1 (p.1 + p.2) :=
    gate (by simp) (fun z b => cond b (z true) (z true + z false)) (fun z => funext fun
      | true => rfl
      | false => (by decide : ∀ a b : Bit, a + (a + b) = b) _ _) fun _ _ => rfl
  exact (one.parallel fun ω i => (u ω i, v ω i)).rewire (fun p => cond p.2 (inl p.1) (inr p.1))
    ((·, true) ⧺ (·, false)) (by rintro ω ⟨i, _ | _⟩ <;> rfl) (by rintro ω (i | i) <;> rfl)

/-- Copies of a register, beside the original. -/
theorem fanOut [Fintype ι] (x : Ω → Bits ι)
  (J : Type) [Fintype J] {n : ℕ} (few : Fintype.card J ≤ 2 ^ n) :
    Turns (Fintype.card J * Fintype.card ι * 2) (2 * n + 2) x fun ω => x ω ⧺
      fun p : J × ι => x ω p.2 := by
  intro W
  obtain ⟨A, _, a, out, costs, spec⟩ := Gadget.fanOut (W := W) (ι := ι) n J few
  exact ⟨A, ‹_›, a, (Embedding.refl ι).sumMap out, costs.mono le_rfl le_rfl (sub_zero _).le,
    fun R c u => (spec R c u).2.2, fun R c ω => Sum.forall.2 ⟨(spec R c _).1, (spec R c _).2.1⟩⟩

end Turns
end ShannonKEM.KEM.Simulation
