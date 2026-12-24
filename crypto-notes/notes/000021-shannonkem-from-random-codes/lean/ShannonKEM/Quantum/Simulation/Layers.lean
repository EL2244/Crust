import ShannonKEM.Quantum.Programs.Embedding
import ShannonKEM.Quantum.Simulation.Actions
/-!
# Layers of gates as instructions

A signed permutation of the values of three qubits is a gate, and such gates on different qubits form a
layer. `Performable` says that some instructions apply a given operator at a given cost.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Shared.Quantum
variable {W W₀ Q Port J : Type} {g g' d d' r r' : ℝ}

/-- The sign `(-1)^b`. -/
def sgn (b : Bit) : ℂ := if b = 0 then 1 else -1

theorem zero_or_one : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

@[simp] theorem sgn_zero : sgn 0 = 1 := ite_eq_left rfl
@[simp] theorem sgn_one : sgn 1 = -1 := ite_eq_right (by decide)

theorem sgn_add (a b : Bit) : sgn (a + b) = sgn a * sgn b := by
  rcases zero_or_one a with rfl | rfl <;> rcases zero_or_one b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

/-- A signed permutation of the values of the qubits `q`. -/
def monomial (q : Port → Q) (π : Bits Port → Bits Port) (φ : Bits Port → Bit) (ψ : Ket (Bits Q)) :
    Ket (Bits Q) := fun z => sgn (φ (z ∘ q)) * ψ (extend q (π (z ∘ q)) z)

theorem eq_extend {q : Port → Q} (distinct : Injective q) {x : Bits Port} {y z : Bits Q}
    (inside : ∀ p, y (q p) = x p) (outside : ∀ a, (∀ p, q p ≠ a) → y a = z a) : y = extend q x z := by
  funext a
  by_cases h : ∃ p, q p = a
  · obtain ⟨p, rfl⟩ := h
    rw [distinct.extend_apply, inside]
  · rw [extend_apply' _ _ _ h, outside a fun p hp => h ⟨p, hp⟩]

theorem monomial_id {q : Port → Q} (distinct : Injective q) (ψ : Ket (Bits Q)) :
    monomial q (fun x => x) (fun _ => 0) ψ = ψ := funext fun z => by
  rw [monomial, ← eq_extend distinct (x := z ∘ q) (y := z) (fun _ => rfl) fun _ _ => rfl, sgn_zero, one_mul]

/-- On at most three qubits, a signed involution is a gate. -/
theorem exists_gate [Fintype Port] (small : Fintype.card Port ≤ 3) {q : Port → Q}
    (distinct : Injective q) {π : Bits Port → Bits Port} (undo : ∀ x, π (π x) = x)
    (φ : Bits Port → Bit) :
    ∃ gate : Gate Q, gate.apply = monomial q π φ ∧ ∀ a, ∃ p, q p = gate.qubits a := by
  obtain ⟨n, small, ⟨e⟩⟩ : ∃ n, n ≤ 3 ∧ Nonempty (Port ≃ Fin n) := ⟨_, small, ⟨Fintype.equivFin Port⟩⟩
  have back (x : Bits Port) : (x ∘ e.symm) ∘ e = x := funext fun p => by simp
  obtain ⟨σ, hσ⟩ : ∃ σ : Bits (Fin n) → Bits (Fin n), ∀ y, σ y = π (y ∘ e) ∘ e.symm := ⟨_, fun _ => rfl⟩
  have twice (y) : σ (σ y) = y := by rw [hσ, hσ, back, undo]; exact funext fun i => by simp
  refine ⟨⟨n, small, ⟨q ∘ e.symm, distinct.comp e.symm.injective⟩,
    Matrix.of fun y x => if x = σ y then sgn (φ (y ∘ e)) else 0, ?_⟩, ?_, fun _ => ⟨_, rfl⟩⟩
  · refine Matrix.ext fun x x' => ?_
    rw [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_eq_single (σ x) fun y hy => by
      have : x ≠ σ y := fun h => hy (by rw [h, twice])
      simp [this]]
    by_cases same : x = x'
    · rcases zero_or_one (φ (σ x' ∘ e)) with h | h <;> simp [same, twice, h]
    · simp [twice, same, Ne.symm same]
  · funext ψ z
    show ∑ x, (if x = σ ((z ∘ q) ∘ e.symm) then sgn (φ (((z ∘ q) ∘ e.symm) ∘ e)) else 0) *
      ψ (extend (q ∘ e.symm) x z) = _
    rw [Fintype.sum_eq_single (σ ((z ∘ q) ∘ e.symm)) fun x hx => by rw [ite_eq_right hx, zero_mul],
      ite_eq_left rfl, hσ, back]
    refine congrArg (_ * ψ ·) (eq_extend distinct (fun p => ?_) fun a ha =>
      extend_outside _ _ fun _ => ha _)
    simpa using (distinct.comp e.symm.injective).extend_apply (π (z ∘ q) ∘ e.symm) z (e p)

theorem injective_row (E : J × Port ↪ Q) (j : J) : Injective fun p => E (j, p) :=
  fun _ _ h => congrArg Prod.snd (E.injective h)

/-- Signed permutations of different qubits, one after another, act as they do at the same time. -/
theorem foldl_monomial (E : J × Port ↪ Q) (π : J → Bits Port → Bits Port) (φ : J → Bits Port → Bit)
    {l : List J} (nodup : l.Nodup) (ψ : Ket (Bits Q)) (z y : Bits Q)
    (inside : ∀ j ∈ l, ∀ p, y (E (j, p)) = π j (fun p => z (E (j, p))) p)
    (outside : ∀ a, (∀ j ∈ l, ∀ p, E (j, p) ≠ a) → y a = z a) :
    l.foldl (fun ψ j => monomial (fun p => E (j, p)) (π j) (φ j) ψ) ψ z =
      sgn (l.map fun j => φ j fun p => z (E (j, p))).sum * ψ y := by
  induction l generalizing ψ y with
  | nil =>
    obtain rfl : y = z := funext fun a => outside a (by simp)
    simp
  | cons j l ih =>
    rw [List.nodup_cons] at nodup
    have row := injective_row E j
    rw [List.foldl_cons, ih nodup.2 _ (extend (fun p => E (j, p)) (fun p => z (E (j, p))) y)]
    · rw [monomial, extend_comp row, ← eq_extend row (inside j List.mem_cons_self)
        fun a ha => (extend_outside _ _ ha).symm, List.map_cons, List.sum_cons, sgn_add]
      ring
    · intro i hi p
      rw [extend_outside (v := fun p => E (j, p)) (q := E (i, p)) _ _ fun p' h =>
        nodup.1 ((Prod.mk.inj (E.injective h)).1 ▸ hi)]
      exact inside i (List.mem_cons_of_mem _ hi) p
    · intro a ha
      by_cases h : ∃ p, E (j, p) = a
      · obtain ⟨p, rfl⟩ := h
        exact row.extend_apply _ _ p
      · rw [extend_apply' _ _ _ h]
        exact outside a (List.forall_mem_cons.2 ⟨fun p hp => h ⟨p, hp⟩, ha⟩)

/-- What a circuit that is its own inverse does to a state. -/
def Action.apply (a : Action W Q) (R : RandomFunction) (c : Bits W) (ψ : Ket (Bits Q)) :
    Ket (Bits Q) := fun z => sgn (a.phase R c z) * ψ (a.act R c z)

theorem Action.eq_spread [Fintype J] (b : Action W₀ Port) (E : J × Port ↪ Q) (w : J → W₀ → W) (R c)
    {y z : Bits Q} (inside : ∀ j p, y (E (j, p)) = b.act R (c ∘ w j) (fun q => z (E (j, q))) p)
    (outside : ∀ a, (∀ p, E p ≠ a) → y a = z a) : y = (b.spread E w).act R c z := by
  dsimp only [Action.spread]
  exact eq_extend E.injective (fun p => inside p.1 p.2) outside

theorem Action.apply_spread [Fintype J] (b : Action W₀ Port) (E : J × Port ↪ Q) (w : J → W₀ → W)
    (R c ψ) : (b.spread E w).apply R c ψ = Finset.univ.toList.foldl
      (fun ψ j => monomial (fun p => E (j, p)) (b.act R (c ∘ w j)) (b.phase R (c ∘ w j)) ψ) ψ := by
  funext z
  rw [foldl_monomial E _ _ (Finset.nodup_toList _) ψ z ((b.spread E w).act R c z)
    (fun j _ p => b.spread_inside E w R c z j p)
    fun a ha => b.spread_outside E w R c z fun ⟨p, hp⟩ => ha p.1 (by simp) p.2 hp,
    Finset.sum_map_toList]
  rfl

variable [Fintype Q] [DecidableEq Q]

/-- The instructions `l` apply the operator `U`, which may depend on the wires. They have `g` gates
in `d` layers, and `r` exchanges of names. -/
structure Performs (l : List (Instruction solverQueries W Q)) (g d r : ℝ)
    (U : RandomFunction → Bits W → Ket (Bits Q) → Ket (Bits Q)) : Prop where
  coherent : .restart ∉ l
  gates : ((l.map Instruction.gateCount).sum : ℕ) ≤ g
  depth : ((l.map Instruction.layers).sum : ℕ) ≤ d
  steps : ((l.map Instruction.classicalCost).sum : ℕ) ≤ 2 * g + r
  mean_eq : ∀ (R : RandomFunction) f rest s ψ,
    mean (fun _ => R) f (l ++ rest) s ψ = mean (fun _ => R) f rest s (U R s.wires ψ)

/-- Some instructions with `g` gates in `d` layers apply `U`. -/
def Performable (g d r : ℝ) (U : RandomFunction → Bits W → Ket (Bits Q) → Ket (Bits Q)) : Prop :=
  ∃ l, Performs l g d r U

namespace Performable
variable {U V : RandomFunction → Bits W → Ket (Bits Q) → Ket (Bits Q)}

theorem congr (h : Performable g d r U) (gates : g ≤ g') (depth : d ≤ d')
    (same : ∀ R c ψ, U R c ψ = V R c ψ) (names : r ≤ r' := by linarith) : Performable g' d' r' V := by
  obtain ⟨l, h⟩ := h
  exact ⟨l, h.coherent, h.gates.trans gates, h.depth.trans depth, h.steps.trans (by linarith),
    fun R f rest s ψ => by rw [h.mean_eq, same]⟩

theorem nothing : Performable 0 0 0 fun _ (_ : Bits W) (ψ : Ket (Bits Q)) => ψ :=
  ⟨[], by simp, by simp, by simp, by simp, fun _ _ _ _ _ => rfl⟩

theorem andThen (first : Performable g d r U) (second : Performable g' d' r' V) :
    Performable (g + g') (d + d') (r + r') fun R c ψ => V R c (U R c ψ) := by
  obtain ⟨l, h⟩ := first
  obtain ⟨l', h'⟩ := second
  refine ⟨l ++ l', by simp [h.coherent, h'.coherent], ?_, ?_, ?_,
    fun R f rest s ψ => by rw [List.append_assoc, h.mean_eq, h'.mean_eq]⟩ <;>
    rw [List.map_append, List.sum_append, Nat.cast_add]
  exacts [add_le_add h.gates h'.gates, add_le_add h.depth h'.depth, by linarith [h.steps, h'.steps]]

/-- A layer of gates, each with at most one classical control. -/
theorem layer {l : List J} (nodup : l.Nodup) (control : J → Option W) (gate : J → Gate Q)
    (disjoint : ∀ i j a b, (gate i).qubits a = (gate j).qubits b → i = j) :
    Performable l.length 1 0 fun _ (c : Bits W) ψ =>
      l.foldl (fun ψ j => if ∀ w ∈ control j, c w = 1 then (gate j).apply ψ else ψ) ψ := by
  refine ⟨[.gates (l.map fun j => ((control j).toList, gate j))
    (List.pairwise_map.2 (nodup.imp fun h a b same => h (disjoint _ _ a b same)))], by simp,
    by simp [Instruction.gateCount], by simp [Instruction.layers], ?_, fun R f rest s ψ => ?_⟩
  · have few : (l.map fun j => (control j).toList.length + 1).sum ≤ 2 * l.length := by
      clear nodup
      induction l with
      | nil => simp
      | cons j l ih =>
        have : (control j).toList.length ≤ 1 := by cases control j <;> simp
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Instruction.classicalCost,
      List.map_map, add_zero]
    exact_mod_cast few
  · refine congrArg (mean _ f rest s) ?_
    simp only [List.foldl_map, Option.mem_toList, Option.mem_def]

end Performable

/-- A layer of signed involutions of at most three qubits. -/
theorem performable_monomials [Fintype J] [Fintype Port] (small : Fintype.card Port ≤ 3)
    (E : J × Port ↪ Q) (control : J → Option W) {π : Bits Port → Bits Port} (undo : ∀ x, π (π x) = x)
    (φ : Bits Port → Bit) : Performable (Fintype.card J) 1 0 fun _ (c : Bits W) ψ =>
      Finset.univ.toList.foldl
        (fun ψ j => if ∀ w ∈ control j, c w = 1 then monomial (fun p => E (j, p)) π φ ψ else ψ) ψ := by
  choose gate acts within using fun j => exists_gate small (injective_row E j) undo φ
  refine (Performable.layer (Finset.nodup_toList Finset.univ) control gate fun i j a b h => ?_).congr
    (by simp) le_rfl fun _ _ _ => by simp only [acts]
  obtain ⟨p, hp⟩ := within i a
  obtain ⟨p', hp'⟩ := within j b
  exact congrArg Prod.fst (E.injective (hp.trans (h.trans hp'.symm)))

/-- A layer of exchanges of names. -/
theorem performable_swaps (E : J × Bool ↪ Q) (w : J → W) (l : List J) :
    Performable 0 0 l.length fun _ (c : Bits W) ψ => l.foldl (fun ψ j =>
      monomial (fun p => E (j, p)) (fun x => if c (w j) = 1 then x ∘ not else x) (fun _ => 0) ψ) ψ := by
  induction l with
  | nil => exact Performable.nothing.congr le_rfl le_rfl (fun _ _ _ => rfl) (by simp)
  | cons j l ih =>
    have one : Performable 0 0 1 fun _ (c : Bits W) (ψ : Ket (Bits Q)) =>
        if c (w j) = 1 then fun z => ψ (z ∘ Equiv.swap (E (j, true)) (E (j, false))) else ψ :=
      ⟨[.rename (w j) (E (j, true)) (E (j, false))], by simp, by norm_num [Instruction.gateCount],
        by simp [Instruction.layers], by norm_num [Instruction.classicalCost], fun _ _ _ _ _ => rfl⟩
    refine (one.andThen ih).congr (by simp) (by simp) (fun _ c ψ => congrArg (List.foldl _ · l) ?_)
      (by rw [List.length_cons, Nat.cast_succ]; linarith)
    by_cases lit : c (w j) = 1
    · funext z
      simp only [ite_eq_left lit, monomial, sgn_zero, one_mul]
      exact congrArg ψ (eq_extend (injective_row E j) (by rintro (_ | _) <;> simp) fun a ha =>
        congrArg z (Equiv.swap_apply_of_ne_of_ne (ha true).symm (ha false).symm))
    · simp only [ite_eq_right lit, monomial_id (injective_row E j)]

end ShannonKEM.KEM.Simulation
