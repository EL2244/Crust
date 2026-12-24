import ShannonKEM.Quantum.Games.ChainWork
import ShannonKEM.Quantum.Reprogramming.Unpredictable
/-!
# Halted runs

The load of the queries that carry a given salt can be observed: halt the program at one query, measure
the salt and compare. The load is a weighted sum of the probabilities that these halted programs accept.
So a comparison between two games that holds for all programs also holds for the load.
-/
noncomputable section
namespace ShannonKEM.KEM.Reprogramming
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q In : Type} [Fintype Q] [DecidableEq Q]

/-- `l'` needs no more than `l` and one comparison. -/
structure Halts (l l' : List (Instruction I W Q)) : Prop where
  steps : (l'.map Instruction.classicalCost).sum ≤ (l.map Instruction.classicalCost).sum + 1024
  asked : (l'.map Instruction.askedCost).sum ≤ (l.map Instruction.askedCost).sum
  gates : (l'.map Instruction.plainGates).sum ≤ (l.map Instruction.plainGates).sum + 256
  queries : (l'.map Instruction.queryCount).sum ≤ (l.map Instruction.queryCount).sum
  depth : ∀ d, longestPhase Instruction.layers d l' ≤ longestPhase Instruction.layers d l
  mass : ∀ (O : I.Oracles) β (ω : I.Weight), 0 ≤ β → (∀ k q, 0 ≤ ω k q) →
    ∀ s ψ, queryMass O (9 / 2) β ω l' s ψ ≤ queryMass O (9 / 2) β ω l s ψ

theorem Halts.cons {l l' : List (Instruction I W Q)} (h : Halts l l') (i) : Halts (i :: l) (i :: l') := by
  obtain ⟨_, _, _, _, depth, mass⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun d => ?_,
    fun O β ω hβ hω s ψ => add_le_add le_rfl (stepMean_mono O i s ψ (mass O β ω hβ hω))⟩
  iterate 4 (simp only [List.map_cons, List.sum_cons]; omega)
  cases i with
  | restart => have := depth 0; simp only [longestPhase]; omega
  | _ => exact depth _

/-- Clear the wire `w` unless the wires `src` hold `v` at the listed positions. -/
def comparisons (w : W) (src : Fin 256 → W) (v : Bits (Fin 256)) (positions : List (Fin 256)) :
    List (Instruction I W Q) :=
  positions.map fun i => .classical (.gate (fun a c => if c = v i then a else 0) w (src i) w)

/-- Set the wire `w` to whether the wires `src` hold `v`. -/
def compare (w : W) (src : Fin 256 → W) (v : Bits (Fin 256)) : List (Instruction I W Q) :=
  .classical (.gate (fun _ _ => 1) w w w) :: comparisons w src v (List.finRange 256)

variable {w : W} {src : Fin 256 → W} {v : Bits (Fin 256)}

theorem mean_compare (free : ∀ i, w ≠ src i) (O : I.Oracles) (s : State W) (ψ : Ket (Bits Q)) :
    mean O (fun s => oneIf (s.wires w = 1)) (compare w src v) s ψ =
      oneIf (s.wires ∘ src = v) * normSq ψ := by
  have here (op a b) (s : State W) :
      ((Step.gate op a b w).run O s).wires w = op (s.wires a) (s.wires b) :=
    Function.Injective.extend_apply (f := fun _ : Unit => w) (fun _ _ _ => rfl)
      (fun _ => op (s.wires a) (s.wires b)) s.wires ()
  have there (op a b) (s : State W) (i) :
      ((Step.gate op a b w).run O s).wires (src i) = s.wires (src i) :=
    Function.extend_apply' (f := fun _ : Unit => w) (fun _ => op (s.wires a) (s.wires b)) s.wires
      (src i) fun ⟨_, e⟩ => free i e
  have loop (l) : ∀ s, mean O (fun s => oneIf (s.wires w = 1)) (comparisons w src v l) s ψ =
      oneIf (s.wires w = 1 ∧ ∀ i ∈ l, s.wires (src i) = v i) * normSq ψ := by
    induction l with
    | nil => simp [comparisons, mean_nil, mul_comm]
    | cons i l ih =>
      refine fun s => (ih _).trans ?_
      by_cases h : s.wires (src i) = v i <;> simp [here, there, h]
  rw [compare, mean_classical, loop]
  simp [here, there, funext_iff]

/-- A comparison may take the place of any instructions, and a measurement that of a layer of queries. -/
theorem halts_compare (layers : 1 ≤ I.hashLayers) (l : List (Instruction I W Q)) :
    Halts l (compare w src v) ∧ ∀ n registers qubits outcomes,
      Halts (.queries n registers :: l) (.measure 256 qubits outcomes :: compare w src v) := by
  have loop (p : List (Fin 256)) : let c : List (Instruction I W Q) := comparisons w src v p
      (c.map Instruction.classicalCost).sum = p.length ∧ (c.map Instruction.askedCost).sum = 0 ∧
      (c.map Instruction.plainGates).sum = 0 ∧ (c.map Instruction.queryCount).sum = 0 ∧
      (∀ d, longestPhase Instruction.layers d c = d) ∧ ∀ O α β ω s ψ, queryMass O α β ω c s ψ = 0 := by
    induction p with
    | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    | cons i p ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      exact ⟨(add_comm 1 _).trans (congrArg (· + 1) h1), (zero_add _).trans h2, (zero_add _).trans h3,
        (zero_add _).trans h4, h5, fun _ _ _ _ _ _ => (zero_add _).trans (h6 ..)⟩
  have grows (l : List (Instruction I W Q)) : ∀ d, d ≤ longestPhase Instruction.layers d l := by
    induction l with
    | nil => exact fun _ => le_rfl
    | cons i l ih =>
      cases i with
      | restart => exact fun _ => le_max_left ..
      | _ => exact fun _ => (Nat.le_add_right ..).trans (ih _)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := loop (List.finRange 256)
  rw [List.length_finRange] at h1
  unfold compare
  generalize (comparisons w src v (List.finRange 256) : List (Instruction I W Q)) = c at *
  refine ⟨?_, fun _ _ _ _ => ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, fun d => ?_, fun O β ω hβ hω s ψ => ?_⟩
    iterate 4 (simp only [List.map_cons, List.sum_cons, h1, h2, h3, h4, Instruction.classicalCost,
      Step.cost, Instruction.askedCost, Instruction.plainGates, Instruction.queryCount]; omega)
    · have := grows l d
      have := grows l (d + I.hashLayers)
      simp only [longestPhase, h5, Instruction.layers]
      omega
    · refine le_trans ?_ (queryMass_nonneg _ _ _ _ (by norm_num) hβ hω)
      simp only [queryMass_cons, ownMass, stepMean, h6, add_zero, Finset.sum_const_zero, le_refl]

theorem exists_free_wire (spare : Fin 320 ↪ W) (src : Fin 256 → W) : ∃ w, ∀ i, w ≠ src i := by
  by_contra! h
  choose f hf using h
  have := Fintype.card_le_of_injective (fun j => f (spare j)) fun a b e =>
    spare.injective ((hf _).trans ((congrArg src e).trans (hf _).symm))
  simp at this

theorem sum_mul_collapse {n : ℕ} (qubits : Fin n → Q) (c : Bits (Fin n) → ℝ) (ψ : Ket (Bits Q)) :
    ∑ x, c x * normSq (collapse qubits x ψ) = ∑ z, c (z ∘ qubits) * ‖ψ z‖ ^ 2 := by
  simp only [normSq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (z ∘ qubits) (fun x _ h => by simp [collapse, h.symm]) (by simp)]
  simp [collapse]

variable (salt : ∀ k, Fin 256 → I.Query k) (v) {β b : ℝ}

/-- A query with the salt `v` weighs what it costs. -/
def saltWeight : I.Weight := fun k q => I.cost k * oneIf (q ∘ salt k = v)

/-- A linear bound on all halted runs gives a bound on the mass. -/
theorem mass_le_of_halts (layers : 1 ≤ I.hashLayers) (spare : Fin 320 ↪ W) (hβ : 0 ≤ β)
    (l : List (Instruction I W Q))
    (Λ : (I.Oracles → State W → Ket (Bits Q) → ℝ) → ℝ)
    (add : ∀ K K', Λ (fun O s ψ => K O s ψ + K' O s ψ) = Λ K + Λ K')
    (mul : ∀ c K, Λ (fun O s ψ => c * K O s ψ) = c * Λ K)
    (h : ∀ l' w, Halts l l' → Λ (fun O s ψ => mean O (fun s => oneIf (s.wires w = 1)) l' s ψ) ≤ b) :
    Λ (fun O s ψ => queryMass O (9 / 2) β (saltWeight v salt) l s ψ) ≤
      (9 / 2 * (l.map Instruction.askedCost).sum +
        β * I.cost I.hash * (l.map Instruction.queryCount).sum) * b := by
  induction l generalizing Λ with
  | nil => simpa [queryMass] using (mul 0 fun _ _ _ => 0).le
  | cons i l ih =>
    have zero : Λ (fun _ _ _ => 0) = 0 := by simpa using mul 0 fun _ _ _ => 0
    have later := ih (fun K => Λ fun O s ψ => stepMean O (K O) s ψ i)
      (fun _ _ => by simp only [stepMean_add, add]) (fun _ _ => by simp only [stepMean_const_mul, mul])
      (fun l' w hl => by simpa only [mean_cons_eq_stepMean] using h _ w (hl.cons i))
    suffices own : Λ (fun _ s ψ => ownMass (9 / 2) β (saltWeight v salt) s ψ i) ≤
        (9 / 2 * i.askedCost + β * I.cost I.hash * i.queryCount) * b by
      simp only [queryMass_cons, add, List.map_cons, List.sum_cons, Nat.cast_add]
      exact (add_le_add own later).trans_eq (by ring)
    rcases i with (_ | _ | _ | ⟨k, query, _⟩) | _ | ⟨n, registers⟩ | _ | _ | _
    case classical.ask =>
      obtain ⟨w, free⟩ := exists_free_wire spare (query ∘ salt k)
      have := h _ w (halts_compare (w := w) (src := query ∘ salt k) (v := v) layers _).1
      simp only [mean_compare free] at this
      simp only [ownMass, saltWeight, mul_assoc, mul, Instruction.askedCost, Instruction.queryCount,
        Nat.cast_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) (by norm_num)
    case queries =>
      let src (j : Fin 256) := spare ⟨j, by omega⟩
      have inj : Function.Injective src := fun _ _ e => Fin.ext (Fin.mk.inj (spare.injective e))
      obtain ⟨w, free⟩ := exists_free_wire spare src
      have sum (t : Finset (Fin n)) : Λ (fun _ _ ψ => ∑ i ∈ t,
          ∑ z, oneIf (queryInput registers z i ∘ salt I.hash = v) * ‖ψ z‖ ^ 2) ≤ t.card * b := by
        induction t using Finset.induction_on with
        | empty => simpa using zero.le
        | insert i t hi ih =>
          have := h _ w ((halts_compare (w := w) (src := src) (v := v) layers l).2 n registers
            (fun j => registers (i, .inl (salt I.hash j))) src)
          simp only [mean_measure, mean_compare free, State.write, Function.extend_comp inj,
            sum_mul_collapse] at this
          simp only [Finset.sum_insert hi, add, Finset.card_insert_of_notMem hi, Nat.cast_succ]
          exact (add_le_add this ih).trans_eq (by ring)
      have := mul_le_mul_of_nonneg_left (sum .univ) (mul_nonneg hβ (Nat.cast_nonneg (I.cost I.hash)))
      rw [← mul] at this
      refine le_trans (le_of_eq (congrArg Λ ?_)) (this.trans_eq ?_)
      · funext _ s ψ
        rw [Finset.sum_comm]
        simp only [ownMass, saltWeight, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      · simp [Instruction.askedCost, Instruction.queryCount, mul_assoc]
    all_goals exact zero.trans_le (by simp [Instruction.askedCost, Instruction.queryCount])

/-- What a program is given in a game. -/
abbrev View (I : QuantumInterface) (In : Type) : Type := I.Oracles × Bits In

/-- **What holds for all halted programs holds for the load of a salt.** -/
theorem load_le_of_halted (layers : 1 ≤ I.hashLayers) (spare : Fin 320 ↪ In)
    {E : QuantumProgram I In Unit} {r : Resources}
    (hE : E.Within r) (hβ : 0 ≤ β) (hb : 0 ≤ b) (μ ν : Law (View I In)) (a : ℝ)
    (h : ∀ G : QuantumProgram I In Unit, G.Within r.halted →
      (∀ O (ω : I.Weight) x, (∀ k q, 0 ≤ ω k q) → G.load O β ω x ≤ E.load O β ω x) →
      μ.ex (fun u => G.accepts u.1 u.2) ≤ a * ν.ex (fun u => G.accepts u.1 u.2) + b) :
    μ.ex (fun u => E.load u.1 β (saltWeight v salt) u.2) ≤
      a * ν.ex (fun u => E.load u.1 β (saltWeight v salt) u.2) +
        (9 / 2 * r.asked + β * I.cost I.hash * r.queries) * b := by
  refine sub_le_iff_le_add'.1 ((mass_le_of_halts v salt (b := b) layers
    ⟨fun j => .inl (spare j), fun _ _ e => spare.injective (Sum.inl.inj e)⟩ hβ E.instructions
    (fun K => μ.ex (fun u => K u.1 (.start u.2) zeroState) -
      a * ν.ex fun u => K u.1 (.start u.2) zeroState)
    (fun _ _ => by simp only [Law.ex_add]; ring) (fun _ _ => by simp only [Law.ex_const_mul]; ring)
    fun l' w halts => ?_).trans (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hE.asked (by norm_num))
      (mul_le_mul_of_nonneg_left hE.queries (by positivity))) hb))
  have cast {m n c : ℕ} {y : ℝ} (h : m ≤ n + c) (h' : (n : ℝ) ≤ y) : (m : ℝ) ≤ y + c :=
    le_trans (by exact_mod_cast h) (add_le_add h' le_rfl)
  have := h { E with instructions := l', output := fun _ => w }
    ⟨cast halts.steps hE.steps, (Nat.cast_le.2 halts.asked).trans hE.asked,
      cast halts.gates hE.plainGates, (Nat.cast_le.2 halts.queries).trans hE.queries,
      (Nat.cast_le.2 (halts.depth 0)).trans hE.depth⟩
    fun O ω x hω => halts.mass O β ω hβ hω _ _
  have output (O x) : QuantumProgram.accepts { E with instructions := l', output := fun _ => w } O x =
      mean O (fun s => oneIf (s.wires w = 1)) l' (.start x) zeroState := by
    refine congrArg (fun f => mean O f l' (.start x) zeroState) (funext fun s => ?_)
    by_cases one : s.wires w = 1
    · exact (ite_eq_left (funext fun _ => one)).trans (oneIf_pos one).symm
    · exact (ite_eq_right fun e => one (congrFun e ())).trans (oneIf_neg one).symm
  simp only [output] at this
  exact sub_le_iff_le_add'.2 this

end ShannonKEM.KEM.Reprogramming
