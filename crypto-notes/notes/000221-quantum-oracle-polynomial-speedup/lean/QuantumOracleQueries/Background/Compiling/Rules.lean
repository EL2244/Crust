import QuantumOracleQueries.Background.Compiling.Lists
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Putting circuits together in polynomial time

Ancillas end as they started, so circuits that run one after another can share them.
-/

noncomputable section
namespace QuantumOracleQueries.Compiles
open Matrix Function Complexity Shared.Quantum

variable {α α' M : Type} [Coded M] {e : α → Tree} {e' : α' → Tree} {O : M → QGate}
  {ι κ : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)] {U V : ∀ a, Op (ι a → Bool)}

protected theorem congr (h : Compiles e U O) (eq : ∀ a, V a = U a) : Compiles e V O := funext eq ▸ h

/-- A classical computation may choose the parameter. -/
protected theorem pull (h : Compiles e U O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Compiles e' (fun a => U (φ a)) O :=
  let ⟨_, _, hk, hcode, correct⟩ := h.circuit
  ⟨h.listed.pull φ hφ, _, _, hk.pull φ hφ, hcode.pull φ hφ, fun a => correct (φ a)⟩

theorem isUnitary (h : Compiles e U Empty.elim) (a : α) : IsUnitary (U a) :=
  let ⟨_, _, _, _, correct⟩ := h.circuit
  (correct a).isUnitary (isUnitary_circuitOp _ isUnitary_standardGate _)

/-! ## Qubits and ancillas -/

/-- The circuit may be written for other qubits, and its ancillas may have any names. -/
theorem of_circuit {μ : α → Type} [∀ a, Fintype (μ a)] [∀ a, DecidableEq (μ a)] [∀ a, Coded (μ a)]
    {code : ∀ a, List ((ℕ ⊕ M) × List (μ a))} (w : ∀ a, μ a ↪ ι a ⊕ κ a) (hι : Listed e ι) (hκ : Listed e κ)
    (hcode : PTime e code) (hw : PTime (ext e μ) fun p => w p.1 p.2)
    (correct : ∀ a, Implements (onWires (w a) (circuitOp (Sum.elim numberedGate O) (code a))) (U a)) : Compiles e U O := by
  obtain ⟨number, hnumber, -⟩ := hκ.exists_equivFin
  refine ⟨hι, fun a => Fintype.card (κ a), fun a => (code a).map fun c =>
    (c.1, c.2.map fun i => Sum.elim (fun i => .inl i) (fun j => .inr (number a j)) (w a i)), by ptime, by ptime, fun a => ?_⟩
  have moved := (correct a).relabel (.refl (ι a)) (number a).toEmbedding
  rwa [onWires_refl, onWires_onWires, ← circuitOp_move] at moved

/-- A circuit may be moved to some of the qubits of a larger register. -/
protected theorem onWires {w : ∀ a, ι a ↪ κ a} (hU : Compiles e U O) (hκ : Listed e κ) (hw : PTime e fun a i => w a i) :
    Compiles e (fun a => onWires (w a) (U a)) O := by
  obtain ⟨k, code, hk, hcode, correct⟩ := hU.circuit
  refine of_circuit (fun a => (w a).sumMap (.refl (Fin (k a)))) hκ (.fin hk) hcode ?_ fun a => (correct a).relabel _ _
  have move {w : ∀ a, ι a → κ a} (hw : PTime e w) :
      PTime (ext e fun a => ι a ⊕ Fin (k a)) fun p => Sum.elim (fun i => Sum.inl (w p.1 i)) (fun j => Sum.inr j) p.2 := by ptime
  exact move hw

/-- Qubits that start and end in `|0⟩` count as ancillas. -/
protected theorem hide {V : ∀ a, Op (ι a ⊕ κ a → Bool)} (hV : Compiles e V O) (h : ∀ a, Implements (V a) (U a)) :
    Compiles e U O := by
  obtain ⟨k, code, hk, hcode, correct⟩ := hV.circuit
  refine of_circuit (fun a => (Equiv.sumAssoc (ι a) (κ a) (Fin (k a))).toEmbedding) hV.listed.of_sum_left
    (hV.listed.of_sum_right.sum (.fin hk)) hcode ?_ fun a => (correct a).trans (h a)
  refine PTime.congr (f := fun p => Sum.elim (Sum.elim (fun i => .inl i) fun j => .inr (.inl j)) (fun j => .inr (.inr j)) p.2)
    (by ptime) ?_
  rintro ⟨a, (_ | _) | _⟩ <;> rfl

/-- From some number on, any number of ancillas will do. -/
theorem padded (h : Compiles e U O) : ∃ k : α → ℕ, PTime e k ∧ ∀ K : α → ℕ, PTime e K →
    ∃ code : ∀ a, List ((ℕ ⊕ M) × List (ι a ⊕ Fin (K a))), PTime e code ∧
      ∀ a, k a ≤ K a → Implements (circuitOp (Sum.elim numberedGate O) (code a)) (U a) := by
  obtain ⟨k, code, hk, hcode, correct⟩ := h.circuit
  refine ⟨k, hk, fun K hK => ⟨fun a => if le : k a ≤ K a then (code a).map fun c =>
    (c.1, c.2.map fun i => Sum.elim (fun i => .inl i) (fun j => .inr (Fin.castLE le j)) i) else [], by ptime, fun a le => ?_⟩⟩
  have moved := (correct a).relabel (.refl (ι a)) (Fin.castLEEmb le)
  rw [onWires_refl, ← circuitOp_move] at moved
  simp only [dite_eq_left le]
  exact moved

/-! ## Products and choices -/

protected theorem one (hι : Listed e ι) : Compiles e (fun a => (1 : Op (ι a → Bool))) O :=
  ⟨hι, fun _ => 0, fun _ => [], .const 0, .nil, fun _ => implements_one⟩

/-- One circuit after another. -/
protected theorem mul (hU : Compiles e U O) (hV : Compiles e V O) : Compiles e (fun a => U a * V a) O := by
  obtain ⟨k, hk, second⟩ := hU.padded
  obtain ⟨l, hl, first⟩ := hV.padded
  obtain ⟨code, hcode, correct⟩ := first _ (hk.addNat hl)
  obtain ⟨code', hcode', correct'⟩ := second _ (hk.addNat hl)
  refine ⟨hU.listed, _, _, hk.addNat hl, hcode.append hcode', fun a => ?_⟩
  rw [circuitOp_append]
  exact (correct' a (Nat.le_add_right ..)).mul (correct a (Nat.le_add_left ..))

/-- The machine that writes the circuit may distinguish cases. -/
protected theorem cases {c : α → Prop} (hc : PDec e c) (yes : Compiles (sub e c) (fun p => U p.1) O)
    (no : Compiles (sub e fun a => ¬c a) (fun p => U p.1) O) : Compiles e U O := by
  have := Classical.decPred c
  obtain ⟨k, hk, ifYes⟩ := yes.padded
  obtain ⟨l, hl, ifNo⟩ := no.padded
  let K (a) := if h : c a then k ⟨a, h⟩ else l ⟨a, h⟩
  have hK : PTime e K := .dite hc hk hl
  obtain ⟨code, hcode, correct⟩ := ifYes (fun p => K p.1) hK.restrict
  obtain ⟨code', hcode', correct'⟩ := ifNo (fun p => K p.1) hK.restrict
  refine ⟨hc.branch yes.listed no.listed, K, _, hK, PTime.dite (β := fun a => List ((ℕ ⊕ M) × List (ι a ⊕ Fin (K a))))
    (f := fun a h => code ⟨a, h⟩) (g := fun a h => code' ⟨a, h⟩) hc hcode hcode', fun a => ?_⟩
  by_cases h : c a
  · simpa only [dite_eq_left h] using correct ⟨a, h⟩ (by simp [K, h])
  · simpa only [dite_eq_right h] using correct' ⟨a, h⟩ (by simp [K, h])

protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hU : Compiles e U O) (hV : Compiles e V O) :
    Compiles e (fun a => if c a then U a else V a) O :=
  .cases hc ((hU.pull _ ptree_sub).congr fun p => ite_eq_left p.2) ((hV.pull _ ptree_sub).congr fun p => ite_eq_right p.2)

/-- A product with one factor for each member of a list. -/
theorem listProd {β : α → Type} [∀ a, Coded (β a)] {l : ∀ a, List (β a)} {U : ∀ a, β a → Op (ι a → Bool)} (hι : Listed e ι)
    (hl : PTime e l) (hU : Compiles (ext e β) (fun p => U p.1 p.2) O) : Compiles e (fun a => ((l a).map (U a)).prod) O := by
  obtain ⟨k, hk, each⟩ := hU.padded
  obtain ⟨K, hK, enough⟩ : ∃ K : α → ℕ, PTime e K ∧ ∀ a, ∀ b ∈ l a, k ⟨a, b⟩ ≤ K a :=
    ⟨fun a => ((l a).map fun b => k ⟨a, b⟩).sum, by ptime,
      fun a b mem => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨b, mem, rfl⟩)⟩
  obtain ⟨code, hcode, correct⟩ := each (fun p => K p.1) hK.weaken
  refine ⟨hι, K, fun a => (l a).reverse.flatMap fun b => code ⟨a, b⟩, hK,
    PTime.flatMap (γ := fun a => (ℕ ⊕ M) × List (ι a ⊕ Fin (K a))) (f := fun a b => code ⟨a, b⟩) hl.reverse hcode, fun a => ?_⟩
  replace enough := enough a
  beta_reduce
  generalize l a = s at enough
  induction s with
  | nil => exact implements_one
  | cons b s ih =>
    rw [List.forall_mem_cons] at enough
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, circuitOp_append, List.map_cons, List.prod_cons]
    exact (correct ⟨a, b⟩ enough.1).mul (ih enough.2)

/-- A loop of polynomially many steps. -/
protected theorem evolve {U : ∀ a, ℕ → Op (ι a → Bool)} {n : α → ℕ}
    (hU : Compiles (ext e fun _ => ℕ) (fun p => U p.1 p.2) O) (hn : PTime e n) :
    Compiles e (fun a => evolve (U a) (n a)) O := by
  have hι : Listed e ι := hU.listed.pull (fun a => ⟨a, n a⟩) (PTime.ptree_ext (ι := fun _ => ℕ) hn)
  refine (listProd hι hn.range.reverse hU).congr fun a => ?_
  induction n a with
  | zero => rfl
  | succ t ih => simp [evolve_succ, ih, List.range_succ]

/-- Steps that lead from each state of a sequence to the next make one circuit. -/
theorem exists_chain {X : α → Type} {n : α → ℕ} {step : ∀ p : Σ a, Fin (n a), Op (ι p.1 → Bool)}
    (hstep : Compiles (ext e fun a => Fin (n a)) step O) (hι : Listed e ι) (hn : PTime e n)
    (state : ∀ a, ℕ → X a → Ket (ι a → Bool)) (leads : ∀ a j x, step ⟨a, j⟩ *ᵥ state a j x = state a (j + 1) x) :
    ∃ U : ∀ a, Op (ι a → Bool), Compiles e U O ∧ ∀ a x, U a *ᵥ state a 0 x = state a (n a) x := by
  let U (a) (j : ℕ) : Op (ι a → Bool) := if h : j < n a then step ⟨a, j, h⟩ else 1
  have hU : Compiles (ext e fun _ => ℕ) (fun p => U p.1 p.2) O :=
    .cases (c := fun p => p.2 < n p.1) (by ptime)
      ((hstep.pull (e' := sub (ext e fun _ => ℕ) fun p => p.2 < n p.1) (fun p => ⟨p.1.1, p.1.2, p.2⟩) .self).congr
        fun p => dite_eq_left p.2)
      ((Compiles.one ((hι.pull _ ptree_ext).pull _ ptree_sub)).congr fun p => dite_eq_right p.2)
  refine ⟨_, hU.evolve hn, fun a x => ?_⟩
  suffices all : ∀ j ≤ n a, evolve (U a) j *ᵥ state a 0 x = state a j x from all _ le_rfl
  intro j hj
  induction j with
  | zero => exact one_mulVec _
  | succ j ih =>
    rw [evolve_succ_mulVec, ih (Nat.le_of_lt hj), show U a j = _ from dite_eq_left hj]
    exact leads a ⟨j, hj⟩ x

/-- An operator that is built up from a step for each element of `κ a`, in any order. -/
theorem accumulate {V : ∀ a, κ a → Op (ι a → Bool)} (U : ∀ a, Finset (κ a) → Op (ι a → Bool)) (hι : Listed e ι)
    (hκ : Listed e κ) (hV : Compiles (ext e κ) (fun p => V p.1 p.2) O) (start : ∀ a, U a ∅ = 1)
    (step : ∀ a s, ∀ k ∉ s, U a (insert k s) = U a s * V a k) : Compiles e (fun a => U a Finset.univ) O := by
  refine (listProd hι (PTime.allOf hκ).reverse hV).congr fun a => ?_
  suffices all : ∀ l : List (κ a), l.Nodup → U a l.toFinset = (l.reverse.map (V a)).prod by
    simpa only [allOf_eq, toFinset_sorted] using all _ nodup_allOf
  intro l distinct
  induction l with
  | nil => exact start a
  | cons k l ih =>
    rw [List.nodup_cons] at distinct
    rw [List.toFinset_cons, step a _ k (by simpa using distinct.1), ih distinct.2]
    simp

/-! ## Circuits without oracle gates -/

/-- The inverse of a circuit: invert each gate, and reverse their order. -/
protected theorem conjTranspose (hU : Compiles e U Empty.elim) : Compiles e (fun a => (U a)ᴴ) Empty.elim := by
  obtain ⟨k, code, hk, hcode, correct⟩ := hU.circuit
  let inverse (g : ℕ ⊕ Empty) : ℕ ⊕ Empty := Sum.elim (fun k => .inl (inverseNumber k)) (fun _ => g) g
  refine ⟨hU.listed, k, fun a => ((code a).map fun c => (inverse c.1, c.2)).reverse, hk, ?_, fun a => ?_⟩
  · simp only [inverse, inverseNumber]
    ptime
  · rw [circuitOp_reverse _ inverse (by rintro (k | ⟨⟨⟩⟩); exact numberedGate_inverseNumber k)]
    exact (correct a).conjTranspose (isUnitary_circuitOp _ isUnitary_standardGate _)

/-- A circuit need not use its oracle. -/
theorem withOracle (hU : Compiles e U Empty.elim) (O : M → QGate) : Compiles e U O := by
  obtain ⟨k, code, hk, hcode, correct⟩ := hU.circuit
  let name (g : ℕ ⊕ Empty) : ℕ ⊕ M := .inl (Sum.elim (fun k => k) (fun _ => 0) g)
  refine ⟨hU.listed, k, fun a => (code a).map fun c => (name c.1, c.2), hk, by simp only [name]; ptime, fun a => ?_⟩
  rw [circuitOp_rename (Sum.elim numberedGate Empty.elim) name (by rintro (k | ⟨⟨⟩⟩); rfl)]
  exact correct a

end QuantumOracleQueries.Compiles
