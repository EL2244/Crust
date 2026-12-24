import AddingPhases.Circuits.Samples
import Shared.Probability.Basic

/-!
# From and to the circuits of the theorem

A distinguisher whose coins are fixed is an experiment. Conversely, an experiment followed by a measurement is a circuit in the
sense of the theorem.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Function Finset Shared.Quantum

variable {N M X Y : Type} [Register X] [Register Y] {kind : N → OracleKind} {s d : ℕ}

/-- One choice of a circuit. -/
abbrev Algorithm (kind : N → OracleKind) (X Y : Type) [Bits X] [Bits Y] : Type :=
  OracleCircuitAlgorithm (gatesOn 3) (fun a => (kind a).Qubits) (Idx X) (Idx Y)

theorem Algorithm.prob_eq (A : Algorithm kind X Y) (o : Tables kind) (x : X) (E : (Idx Y → Bool) → Prop) :
    A.prob (oracles o) (toQubits x) E =
      outcomeProb (fun z => A.circuit.op (oracles o) z (Sum.elim (toQubits x) fun _ => false)) fun z => E (z ∘ A.output) := by
  rw [OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice, inputState_zeros, mulVec_ket]

theorem Algorithm.isState (A : Algorithm kind X Y) (o : Tables kind) (x : X) :
    IsState (A.circuit.op (oracles o) *ᵥ inputState (toQubits x) zeros) :=
  (QOracleCircuit.isUnitary_op (invertibleGates_gatesOn 3).unitary (fun a => (oracles_involution o a).1) _).isState_mulVec
    ((isState_ket _).sideBySide isState_zeros)

/-- The law of the answer of a circuit with one output bit. -/
def Algorithm.answer (A : Algorithm kind X F2) (o : Tables kind) (x : X) : Law F2 :=
  bernoulliBit (A.prob (oracles o) (toQubits x) (· = toQubits (1 : F2)))

theorem Algorithm.mass_answer (A : Algorithm kind X F2) (o : Tables kind) (x : X) :
    (A.answer o x).mass 1 = A.prob (oracles o) (toQubits x) (· = toQubits (1 : F2)) :=
  (mass_bernoulliBit (outcomeProb_nonneg _ _) ((A.isState o x).outcomeProb_le_one _) 1).trans (ite_eq_left rfl)

/-- A circuit with one output bit is an experiment. Its oracle `a` may be replaced by any oracle `f a` of the same kind. -/
theorem Algorithm.samples (f : M → N) (A : Algorithm (fun a => kind (f a)) X F2)
    (size : (A.circuit.map Gate.size).sum + A.ancillas + 2 * len X ≤ s) (depth : FitsInLayers A.circuit d) :
    Samples kind (fun o => A.answer fun a => o (f a)) s (d + 1) := by
  have runs : Runs kind (fun o => A.circuit.op (oracles fun a => o (f a))) _ d :=
    Runs.rename f (U := fun o => A.circuit.op (oracles o)) ⟨A.circuit, le_rfl, depth, fun _ => rfl⟩
  let name (ι : Type) [Fintype ι] : ι ≃ Idx (ι → F2) := (Equiv.sigmaPUnit ι).symm
  let inp : Idx X ⊕ Fin A.ancillas ≃ Idx (X × (Fin A.ancillas → F2)) := (Equiv.refl _).sumCongr (name _)
  have applies : Applies kind (fun o => of fun (z : Idx X ⊕ Fin A.ancillas → F2) (p : X × (Fin A.ancillas → F2)) =>
      A.circuit.op (oracles fun a => o (f a)) (toQubits z ∘ name _) (toQubits p ∘ inp)) _ d :=
    ⟨_, _, _, inp, name _, _, runs, fun _ _ _ => rfl⟩
  obtain ⟨μ, samples, mass⟩ := (applies.encodes.mul (.fresh _)).measure fun o =>
    (applies.isIsometry o).mul (isIsometry_basisMap fun _ _ h => congrArg Prod.fst h)
  refine ((samples.map (.wire (fun z => z (A.output ())) fun b _ => b)).congr fun o x => ?_).mono (by simpa using size) le_rfl
  have start : toQubits (x, (0 : Fin A.ancillas → F2)) ∘ inp = Sum.elim (toQubits x) fun _ => false := by ext (_ | _) <;> rfl
  rw [Law.map_eq_bernoulliBit, answer, A.prob_eq, outcomeProb_eq, Law.pr_eq_sum, sum_filter,
    ← (toQubits_comp_bijective (name _)).sum_comp, ← start]
  refine congrArg _ (sum_congr rfl fun z _ => if_congr ?_ (by rw [mass, mul_basisMap]; rfl) rfl)
  exact toQubits_bijective.1.eq_iff.symm

/-- Measuring the result of an experiment. -/
theorem Samples.exists_algorithm {μ : Tables kind → X → Law Y} (h : Samples kind μ s d) :
    ∃ A : Algorithm kind X Y, (A.circuit.map Gate.size).sum + A.ancillas ≤ s ∧ FitsInLayers A.circuit d ∧
      ∀ o x y, (μ o x).mass y ≤ A.prob (oracles o) (toQubits x) (· = toQubits y) := by
  obtain ⟨G, _, B, ⟨W, W', _, _, U, gates, ⟨ι, _, _, inp, out, V, runs, entry⟩, size, isBlock⟩, dilates⟩ := h
  let name : ι ≃ Idx X ⊕ Fin (len W) := inp.trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq card_idx))
  let out' := name.symm.trans out
  obtain ⟨C, count, depth, op⟩ := runs.reindex name
  let output : Idx Y ↪ Idx X ⊕ Fin (len W) := (Embedding.inl.trans Embedding.inl).trans out'.symm.toEmbedding
  refine ⟨⟨len W, C, output⟩, (Nat.add_le_add_right count _).trans size, depth, fun o x y => ?_⟩
  have start : Sum.elim (toQubits x) (fun _ => false) ∘ name = toQubits (x, (0 : W)) ∘ inp := by
    have each : ∀ q : Idx X ⊕ Idx W, Sum.elim (toQubits x) (fun _ => false) (q.map id (Fintype.equivFinOfCardEq card_idx)) =
        toQubits (x, (0 : W)) q := by rintro (q | q); exacts [rfl, (toQubits_zero q).symm]
    exact funext fun i => each (inp i)
  have amplitude (z) : QOracleCircuit.op C (oracles o) (toQubits z ∘ out') (Sum.elim (toQubits x) fun _ => false) =
      U o z (x, 0) := by
    rw [op, entry, ← start]; simp [out', comp_def]
  have result (z : (Y × G) × W') : (toQubits z ∘ out') ∘ output = toQubits z.1.1 :=
    funext fun i => congrArg (toQubits z) (out'.apply_symm_apply _)
  have mass : (μ o x).mass y = ∑ z : Y × G, if z.1 = y then ‖U o (z, 0) (x, 0)‖ ^ 2 else 0 := Complex.ofReal_injective <| by
    simpa [isBlock, block, Complex.conj_mul', apply_ite Complex.ofReal] using (dilates_iff_mass.1 (dilates o) y x x).symm
  rw [Algorithm.prob_eq, outcomeProb_eq, ← (toQubits_comp_bijective out').sum_comp, Fintype.sum_prod_type, mass]
  simp only [amplitude, result, toQubits_bijective.1.eq_iff]
  exact sum_le_sum fun z _ => single_le_sum (f := fun w => if z.1 = y then ‖U o (z, w) (x, 0)‖ ^ 2 else 0)
    (fun _ _ => by positivity) (mem_univ 0)

/-- The probabilities of the outputs of a circuit add up to one. -/
theorem Circuit.sum_prob {K : Set OracleKind} (C : Circuit K X Y) (x : X) : ∑ y, C.prob x y = 1 := by
  have total (A : Algorithm C.kind X Y) (o) : ∑ y : Y, A.prob (oracles o) (toQubits x) (· = toQubits y) = 1 :=
    (toQubits_bijective.sum_comp fun v => A.prob (oracles o) (toQubits x) (· = v)).trans
      ((sum_outcomeProb _ (· ∘ A.output)).trans (A.isState o x))
  simp only [Circuit.prob, ← Law.ex_sum, total, Law.ex_const]

/-- A random choice among experiments with random oracles is a circuit. -/
theorem exists_circuit {K : Set OracleKind} [Finite N] (mem : ∀ a, kind a ∈ K) {Ω : Type} (coins : Law Ω)
    {μ : Ω → Tables kind → X → Law Y} (h : ∀ ω ∈ coins.support, Samples kind (μ ω) s d) :
    ∃ C : Circuit K X Y, C.Within (s + len X + len Y) (d + 1) ∧
      ∀ x y, C.prob x y = coins.ex fun ω => (unif (Tables kind)).ex fun o => (μ ω o x).mass y := by
  have : Nonempty (Algorithm kind X Y) :=
    let ⟨ω, possible⟩ := coins.support_nonempty
    ⟨(h ω possible).exists_algorithm.choose⟩
  choose! A size depth prob using fun ω possible => (h ω possible).exists_algorithm
  refine ⟨⟨N, kind, mem, coins.map A⟩, fun _ chosen => ?_, fun x y => ?_⟩
  · obtain ⟨ω, possible, rfl⟩ := Law.mem_support_map.1 chosen
    exact ⟨by have := size ω possible; dsimp only; omega, d, d.lt_succ_self, depth ω possible⟩
  · refine ((sum_eq_sum_iff_of_le (f := (coins.bind fun ω => (unif _).bind (μ ω · x)).mass) fun y _ => ?_).1
      ((Law.sum_mass _).trans (Circuit.sum_prob _ x).symm) y (mem_univ y)).symm
    exact coins.ex_mono_support fun ω possible => (unif _).ex_mono fun o => prob ω possible o x y

end AddingPhases
