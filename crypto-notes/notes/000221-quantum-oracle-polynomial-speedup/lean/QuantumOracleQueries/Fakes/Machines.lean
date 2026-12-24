import QuantumOracleQueries.Fakes.Preparing

/-!
# A quantum oracle machine can be run on fakes

In Section 8 the oracle is a set of strings of all lengths. A circuit on `n` qubits can only ask about strings shorter than `n`,
and padding makes these positions in a table with `2 ^ n` entries.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

variable {n : ℕ}

/-! ## The table of an oracle -/

/-- The shortest string whose padding is `i`. -/
def unpad (i : BitString n) : List Bool :=
  (List.ofFn i).take ((List.range n).findIdx fun k => pad n ((List.ofFn i).take k) = i)

theorem pad_unpad (i : BitString n) : pad n (unpad i) = i := by
  by_cases found : ((List.range n).findIdx fun k => pad n ((List.ofFn i).take k) = i) < (List.range n).length
  · simpa [unpad] using List.findIdx_getElem (w := found)
  · rw [unpad, List.take_of_length_le (by simpa only [List.length_range, List.length_ofFn, not_lt] using found), pad_ofFn]

theorem unpad_pad {w : List Bool} (short : w.length < n) : unpad (pad n w) = w := by
  have front : (List.ofFn (pad n w)).take w.length = w :=
    List.ext_getElem (by simpa using short.le) fun i _ hi => by simp [pad, List.getElem?_append_left hi, hi]
  rw [unpad, (List.findIdx_eq (i := w.length) (by simpa using short)).2 ⟨by simp [front], fun k hk => ?_⟩, front]
  refine decide_eq_false fun same => ?_
  have last := congrFun same ⟨w.length, short⟩
  rw [pad, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at last
  simp [pad] at last

/-- The answers of `O` to the strings shorter than `n`. No padded string has `n` zeros, so that entry does not matter. -/
def table (n : ℕ) (O : Lang) : Oracle n 1 := fun i _ => O.boolIndicator (unpad i)

/-- An oracle gate on distinct qubits is a query to the table. -/
theorem onWires_languageGate (O : Lang) {k : ℕ} (w : Fin (k + 1) ↪ Fin n) :
    onWires w (languageGate O k).matrix =
      basisMap (answer (table n O) (List.ofFn fun i : Fin k => (w i.castSucc).val) [(w (Fin.last k)).val]) := by
  have short : k < n := by simpa using Fintype.card_le_of_injective _ w.injective
  have reads (z : BitString n) :
      unpad (position n (List.ofFn fun i : Fin k => (w i.castSucc).val) z) = List.ofFn (Fin.init (z ∘ w)) := by
    rw [position, unpad_pad (by simpa using short), List.map_ofFn]
    exact congrArg _ (funext fun i => by simp [Fin.init])
  rw [onWires_basisMap]
  refine congrArg basisMap (funext fun z => ((eq_overwrite_iff ..).2 ⟨fun i outside => ?_, funext fun i => ?_⟩).symm)
  · have : w (Fin.last k) ≠ i := fun e => outside ⟨_, e⟩
    simp [answer, Fin.val_inj, this]
  · have ne (i : Fin k) : i.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i).ne
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      refine congrArg (xor _) (decide_eq_decide.2 ?_)
      simp [table, Set.boolIndicator, reads, Fin.val_inj, ne]
    | cast i => simp [answer, Fin.init]

/-! ## The steps of a machine -/

/-- The instruction is an oracle gate, with the right number of distinct qubits. -/
abbrev IsQuery (n : ℕ) (c : (ℕ ⊕ ℕ) × List ℕ) : Prop := c.1 = .inr (c.2.length - 1) ∧ c.2 ≠ [] ∧ c.2.Nodup ∧ ∀ i ∈ c.2, i < n

theorem isQuery_iff {k : ℕ} {l : List ℕ} :
    IsQuery n (.inr k, l) ↔ ∃ w : Fin (k + 1) ↪ Fin n, l = List.ofFn fun i => (w i).val := by
  constructor
  · rintro ⟨name, nonempty, distinct, inRange⟩
    have length : l.length = k + 1 := by have := List.length_pos_iff.2 nonempty; have := Sum.inr.inj name; dsimp only at *; omega
    let w (i : Fin (k + 1)) : Fin n := ⟨l[i.val], inRange _ (List.getElem_mem _)⟩
    exact ⟨⟨w, fun i j h => Fin.ext (distinct.getElem_inj_iff.1 (Fin.mk.inj h))⟩,
      List.ext_getElem (length.trans List.length_ofFn.symm) fun _ _ _ => by rw [List.getElem_ofFn]; rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨by rw [List.length_ofFn]; rfl, by simp, List.nodup_ofFn.2 (Fin.val_injective.comp w.injective), fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
    exact (w j).2

/-- The steps of a circuit with oracle gates. One that lacks the right qubits does nothing. -/
def machineSteps (n : ℕ) (code : List ((ℕ ⊕ ℕ) × List ℕ)) : Steps n :=
  let c (t : ℕ) := code.getD t (.inl 0, [])
  { start _ := false
    length := code.length
    isQuery t := IsQuery n (c t)
    source t := (c t).2.take ((c t).2.length - 1)
    target t := (c t).2.drop ((c t).2.length - 1)
    gate t := gateAt n (numberedGate ((c t).1.elim (fun k => k) fun _ => 0)) ((c t).1.elim (fun _ => (c t).2) fun _ => [])
    gate_isUnitary _ := isUnitary_gateAt (invertibleGates_standardGates.unitary _ (numberedGate_mem _)) _ _ }

/-- With the table of `O`, the steps apply the circuit with the oracle `O`. -/
theorem evolve_machineSteps (O : Lang) (code : List ((ℕ ⊕ ℕ) × List ℕ)) :
    evolve ((machineSteps n code).step (table n O)) code.length = codeOp (Sum.elim numberedGate (languageGate O)) n code := by
  refine evolve_eq_of_getElem (codeOp _ n) _ rfl (fun _ _ => rfl) _ _ fun t ht => ?_
  simp only [Steps.step, machineSteps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some,
    decide_eq_true_eq]
  rcases code[t] with ⟨k | k, l⟩
  · exact ite_eq_right (by simp)
  split_ifs with valid
  · obtain ⟨w, rfl⟩ := isQuery_iff.1 valid
    refine ((gateAt_ofFn (languageGate O k) w).trans ((onWires_languageGate O w).trans ?_)).symm
    simp only [List.ofFn_succ_last]
    simp
  · have skipped : gateAt n .not [] = 1 := dite_eq_right fun ⟨_, h⟩ => Nat.zero_ne_one ((congrArg List.length h).trans List.length_ofFn)
    have ignored : gateAt n (languageGate O k) l = 1 := dite_eq_right (mt isQuery_iff.2 valid)
    exact skipped.trans ignored.symm

/-- **A polynomial-time quantum oracle machine is a fakeable attack** on a finite table. On the input `x`, position `i` holds the
answer of the oracle to the string `name x i`. -/
theorem exists_attack_of_machine {P : QProgram ℕ (List Bool) fun _ => Bool} (hP : P.IsPolyTime) :
    ∃ (n : List Bool → ℕ) (name : ∀ x, BitString (n x) → List Bool) (A : ∀ x, Attack (BitString (n x)) (BitString 1) Bool),
      Fakeable A ∧ PTime (ext enc fun x => BitString (n x)) (fun p => name p.1 p.2) ∧ (∀ x, Function.Injective (name x)) ∧
      ∀ x (O : Lang) E, ((A x).run fun i _ => O.boolIndicator (name x i)).pr E = P.prob (languageGate O) x E := by
  obtain ⟨n, code, output⟩ := P
  obtain ⟨hn : PolyTime n, hcode : PolyTime code, houtput : PolyTime fun p : List Bool × List Bool => output p.1 p.2⟩ := hP
  have efficient : Steps.AreEfficient enc fun x => machineSteps (n x) (code x) := by
    refine ⟨hn.ptime, ?_, ?_, ?_, ?_, ?_, (Compiles.gateAt hn.ptime.weaken (by polytime) (by polytime)).approximable⟩ <;>
      dsimp only [machineSteps] <;> polytime
  refine ⟨n, fun _ => unpad, _, (efficient.fakeable hn.ptime (.const 1)).map (f := output) (by polytime), by polytime,
    fun _ => LeftInverse.injective pad_unpad, fun x O E => (Steps.pr_measure _ (table (n x) O) _ _).trans ?_⟩
  exact congrArg (fun U => outcomeProb (U *ᵥ zeros) _) (evolve_machineSteps O (code x))

end QuantumOracleQueries
