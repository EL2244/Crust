import LargeCoefficients.Main
import Shared.Complexity.Machines.StackEquivalence
/-!
# Tests of the definitions

Further tests are steps of the proof: `win_row` and `win_column` (WIN takes both values, as the paper says),
`win_iff_le_value` (having a winning strategy agrees with backward induction), and `MonotoneRealCircuit.monotone` (the
circuits cannot negate).
-/
namespace LargeCoefficients
open ProofSystems CuttingPlanes Complexity Filter Game

/-! ## Cutting planes -/

/-- The clauses `x` and `¬x` are refuted in three lines with numbers below 2, and no refutation has coefficients below 1. -/
theorem unit_clauses : let Φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    (∃ lines, Refutation Φ lines ∧ NumbersBelow lines 2 ∧ lines.length = 3) ∧
    ∀ lines, SemanticRefutation Φ lines → ¬CoefficientsBelow lines 1 := by
  intro Φ
  constructor
  · have sum : Infers Φ [ofClause [(0, true)], ofClause [(0, false)]] contradiction := by
      convert Infers.add (Φ := Φ) (ofClause [(0, true)]) (ofClause [(0, false)]) using 1
      ext <;> simp [ofClause, contradiction, Subsingleton.elim _ (0 : Fin 1)]
    refine ⟨[contradiction, ofClause [(0, true)], ofClause [(0, false)]],
      ⟨((Derivation.nil.cons (.given (.clause (by simp [Φ]))) (by simp)).cons (.given (.clause (by simp [Φ]))) (by simp)).cons
        sum (by simp), by simp⟩, ?_, rfl⟩
    simp [NumbersBelow, CoefficientsBelow, ofClause, contradiction]
  · refine fun lines valid small => valid.1.forall_mem_within (P := fun _ => False) (fun _ I rule mem _ earlier => ?_) _ valid.2
    have := small I mem 0
    obtain ⟨h | v | v⟩ | _ := rule
    · obtain rfl | rfl := List.mem_pair.1 h <;> simp [ofClause] at this
    · simp [Subsingleton.elim v 0] at this
    · simp [Subsingleton.elim v 0] at this
    · exact earlier _ (.head _)

/-- Adding nonnegative multiples of two lines in one step is a semantic step, however large the multipliers. -/
theorem combination_is_semantic {V : Type} [Fintype V] [DecidableEq V] (Φ : CNF V) (I J : Inequality V) {c d : ℤ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    SemanticInfers Φ [I, J] ⟨fun v => c * I.coeff v + d * J.coeff v, c * I.bound + d * J.bound⟩ := .implied fun x hI hJ => by
  simpa only [Inequality.Holds, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] using
    add_le_add (mul_le_mul_of_nonneg_left hI hc) (mul_le_mul_of_nonneg_left hJ hd)

/-- Cutting planes with coefficients below 3 simulates resolution. So every unsatisfiable CNF has refutations with small
coefficients, and the lower bounds are about their length. -/
theorem simulates_resolution {V : Type} [Fintype V] [DecidableEq V] (Φ : CNF V) :
    (∀ clauses, Resolution.Refutation Φ clauses → ∃ lines, Refutation Φ lines ∧ CoefficientsBelow lines 3 ∧
      lines.length ≤ (8 * Fintype.card V + 2) * clauses.length) ∧
    (¬Φ.Satisfiable → ∃ lines, Refutation Φ lines ∧ CoefficientsBelow lines 3) := by
  have simulates (clauses) (h : Resolution.Refutation Φ clauses) : ∃ lines, Refutation Φ lines ∧
      CoefficientsBelow lines 3 ∧ lines.length ≤ (8 * Fintype.card V + 2) * clauses.length := by
    obtain ⟨lines, valid, last, length⟩ := (imitation_small Φ).refutation (literals := Finset.univ.toList) (by simp) h
    obtain ⟨valid, small⟩ := of_restricted valid
    refine ⟨lines, ⟨valid, by simpa [ofClause, contradiction] using last⟩,
      fun I hI v => by exact_mod_cast ((small I hI).1 v).trans_lt (by omega : (2 : ℤ) < 3), ?_⟩
    rw [sum_map_one] at length
    exact length.trans (Nat.mul_le_mul_right _ (by simp; omega))
  refine ⟨simulates, fun h => ?_⟩
  obtain ⟨clauses, h⟩ := Resolution.refutable_iff.2 h
  exact (simulates clauses h).imp fun _ h => ⟨h.1, h.2.1⟩

/-- In an explicit family the index and the number of clauses are polynomial in each other. -/
theorem ExplicitCNFs.length_le {n : ℕ → ℕ} {Φ : ∀ i, CNF (Fin (n i))} (h : ExplicitCNFs Φ) :
    ∃ c, ∀ i, i ≤ (Φ i).length ∧ (Φ i).length ≤ (2 * i + 2) ^ c :=
  h.2.2.ptime.length.pbound.imp fun _ le i => ⟨h.1 i, by simpa only [size_enc_nat] using le i⟩

/-- A machine in Mathlib's sense writes down the CNFs of an explicit family in polynomial time. -/
theorem ExplicitCNFs.tm2 {n : ℕ → ℕ} {Φ : ∀ i, CNF (Fin (n i))} (h : ExplicitCNFs Φ) :
    Nonempty (Turing.TM2ComputableInPolyTime encode Tree.word fun i => enc (Φ i)) :=
  (polyTime_iff_tm2 (f := fun i => enc (Φ i))).1 h.2.2

/-! ## Circuits -/

/-- Every monotone function has a circuit of AND and OR gates, and so a monotone real circuit whose wires take two values.
The lower bounds on circuits are therefore about circuits that exist. -/
theorem exists_monotone_circuits {ι : Type} [Fintype ι] [Nonempty ι] {f : (ι → Bool) → Bool} (mono : Monotone f) :
    (∃ s, InSize .monotone f s) ∧ ∃ wires, MonotoneRealCircuit f wires ∧ ∀ g ∈ wires, (Set.range g).ncard ≤ 2 := by
  classical
  let P (f : (ι → Bool) → Bool) := ∃ s, InSize .monotone f s
  have gate {k : (Fin 2 → Bool) → Bool} (hk : GateSet.monotone ⟨2, k⟩) {f g} (hf : P f) (hg : P g) :
      P fun x => k fun i => if i = 0 then f x else g x := by
    obtain ⟨s, hf⟩ := hf
    obtain ⟨t, hg⟩ := hg
    refine ⟨_, ((InSizeDepth.gate hk).size.comp
      ((MapInSize.sumElim hf hg).reindex fun i : Fin 2 => if i = 0 then .inl () else .inr ())).congr fun x => ?_⟩
    exact congrArg k (funext fun i => by split <;> rfl)
  have all (S : Finset ι) : P fun x => decide (∀ i ∈ S, x i = true) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, (InSize.const true).congr (by simp)⟩
    | insert i S _ ih =>
      exact (gate (.inl rfl) ⟨0, .input i⟩ ih).imp fun _ h => h.congr fun x => by simp [Fin.forall_fin_two]
  have any (Y : Finset (ι → Bool)) : P fun x => decide (∃ y ∈ Y, ∀ i, y i = true → x i = true) := by
    induction Y using Finset.induction_on with
    | empty => exact ⟨0, (InSize.const false).congr (by simp)⟩
    | insert y Y _ ih =>
      exact (gate (.inr rfl) (all {i | y i = true}) ih).imp fun _ h => h.congr fun x => by simp [Fin.exists_fin_two]
  obtain ⟨s, circuit⟩ : P f := (any {y | f y = true}).imp fun _ h => h.congr fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun hx => ⟨x, by simpa, fun _ => id⟩, fun ⟨y, hy, le⟩ =>
      Bool.le_iff_imp.1 (mono fun i => Bool.le_iff_imp.2 (le i)) (by simpa using hy)⟩
  obtain ⟨wires, real, values, -⟩ := exists_wires_of_inSize circuit
  exact ⟨⟨s, circuit⟩, wires, real, values⟩

/-! ## The game -/

/-- The game has the paper's number of input bits. -/
theorem number_of_inputs (G : Game) : G.m = (G.k + 2) * (G.L + G.n * G.L ^ 2 + G.w * G.n ^ 2 * G.L ^ 2 + G.n * G.L) := by
  rw [m_eq, card_weight, mul_comm]

/-- The hypotheses of Theorem 3.4 can be met. The standard game is admissible and does have small triangle-dags, so the
theorem is about the number of values and not about size alone, and its `R` is large. -/
theorem small_triangleDag : ∀ᶠ w in atTop, (standard w).Admissible ∧ 2 ^ w ≤ (standard w).R ∧
    ∃ nodes, (standard w).TriangleDag nodes ∧ nodes.length ≤ 2 ^ (w - 3) := by
  filter_upwards [poly_le_two_pow 7 1, eventually_ge_atTop 160] with w poly large
  obtain ⟨i, rfl⟩ : ∃ i, w = i + 2 := ⟨w - 2, by omega⟩
  obtain ⟨wires, circuit, length⟩ := exists_minMaxPlusCircuit (standard (i + 2))
  refine ⟨standard_admissible large, le_trans ?_ (standard_le_R large), _, triangleDag_of_circuit circuit.monotoneReal, ?_⟩
  · have := le_mul_lg (w := i + 2) (by omega)
    exact_mod_cast Nat.pow_le_pow_right two_pos (by rw [standard_k]; omega)
  have := (aboutTenthPower_m i).le
  grw [← two_pow_sub_le, ← poly _ (aboutTenthPower_m i), List.length_map, List.length_cons, pow_one]
  omega

/-! ## The formula -/

/-- The clauses of an addition hold only if the words add up. -/
theorem word_add_of_holds {V : Type} [DecidableEq V] [Nonempty V] {K : ℕ} {A B S : Word V K} {d a}
    (h : (adder A B S d).Holds a) : word A a + word B a = word S a := by
  have side (t) := (Derives.of_adder (known := ∅) (List.Subset.refl (adder A B S d)) t).sound h (by simp)
  have := side true
  have := side false
  simp only [sign] at *
  grind

theorem word_eq_of_holds {V : Type} [DecidableEq V] [Nonempty V] {K n : ℕ} {A : Word V K} {a}
    (h : (constant A n).Holds a) (fits : n < 2 ^ K) : word A a = n := by
  have side (t) := (Derives.of_constant (known := ∅) (List.Subset.refl (constant A n)) fits t).sound h (by simp)
  have := side true
  have := side false
  simp only [sign] at *
  grind

/-- In a solution of the clauses of the gates, every word has the value of its gate. -/
theorem NumberCircuit.word_eq_value {ι Γ : Type} [DecidableEq ι] [DecidableEq Γ] (C : NumberCircuit ι Γ) {K half a}
    {c : ι → ℕ} (inputs : ∀ e, word (Var.value K half (some (.inl e))) a = c e)
    (gates : ∀ g, (C.gateClauses K half g).Holds a) (g) : word (Var.value K half (some g)) a = C.value c g := by
  fun_induction C.value c g with
  | case1 e => exact inputs e
  | case2 g left right =>
    have holds := gates g
    have slack (side) := (word_mem (Var.difference (ι := ι) K half (some (.inr g)) side) a).1
    have selected (side) (h : (zeroIf (Var.selector K half (some (.inr g))) side
        (Var.difference K half (some (.inr g)) side)).Holds a) (eq : a (Var.selector K half (some (.inr g))) = side) :
        word (Var.difference K half (some (.inr g)) side) a = 0 :=
      Finset.sum_eq_zero fun i _ => by
        obtain ⟨_, mem, holds⟩ := holds_conj.1 h i _ (.head _)
        obtain rfl | rfl := List.mem_pair.1 mem <;> simp_all [lit]
    cases op : C.op g <;> simp only [gateClauses, op, Op.apply, holds_conj, holds_append] at holds ⊢
    · have := word_add_of_holds holds
      omega
    all_goals
      have := word_add_of_holds (holds false).1
      have := word_add_of_holds (holds true).1
      have := slack false
      have := slack true
      have := selected _ (holds _).2 rfl
      generalize a (Var.selector K half (some (.inr g))) = side at this
      cases side <;> omega

/-- **What the formula says.** Given the input bits of two instances, the clauses of the gates and of the output can be
satisfied if and only if Max wins the first instance and loses the second. -/
theorem formula_says (G : Game) [NeZero G.n] [NeZero G.L] (x : Bool → G.InputBit → Bool) :
    (∃ a, (∀ half e, Spells a (Var.value G.K half (some (.inl e))) (G.numbers (x half) e)) ∧
      (∀ half g, (G.circuit.gateClauses G.K half g).Holds a) ∧ (G.circuit.outputClauses G.K G.T).Holds a) ↔
    G.win (x false) = true ∧ G.win (x true) = false := by
  have := T_mem (G := G)
  rw [← Bool.not_eq_true, win_iff_le_value, win_iff_le_value]
  constructor
  · rintro ⟨a, inputs, gates, output⟩
    have out (half) := G.circuit.word_eq_value (c := G.numbers (x half)) (fun e => word_eq_of_holds
      (holds_constant (inputs half e)) (by simpa using value_lt (x half) (.inl e))) (gates half) G.circuit.out
    simp only [NumberCircuit.outputClauses, holds_append] at output
    obtain ⟨⟨⟨lower, above⟩, upper⟩, below⟩ := output
    have := word_eq_of_holds lower (by omega)
    have := word_eq_of_holds upper (by omega)
    have := word_add_of_holds above
    have := word_add_of_holds below
    have slack (half) := (word_mem (Var.difference (ι := G.Weight) (Γ := G.Gate) G.K half none false) a).1
    have := slack false
    have := slack true
    have := out false
    have := out true
    omega
  · exact fun ⟨wins, loses⟩ => ⟨G.circuit.run G.K G.T fun half => G.numbers (x half),
      fun half e i => by simp [NumberCircuit.run, Var.value], NumberCircuit.holds_gateClauses fun half => value_lt _,
      NumberCircuit.holds_outputClauses wins (by omega) (value_lt _ _)⟩

/-- The formula consists of these clauses and of those that compare the inputs of the two instances bit by bit. -/
theorem holds_formula (G : Game) [NeZero G.n] [NeZero G.L] (a : G.Variable → Bool) : G.formula.Holds a ↔
    ((∀ half g, (G.circuit.gateClauses G.K half g).Holds a) ∧ (G.circuit.outputClauses G.K G.T).Holds a) ∧
    ∀ e (i : Fin G.K), let bit half := a (Var.value G.K half (some (.inl e)) i)
      if i < G.k + 2 then bit false ≤ bit true else bit false = false ∧ bit true = false := by
  have bits {V : Type} {K b : ℕ} (P Q : Word V K) (a : V → Bool) : (bitwiseLE b P Q).Holds a ↔
      ∀ i : Fin K, if i < b then a (P i) ≤ a (Q i) else a (P i) = false ∧ a (Q i) = false := by
    rw [bitwiseLE, holds_conj]
    refine forall_congr' fun i => ?_
    split <;> cases hP : a (P i) <;> cases hQ : a (Q i) <;> simp [CNF.Holds, Clause.Holds, exists_or, Bool.le_iff_imp, hP, hQ]
  rw [formula, NumberCircuit.formula, holds_append, holds_conj, Sum.forall]
  simp only [NumberCircuit.nodeClauses, holds_conj, bits]
  exact ⟨fun ⟨⟨h, g⟩, o⟩ => ⟨⟨fun half x => g x half, o⟩, h⟩, fun ⟨⟨g, o⟩, h⟩ => ⟨⟨h, fun x half => g half x⟩, o⟩⟩

end LargeCoefficients
