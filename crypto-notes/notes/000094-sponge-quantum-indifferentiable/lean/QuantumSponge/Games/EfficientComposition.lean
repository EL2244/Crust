import QuantumSponge.Circuit.Main
import QuantumSponge.Games.Rounds
import QuantumSponge.Games.Substitution

/-! # The composition theorem with gates (Corollary 10.5)

The new adversary has the qubits of the old one and some more for the simulator. Each of the `T` permutation gates becomes a circuit
with Õ(T (r + c)) gates. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
variable {K N : Type} {F : N → Type} [∀ a, Fintype (F a)] {O : K → ∀ a, Op (F a → Bool)} {b T s n : ℕ}

/-- The first `T` calls of `S` are circuits on one set of qubits, which start in |0⟩. -/
def RunsOnFixedQubits (O : K → ∀ a, Op (F a → Bool)) (S : Party K (PermutationQuery b)) (T gates queries : ℕ) : Prop :=
  ∃ (width : ℕ) (store : ∀ t, S.Memory t → Fin width → Bool), (store 0 S.start = fun _ => false) ∧ (∀ t ≤ T, (store t).Injective) ∧
    ∀ t < T, InPlace O (fun x => Sum.elim (permutationCode x.1) (store t x.2))
      (fun x => Sum.elim (permutationCode x.1) (store (t + 1) x.2)) (fun k => S.call k t) gates queries

theorem runsOnFixedQubits {S : Party K (PermutationQuery b)} {size gates : ℕ → ℕ} (store : ∀ t, S.Memory t ↪ (Fin (size t) → Bool))
    (circuits : ∀ t, HasCircuit O (fun x => Sum.elim (permutationCode x.1) (store t x.2))
      (fun x => Sum.elim (permutationCode x.1) (store (t + 1) x.2)) (fun k => S.call k t) (gates t) n)
    (empty : size 0 = 0) {m : ℕ} (small : ∀ t ≤ T, size t ≤ m) (short : ∀ t < T, gates t ≤ s) :
    RunsOnFixedQubits O S T (s + 2 * (2 * b + 1 + m)) n := by
  choose needs fits using fun t => (circuits t).inPlace
  let width := m + (range T).sup needs
  let pad {k : ℕ} (z : Fin k → Bool) (i : Fin width) : Bool := if h : i.val < k then z ⟨i, h⟩ else false
  have room {t} (ht : t ≤ T) : size t ≤ width := (small t ht).trans (Nat.le_add_right _ _)
  let first {k : ℕ} (h : k ≤ width) : PermutationQubits b ⊕ Fin k ↪ PermutationQubits b ⊕ Fin width :=
    .sumMap (.refl _) (Fin.castLEEmb h)
  have padded {k : ℕ} (h : k ≤ width) (y : PermutationQubits b → Bool) (z : Fin k → Bool) :
      onQubits (first h) (Sum.elim y z) = Sum.elim y (pad z) := by
    refine ((eq_overwrite_iff (first h) _ _ _).2 ⟨?_, funext fun i => ?_⟩).symm
    · rintro (i | i) hi
      exacts [(hi ⟨.inl i, rfl⟩).elim, dite_eq_right fun lt => hi ⟨.inr ⟨i, lt⟩, rfl⟩]
    · rcases i with i | i
      exacts [rfl, dite_eq_left i.2]
  refine ⟨width, fun t μ => pad (store t μ), funext fun i => dite_eq_right (by omega), fun t ht μ μ' e => ?_, fun t ht => ?_⟩
  · exact (store t).injective (funext fun i => by simpa [pad] using congrFun e (i.castLE (room ht)))
  · refine (fits t (PermutationQubits b ⊕ Fin width) ?_ (first (room ht.le)) (first (room ht))).congr ?_ le_rfl
      (fun _ => padded _ _ _) (fun _ => padded _ _ _) fun _ => rfl
    · rw [Fintype.card_sum, Fintype.card_fin]
      exact (le_sup (mem_range.2 ht)).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
    · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      linarith [small t ht.le, small (t + 1) ht, short t ht]

theorem sum_range_getD {α : Type} (f : List α → ℕ) (nil : f [] = 0) (l : List (List α)) (n : ℕ) :
    ∑ i ∈ range n, f (l.getD i []) ≤ (l.map f).sum := by
  induction l generalizing n with
  | nil => simp [nil]
  | cons a l ih =>
    rcases n with _ | n
    · exact Nat.zero_le _
    · rw [sum_range_succ', add_comm]; exact Nat.add_le_add_left (ih n) _

/-- Put the simulator's circuits in the place of the permutation gates. -/
theorem exists_circuitAdversary {Msg : Type} [DecidableEq Msg] {C : Mode (Equiv.Perm (Word b)) Msg} {S} {c k m : ℕ}
    {O : Hash Msg → ∀ a, Op (F a → Bool)} (hS : Simulates bothWays C S c k)
    (A : CircuitAdversary (Fin m) fun _ : Unit => PermutationQubits b) (runs : RunsOnFixedQubits O S.toParty A.queries s n) :
    ∃ B : CircuitAdversary (Fin m) F, B.queries ≤ n * A.queries ∧ B.gates ≤ A.gates + s * A.queries ∧
      ∀ q game, game.cost 0 C.cost ≤ q → WithinBounds c (A.queries + q) (pReal C (A.party permutationGate) game)
        (∫ H, game.acceptance (B.party O) H (hashQuery C.length H) ∂randomOracle Msg) := by
  obtain ⟨width, store, blank, inj, calls⟩ := runs
  let layout (κ : Type) : (Fin m → Bool) × (κ → Bool) ≃ (Fin m ⊕ κ → Bool) := (Equiv.sumArrowEquivProdArrow _ _ _).symm
  let P (i : ℕ) := Script.ofCircuit (layout _) (A.circuits.getD i [])
  let pack (t) (x : (Fin A.qubits → Bool) × S.Memory t) : Fin (A.qubits + width) → Bool :=
    Sum.elim x.1 (store t x.2) ∘ finSumFinEquiv.symm
  have total (i) : ∑ j ∈ range i, QOracleCircuit.queries (A.circuits.getD j []) ≤ A.queries := sum_range_getD _ rfl _ i
  have few (i) : queriesBefore P i ≤ A.queries := by simpa only [queriesBefore_eq, P, Script.queries_ofCircuit] using total i
  -- The circuit for message `i`.
  let wires := (Equiv.sumAssoc (Fin m) (Fin A.qubits) (Fin width)).trans ((Equiv.refl _).sumCongr finSumFinEquiv)
  have code (t) (x : ((Fin m → Bool) × (Fin A.qubits → Bool)) × S.Memory t) :
      overwrite wires.toEmbedding (Sum.elim (layout _ x.1) (store t x.2)) (fun _ => false) = layout _ (x.1.1, pack t (x.1.2, x.2)) := by
    refine ((eq_overwrite_iff wires.toEmbedding ..).2
      ⟨fun i hi => (hi (wires.surjective i : i ∈ Set.range wires.toEmbedding)).elim, funext ?_⟩).symm
    rintro ((i | i) | i)
    exacts [rfl, congrArg (Sum.elim x.1.2 (store t x.2)) (finSumFinEquiv.symm_apply_apply (.inl i)),
      congrArg (Sum.elim x.1.2 (store t x.2)) (finSumFinEquiv.symm_apply_apply (.inr i))]
  choose circuit gates queries acts using fun i =>
    (((Script.inPlace_ofCircuit (layout _) (A.circuits.getD i []) store calls (queriesBefore P i)
      (by simpa only [queriesBefore, Script.after_eq, P, Script.queries_ofCircuit] using few (i + 1))).beside wires.toEmbedding
      fun (_ : Unit) _ => false).submatrix (·, ()) (Equiv.prodPUnit _).symm).congr (V' := fun H => (P i).run S.toParty H _) le_rfl le_rfl
      (code _) (code _) fun _ => Matrix.ext fun _ _ => mul_one _
  have listed (i) : ((List.range A.circuits.length).map circuit).getD i [] = circuit i := by
    rcases lt_or_ge i A.circuits.length with lt | ge
    · simp [List.getD_eq_getElem?_getD, lt]
    have none := And.intro (gates i) (queries i)
    rw [List.getD_eq_default _ _ ge] at none
    rw [List.getD_eq_default _ _ (by simpa using ge)]
    generalize circuit i = D at none
    rcases D with _ | ⟨_ | _, D⟩
    · rfl
    all_goals simp [gateCount] at none
  have sum (f : _ → ℕ) : (((List.range A.circuits.length).map circuit).map f).sum = ∑ i ∈ range A.circuits.length, f (circuit i) := by
    rw [List.map_map]; rfl
  refine ⟨⟨A.qubits + width, (List.range A.circuits.length).map circuit⟩, ?_, ?_, fun q game cost => ?_⟩
  · exact (sum _).trans_le ((sum_le_sum fun i _ => queries i).trans (by rw [← mul_sum]; exact Nat.mul_le_mul_left n (total _)))
  · refine (sum _).trans_le ((sum_le_sum fun i _ => gates i).trans ?_)
    rw [sum_add_distrib, ← mul_sum]
    exact Nat.add_le_add (sum_range_getD gateCount rfl _ _) (Nat.mul_le_mul_left s (total _))
  have rounds := (TwoWorlds.of bothWays C S).realizes_rounds P few pack
    (fun t ht x y e => by
      have same := finSumFinEquiv.symm.surjective.injective_comp_right e
      exact Prod.ext (congrArg (· ∘ Sum.inl) same) (inj t ht (congrArg (· ∘ Sum.inr) same)))
    (U := fun H i => (QOracleCircuit.op (((List.range A.circuits.length).map circuit).getD i []) (O H)).submatrix (layout _) (layout _))
    (fun φ i => (Script.op_ofCircuit (layout _) (A.circuits.getD i []) φ).symm)
    (fun H i => by
      have entries := acts i H
      rw [mul_basisMap] at entries
      rw [listed, mul_basisMap]
      exact Matrix.ext fun y x => (congrFun₂ entries (layout _ y) x).trans
        (sum_congr rfl fun z _ => congrArg (· * _) (if_congr (layout _).injective.eq_iff rfl rfl)))
    (fun _ => false) (fun _ => false) game 0
  refine (congrArg (fun g : Hash Msg → ℝ => WithinBounds c (A.queries + q) _ (∫ H, g H ∂randomOracle Msg)) (funext fun H => ?_)).mpr
    ((rounds.congr (Nat.add_le_add_left cost _) (fun _ _ => rfl) fun _ _ => rfl).withinBounds hS ((), fun _ => false))
  refine congrArg (game.probFrom _ H _ true 0) ((packMemory_eq _ _).trans ((basisMap_mulVec_ket _ _).trans
    (congrArg (fun z => ket ((), z)) (funext fun i => ?_)))).symm
  show Sum.elim (fun _ => false) (store 0 S.start) (finSumFinEquiv.symm i) = false
  rw [blank]
  cases finSumFinEquiv.symm i <;> rfl

/-- Moving the query and the memory into place costs no more than a call. -/
theorem overhead_le (K T : ℕ) (wide : 2 ≤ b) :
    (quasilinear K (T * b) + 2 * (2 * b + 1 + K * T * (b + Nat.log 2 (T * b)))) * T ≤ T * quasilinear (5 * K + 6) (T * b) := by
  rcases T.eq_zero_or_pos with rfl | pos
  · exact Nat.zero_le _
  have log : 0 < Nat.log 2 (T * b) := Nat.log_pos one_lt_two (wide.trans (Nat.le_mul_of_pos_left b pos))
  unfold quasilinear
  generalize Nat.log 2 (T * b) = L at log
  have high : L ^ K ≤ L ^ (5 * K + 6) := Nat.pow_le_pow_right log (by omega)
  have low : L ≤ L ^ (5 * K + 6) := Nat.le_self_pow (by omega) L
  generalize L ^ (5 * K + 6) = E at high low
  have b_le : b ≤ b * E := Nat.le_mul_of_pos_right b (by omega)
  have E_le : E ≤ b * E := Nat.le_mul_of_pos_left E (by omega)
  refine (Nat.mul_le_mul_right T (?_ : _ ≤ (5 * K + 6) * T * b * E)).trans_eq (by ring)
  linarith [Nat.mul_le_mul_left (K * (T * b)) high, Nat.mul_le_mul_left (K * T) (Nat.add_le_add b_le (low.trans E_le)),
    Nat.le_mul_of_pos_left (b * E) pos]

/-- Each of the `T` calls is at most as large as the last. -/
theorem Simulates.composes {Msg : Type} [DecidableEq Msg] {C : Mode (Equiv.Perm (Word b)) Msg} {S} {c k K : ℕ}
    {O : Hash Msg → ∀ a, Op (F a → Bool)} (hS : Simulates bothWays C S c k) (wide : 2 ≤ b)
    (circuits : S.HasCircuits O n (fun t => K * t * (b + Nat.log 2 t)) fun t => quasilinear K ((t + 1) * b)) :
    Composes C O c n fun T => T * quasilinear (5 * K + 6) (T * b) := by
  intro m A T
  obtain ⟨store, circuits⟩ := circuits
  obtain ⟨B, queries, gates, bounds⟩ := exists_circuitAdversary hS A (runsOnFixedQubits (T := T) store circuits (by simp)
    (m := K * T * (b + Nat.log 2 (T * b))) (s := quasilinear K (T * b))
    (fun t ht => by gcongr; exact ht.trans (Nat.le_mul_of_pos_right T (by omega)))
    fun t (ht : t + 1 ≤ T) => by simp only [quasilinear]; gcongr)
  exact ⟨B, queries, gates.trans (Nat.add_le_add_left (overhead_le K T wide) _), bounds⟩

theorem efficient_composition : EfficientComposition := by
  obtain ⟨K, simulator⟩ := efficient_simulator
  refine ⟨5 * K + 6, fun r c iv pad d wide usual => ?_⟩
  obtain ⟨S, simulates, circuits⟩ := simulator r c iv pad d wide usual
  exact simulates.composes (by omega) circuits

theorem efficient_family : EfficientFamily := fun ι _ _ => by
  obtain ⟨K, simulator⟩ := efficient_family_simulator ι
  refine ⟨5 * K + 6, fun r c iv rate suffix d wide small distinct => ?_⟩
  obtain ⟨S, simulates, circuits⟩ := simulator r c iv rate suffix d wide small distinct
  exact simulates.composes (by omega) circuits

end QuantumSponge
