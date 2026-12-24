import QuantumIdealCipher.Gates.Universal
import QuantumIdealCipher.Indifferentiability

/-! # The simulators are efficient

This is Proposition 7.10, which the paper proves in two paragraphs.

1. The functions in the simulator's instructions are computed in polynomial time (`Sim.pprogram_simulator`).
2. So is each step of the compiled circuit. By Bennett's method a step is a circuit of classical gates, with Hadamard
   gates around it if it tests for uniformity. So a call is an efficient operator (`PRealization.exists_efficient`).
3. The dice in the first state of the memory are rolled with an exponentially small error (`Sim.prepared_start`).
4. These circuits form a simulator that behaves almost like the one that was analyzed (`exists_circuitSimulator`).

`Gates/Universal` does the same for the simulator whose memory grows. The first three groups of files below do not
mention ciphers.

| Files | What they show |
|-|-|
| `Codes`, `Flips`, `Bennett` | A Boolean circuit and one for its inverse give a reversible circuit. |
| `Formats`, `Written` | So circuits that are written in polynomial time can rearrange data in any efficient way. |
| `EfficientOperators` | Rules that build efficient operators, with no mention of qubits. |
| `Steps`, `Dice` | Steps of test circuits are efficient, and uniform superpositions can be prepared. |
| | |
| `Calls`, `CircuitSimulators` | Efficient calls give a `CircuitSimulator`. |
| `Growth`, `UniversalSimulators`, `Reserve` | Efficient calls on a growing memory give a `UniversalSimulator`. |
| | |
| `Programs` | What it means for a program to run in polynomial time. |
| `Instructions`, `Compiling`, `Circuits` | Such a program is compiled to an efficient operator. |
| | |
| `Traces`, `Routines`, `Registers`, `Exploring`, `Recovering`, `Simulator` | The simulator is such a program. |
| `SimulatorCalls`, `Ciphers` | Its calls are efficient, for both constructions. |
| `SimulatorMemory`, `SharedMemory` | Its memory can be prepared, and enlarged from call to call. |
| `Universal` | Theorem 7.9. | -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
set_option synthInstance.maxSize 4096

/-- The circuits with no gates, for a distinguisher that makes no queries. -/
def CircuitSimulator.empty : CircuitSimulator := ⟨0, [], []⟩

theorem CircuitSimulator.isValid_empty {Q X Y : Type} [Fintype Q] [DecidableEq Q] [Layout Q] [Layout X] [Layout Y]
    [AddCommGroup Y] (injective : Function.Injective (Layout.bits (α := Q))) (f : X → Y) :
    (empty.withOracle (Q := Q) f).IsValid := by
  have idle : Code.op (Q := Q × (Fin 0 → Bool)) [] f = 1 :=
    submatrix_one _ fun _ _ same => Prod.ext (injective (append_inj_iff.1 same).1) (Subsingleton.elim ..)
  exact ⟨(isUnitary_one (ι := Fin 0 → Bool)).isState_mulVec (isState_ket _),
    fun _ => (congrArg IsUnitary idle).mpr isUnitary_one⟩

theorem CircuitSimulator.Generated.unless {α : Type} [Coded α] {S : α → CircuitSimulator} (h : Generated S)
    {c : α → Prop} [DecidablePred c] (hc : PDec enc c) : Generated fun a => if c a then empty else S a := by
  refine ((PTime.ite hc (.const (0, [], [])) h.ptime).congr fun a => ?_).polyTime
  dsimp only
  split_ifs <;> rfl

theorem Network.inv_two_pow_le_error (net : Network) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 1 / 2 ^ n ≤ net.error q n :=
  div_le_div₀ (by positivity) (Real.one_le_rpow (Nat.one_le_cast.2 hq) (by positivity)) (by positivity)
    (two_rpow_quarter_le n)

theorem PNetwork.cells {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {q : α → ℕ}
    (hnet : PNetwork e net) (hq : PTime e q) : PTime e fun a => (net a).cells (q a) := by
  have power (a) (x : ℕ) : x ^ (5 - 2 * (net a).d) = if (net a).d = 1 then x ^ 3 else x := by
    rcases (net a).d_eq with d | d <;> simp [d]
  simp only [Network.cells, Network.capacity, power]
  ptime

namespace PRealization
variable {α : Type} [Coded α] {net : α → Network} [∀ a, Coded (net a).Key] {n q s L fixed : α → ℕ}
  {R : ∀ a, (net a).Realization (n a)} [∀ a, Coded (R a).Z] [∀ a, Coded (R a).X] [∀ a, Coded (R a).Y]
  [∀ a, Layout (R a).X] [∀ a, Layout (R a).Y] [∀ a, Layout (R a).X'] [∀ a, Layout (R a).Y']
  {adapt : ∀ a, ((R a).X' → (R a).Y') → (R a).X' → (R a).Y'} (h : PRealization enc R adapt fixed)
  (twice : ∀ a E, adapt a (adapt a E) = E)
include h twice

/-- For any polynomial sizes, some circuits `S` of gates do as well as a compiled simulator `sim`, up to `1 / N`. -/
theorem exists_circuits (hs : PTime enc s) (hL : PTime enc L) :
    ∃ S : α → CircuitSimulator, CircuitSimulator.Generated S ∧ ∀ a, ∃ sim : Sim.Compiled (net a) (s a) (L a),
      ((S a).prepare.Uses 4 ∧ (S a).call.Uses 4) ∧ (S a).prepare.queries = 0 ∧
      (S a).call.queries = sim.circuit.queries ∧
      (∀ E : (R a).X' → (R a).Y', ((S a).withOracle (Q := (R a).X × (R a).Y) E).IsValid) ∧
      ∀ D, (R a).con.advantage (fun E => (S a).withOracle (adapt a E)) D ≤
        |(R a).real D - (R a).ideal sim.answer (sim.start (n a)) D| + 1 / 2 ^ n a := by
  obtain ⟨N, T, hN, implemented, efficient⟩ := h.exists_efficient hs hL
  have injective := h.requests.injective
  obtain ⟨S, generated, imitates⟩ := exists_circuitSimulator h.layout efficient
    (fun a _ => Network.Realization.isUnitary_call _ _ (injective a)) (fun _ _ => h.keepsStart_call _ _)
    (Sim.prepared_start (blank := fun _ => 0) h.network hs hL h.bits (by ptime) (by ptime) h.bits)
    fun _ => Storage.isState_start _
  refine ⟨S, generated, fun a => ⟨⟨0, T a, implemented a⟩, (imitates a).uses, (imitates a).prepare_queries,
    (imitates a).call_queries, (imitates a).valid, fun D => (R a).advantage_le_of_near fun O => ?_⟩⟩
  have close := (imitates a).close (adapt a ((R a).cipher.function O))
    (isUnitary_standardOracle ((R a).cipher.function O)) D
  rwa [twice, Network.Realization.call_cipher _ (injective a)] at close

/-- **Theorems 7.6 and 7.7 with Proposition 7.10**, for any family of networks with `r` rounds. -/
theorem efficient {r : ℕ} (rounds : ∀ a, (net a).r = r) (hq : PTime enc q) :
    ∃ (C : ℕ) (S : α → CircuitSimulator), CircuitSimulator.Generated S ∧ ∀ a,
      ((S a).prepare.Uses 4 ∧ (S a).call.Uses 4) ∧ (S a).prepare.queries = 0 ∧
      (S a).call.queries ≤ C * q a ^ (2 * (net a).degree) ∧
      (∀ E : (R a).X' → (R a).Y', ((S a).withOracle (Q := (R a).X × (R a).Y) E).IsValid) ∧
      ∀ D, D.queries ≤ q a →
        (R a).con.advantage (fun E => (S a).withOracle (adapt a E)) D ≤ C * (net a).error (q a) (n a) := by
  obtain ⟨c, C, analysis⟩ := network_advantage r
  have hs := h.network.cells hq
  obtain ⟨S, generated, circuits⟩ := h.exists_circuits twice (L := fun a => c * (net a).cells (q a) ^ 2) hs (by ptime)
  refine ⟨C + 1, _, generated.unless (c := (q · = 0)) (by ptime), fun a => ?_⟩
  split_ifs with none
  · have valid (E : (R a).X' → (R a).Y') := CircuitSimulator.isValid_empty (h.layout.caller.injective a) E
    refine ⟨⟨nofun, nofun⟩, rfl, Nat.zero_le _, valid, fun D few => ?_⟩
    rw [(R a).con.advantage_eq_zero (fun _ => (valid _).start_isState) (by omega)]
    exact mul_nonneg (Nat.cast_nonneg _) (Network.error_nonneg ..)
  have pos : 1 ≤ q a := Nat.pos_of_ne_zero none
  obtain ⟨sim, uses, silent, count, valid, near⟩ := circuits a
  obtain ⟨queries, close⟩ := analysis (net a) (q a) sim (rounds a) pos
  refine ⟨uses, silent, count ▸ queries.trans (Nat.mul_le_mul_right _ C.le_succ), valid, fun D few => ?_⟩
  rw [Nat.cast_succ, add_mul, one_mul]
  exact (near D).trans (add_le_add (close _ (R a) D few) ((net a).inv_two_pow_le_error pos _))

end PRealization

/-- **Theorem 1.1.** -/
theorem feistel_efficient : FeistelEfficient := by
  intro r enough
  have h := Feistel.prealization (e := enc) (n := fun a : ℕ × ℕ × ℕ => a.1) (κ := (·.2.1)) enough (by ptime) (by ptime)
  obtain ⟨C, S, generated, bounds⟩ := h.efficient (q := (·.2.2)) (fun _ _ => rfl) (r := r) (fun _ => rfl) (by ptime)
  refine ⟨C, S, generated, fun n κ q => ?_⟩
  have exponent : (7 / 2 : ℝ) = 1 + (Network.feistel r κ enough).degree * 5 / 2 := by norm_num [Network.degree]
  rw [exponent, mul_div_assoc]
  exact bounds (n, κ, q)

/-- **Theorem 7.7**, with Proposition 7.10. -/
theorem even_mansour_efficient : EvenMansourEfficient := by
  intro r enough
  have h := EvenMansour.prealization (e := enc) (n := fun a : ℕ × ℕ => a.1) enough (by ptime)
  obtain ⟨C, S, generated, bounds⟩ :=
    h.efficient (q := (·.2)) (fun _ => addKey_addKey) (r := r) (fun _ => rfl) (by ptime)
  refine ⟨C, S, generated, fun n q => ?_⟩
  have exponent : (17 / 2 : ℝ) = 1 + (Network.evenMansour r enough).degree * 5 / 2 := by norm_num [Network.degree]
  rw [exponent, mul_div_assoc]
  obtain ⟨uses, silent, queries, valid, withoutLastKey⟩ := bounds (n, q)
  refine ⟨uses, silent, queries, valid, fun D few => ?_⟩
  have withLastKey := advantage_evenMansour_le withoutLastKey D few
  simp only [addKey_addKey] at withLastKey
  exact withLastKey

end QuantumIdealCipher
