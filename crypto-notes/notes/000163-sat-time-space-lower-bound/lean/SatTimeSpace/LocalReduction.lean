import SatTimeSpace.LocalReduction.PathsAsRecords.Soundness
import SatTimeSpace.LocalReduction.PathsAsRecords.Completeness
import SatTimeSpace.LocalReduction.PathsAsRecords.Input
import SatTimeSpace.LocalReduction.RoutingNetwork.Clauses
import SatTimeSpace.LocalReduction.RecordsAsClauses.Formula
/-!
# The local reduction to satisfiability (Lemma 6.3, Appendix A)

A nondeterministic computation of time T becomes a formula of size T q^O(1), each clause of which is
computed in time q^O(1) from its number and one bit of the input. The slowdown rests on this,
because it has no space to write the formula down.

1. `PathsAsRecords`: a computation path is described by records, each of which is written once. A
   *unit* writes one record and checks it against the next unit and three records that it reads.
2. `RoutingNetwork`: a network with guessed switch settings shows that every record that is read has
   been written. The paper sorts the records instead.
3. `RecordsAsClauses`: the conditions and the switches are written as clauses.

Each step has a folder of that name. `LocalReduction/Constraints.lean` has the vocabulary.
-/
namespace SatTimeSpace

/-! ## 1. Records -/

open Records in
/-- **A computation path is a solution of conditions on records.** The program `e` has the short
input `q`, the long input `A` and the time 2^N. There are about 2^N units, and the rules of a unit
depend on one bit of `A`. -/
theorem paths_as_records :
    ∃ (table : Code → Tree) (m w : RunDescription → ℕ) (addr : RunDescription → ℕ → ℕ)
      (rules : RunDescription → ℕ → Bool → List (List Equation)),
      Small m ∧ Small w ∧ PolyTime2 addr ∧ PolyTime3 rules ∧
      ((fun p => (m p : ℚ)) ≼ fun p => (p.2.2.2.val : ℚ)) ∧
      ∀ (e : Code) (q : Tree) (A : BitArray) (N : ℕ) (p : RunDescription),
        p = (table e, q, ⟨A.logLength⟩, ⟨N⟩) → A.logLength ≤ N →
        (∀ u b, u < 2 ^ m p → WellFormed (w p) (rules p u b)) ∧
        ((∃ y t, t ≤ 2 ^ N ∧ Eval e (enc (q, A)) y t) →
          HasSolution (m p) (w p) fun u => rules p u (A.bit (addr p u))) ∧
        ((HasSolution (m p) (w p) fun u => rules p u (A.bit (addr p u))) →
          ∃ y t, Eval e (enc (q, A)) y t) := by
  choose rows describes using exists_table
  refine ⟨fun e => enc (rows e), fun p => logUnits p + 2, fun p => logUnits p + 3, fun _ u => bitOf u,
    rules, by unfold logUnits; pt, by unfold logUnits; pt, by pt, rules_pt, ⟨8, fun p => ?_⟩, ?_⟩
  · have := one_le_lg p
    have : logUnits p + 2 ≤ p.2.2.2.val + 8 * lg p := by unfold logUnits; omega
    dsimp only
    exact_mod_cast this
  intro e q A N p hp long
  -- There are 4 M units, and M is large enough for the program, both inputs and the path.
  obtain ⟨M, hM, program, short, array, time⟩ : ∃ M, 2 ^ logUnits p = M ∧ (rows e).length + 8 ≤ M ∧
      4 * (serialize q).length + 4 ≤ M ∧ 8 * 2 ^ A.logLength ≤ M ∧ 8 * 2 ^ N ≤ M := by
    have : logUnits p = N + lg p + 5 := by rw [hp]; rfl
    have : sz p = sz (rows e) + (q.numNodes + (A.logLength + N + 1) + 1) + 1 := by
      rw [hp, Data.sz_eq (rows e)]; rfl
    have := length_le_sz (rows e)
    have := lt_two_pow_lg p
    have := length_serialize q
    have : 2 ^ (lg p + 1) * 2 ^ 4 ≤ 2 ^ logUnits p := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ N * 2 ^ 3 ≤ 2 ^ logUnits p := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ A.logLength ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) long
    exact ⟨_, rfl, by omega⟩
  have units : 2 ^ (logUnits p + 2) = 4 * M := by rw [Nat.pow_add, hM]; omega
  have words : 4 * M < 2 ^ (logUnits p + 3) := by rw [Nat.pow_add, hM]; omega
  obtain ⟨parts⟩ := describes e M program
  have input := children_spec q A short array
  let T : Tables M e :=
    { row := fun i => (rows e).getD i (0, 0, 0)
      program := parts
      node := node q A
      children := fun u => children q A.logLength u (A.bit (bitOf u))
      large := by omega
      node_zero := rfl
      node_pair := fun u hu pair => let h := (input u hu _).1 pair; ⟨h.1, h.2.1, h.2.2 rfl⟩
      node_nil := fun u hu nil => (input u hu _).2 nil rfl }
  have rules_eq : ∀ u b,
      rules p u b = rulesOf M u (children q A.logLength u b) (T.row (u - 2 * M)) := by
    intro u b
    rw [rules, hM, hp]
    simp only [Data.dec_enc, T]
  have inRecords :
      (HasSolution (logUnits p + 2) (logUnits p + 3) fun u => rules p u (A.bit (bitOf u))) ↔
      ∃ F, Solution (4 * M) (2 ^ (logUnits p + 3)) T.Condition F := by
    rw [← units]
    exact hasSolution_iff fun val u => by rw [rules_eq]; exact rules_iff ..
  -- The rules are well formed, a short path gives a solution, and a solution gives a path.
  refine ⟨fun u b hu => ?_, fun ⟨y, t, ht, path⟩ => ?_, fun solvable => ?_⟩
  · rw [rules_eq]
    exact rules_wellFormed T.large words (units ▸ hu)
      (fun low pair => let h := (input u low b).1 pair; ⟨h.1, h.2.1⟩) (parts.row_lt _)
  · exact inRecords.2 (exists_solution T words (by omega) path)
  · obtain ⟨F, solution⟩ := inRecords.1 solvable
    exact solution.stops

/-! ## 2. The routing network -/

open Network in
/-- **A formula of quasi-linear size says that every record that is read has been written.** The
switches and inner wires are the variables whose index is 2 modulo 4. -/
theorem routing_network :
    ∃ (net : Unary × Unary → ℕ → Clause) (K : ℕ), PolyTime2 net ∧ ∀ p : Unary × Unary,
      (∀ t, (net p t).Below (p.1.val + K * lg p)) ∧
      (∀ v, Lookup p.1.val p.2.val v →
        ∃ v' : ℕ → Bool, (∀ i, i % 4 ≠ 2 → v' i = v i) ∧ ∀ t, (net p t).Holds v') ∧
      (∀ v, (∀ t < 2 ^ (p.1.val + K * lg p), (net p t).Holds v) → Lookup p.1.val p.2.val v) := by
  obtain ⟨K, overhead⟩ := Poly.lg (n := fun p : Unary × Unary =>
    8 * ((depth p.1.val + 1) * (p.2.val + 1))) (Small.poly (by pt))
  refine ⟨fun p t => net p.1.val p.2.val t, K, net_pt (by pt) (by pt) (by pt), fun p => ?_⟩
  have size : 4 * bound p.1.val p.2.val ≤ 2 ^ (p.1.val + K * lg p) := by
    grw [pow_add, ← overhead p, bound]
    exact le_of_eq (by ring)
  exact ⟨net_below size, fun _ => net_complete,
    fun _ holds => net_sound fun t ht => holds t (ht.trans_le size)⟩

/-! ## 3. The formula -/

/-- **Conditions on records are clauses.** The parameter `p` is the logarithm of the number of units
and the length of a word. Clause number `t` depends on the rules of one unit. -/
theorem records_as_clauses :
    ∃ (unit : Unary × Unary → ℕ → ℕ)
      (clause : Unary × Unary → ℕ → List (List Equation) → Clause) (K : ℕ),
      PolyTime2 unit ∧ PolyTime3 clause ∧ ∀ (p : Unary × Unary) (R : ℕ → List (List Equation)),
        (∀ u < 2 ^ p.1.val, WellFormed p.2.val (R u)) → ∀ la, p.1.val + K * lg p ≤ la →
        (∀ t, (clause p t (R (unit p t))).Below la) ∧
        (Satisfiable (fun t => clause p t (R (unit p t))) la ↔ HasSolution p.1.val p.2.val R) := by
  obtain ⟨net, kNetwork, _, network⟩ := routing_network
  -- Each unit sends four records of five words through the network.
  let shape (p : Unary × Unary) : Unary × Unary := (⟨p.1.val + 2⟩, ⟨5 * p.2.val⟩)
  obtain ⟨kShape, short⟩ := PolyTime.lg_le (f := shape) (by dsimp only [shape]; pt)
  obtain ⟨kUnit, perUnit⟩ :=
    Poly.lg (n := fun p : Unary × Unary => 8192 * (p.2.val + 1)) (Small.poly (by pt))
  refine ⟨fun p t => Formula.unit p.2.val t,
    fun p t R => Formula.clause (net (shape p) (t / 2)) (2 ^ p.1.val) p.2.val t R,
    kUnit + kNetwork * kShape + 3, by pt, by dsimp only [shape]; pt, fun p R wellFormed la large => ?_⟩
  obtain ⟨below, complete, sound⟩ := network (shape p)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at large
  have roomForNetwork : p.1.val + 2 + kNetwork * lg (shape p) + 1 ≤ la := by
    have := Nat.mul_le_mul_left kNetwork (short p)
    have := one_le_lg p
    omega
  have roomForUnits : 2 ^ p.1.val * (8192 * (p.2.val + 1)) ≤ 2 ^ la := by
    grw [perUnit p, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  exact ⟨Formula.below wellFormed roomForUnits roomForNetwork below,
    Formula.sound wellFormed roomForUnits roomForNetwork sound,
    fun solvable => (Formula.complete wellFormed complete solvable).imp fun _ holds t _ => holds t⟩

/-- **The local reduction.** For every λ ≥ N + O(log q) there is a formula with 2^λ clauses that is
satisfiable if some path stops in time 2^N, and unsatisfiable if no path stops. Clause `i` is
`clause p i b`, where `b` is the bit of the long input at `addr p i`. -/
theorem local_reduction :
    ∃ (table : Code → Tree) (addr : RunDescription → ℕ → ℕ)
      (clause : RunDescription → ℕ → Bool → Clause) (K : ℕ),
      PolyTime2 addr ∧ PolyTime3 clause ∧
      ∀ (e : Code) (q : Tree) (A : BitArray) (N : ℕ) (p : RunDescription),
        p = (table e, q, ⟨A.logLength⟩, ⟨N⟩) → A.logLength ≤ N → ∀ la, N + K * lg p ≤ la →
        (∀ i, (clause p i (A.bit (addr p i))).Below la) ∧
        ((∃ y t, t ≤ 2 ^ N ∧ Eval e (enc (q, A)) y t) →
          Satisfiable (fun i => clause p i (A.bit (addr p i))) la) ∧
        (Satisfiable (fun i => clause p i (A.bit (addr p i))) la →
          ∃ y t, Eval e (enc (q, A)) y t) := by
  obtain ⟨table, m, w, addr, rules, _, _, _, _, ⟨kUnits, few⟩, records⟩ := paths_as_records
  obtain ⟨unit, clause, kClauses, _, _, clauses⟩ := records_as_clauses
  obtain ⟨kShape, short⟩ := PolyTime.lg_le (f := fun p => (Unary.mk (m p), Unary.mk (w p))) (by pt)
  refine ⟨table, fun p i => addr p (unit (⟨m p⟩, ⟨w p⟩) i),
    fun p i b => clause (⟨m p⟩, ⟨w p⟩) i (rules p (unit (⟨m p⟩, ⟨w p⟩) i) b),
    kUnits + kClauses * kShape, by pt, by pt, fun e q A N p describes long la large => ?_⟩
  have room : m p + kClauses * lg (Unary.mk (m p), Unary.mk (w p)) ≤ la := by
    have units : (m p : ℚ) ≤ p.2.2.2.val + kUnits * lg p := few p
    have : m p ≤ p.2.2.2.val + kUnits * lg p := by exact_mod_cast units
    have : p.2.2.2.val = N := by rw [describes]
    have := Nat.mul_le_mul_left kClauses (short p)
    rw [Nat.add_mul, Nat.mul_assoc] at large
    omega
  obtain ⟨wellFormed, complete, sound⟩ := records e q A N p describes long
  obtain ⟨below, satisfiable⟩ := clauses (⟨m p⟩, ⟨w p⟩) (fun u => rules p u (A.bit (addr p u)))
    (fun u => wellFormed u _) la room
  exact ⟨below, satisfiable.2 ∘ complete, sound ∘ satisfiable.1⟩

end SatTimeSpace
