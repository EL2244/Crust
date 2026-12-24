import EKEX.Processor.Stages
import EKEX.Processor.Banked
import Shared.Quantum.Circuits.Parallel

/-! # Unrolling a quantum processor

The machine tests all sessions, lays them out in banks, and then goes through the ticks. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
open scoped Kronecker
variable {G : EKEX.GateSet} {n k k' L T a q g w s cost : ℕ} {addressing : Addressing} {In Shown X β : Type} [Bits In] [Bits Shown] [Bits β]

/-- **The last `t` ticks.** -/
theorem quantum_ticks (range : InRange n k T) (E : QuantumProcessor G k In) {κ : Keeper n k E.cells k' X β}
    (serves : κ.Serves G addressing E.port cost) (narrow : len β ≤ cost) (t : ℕ) (le : t ≤ T) :
    ∃ V, Simulates G addressing κ t (t / 2 ^ 10) (t * cost + 9 * 2 ^ 66 * t) (2 ^ 73 + 10 * cost + 2 ^ 45 * t) V ∧
      ∀ H x (due waits : Bool) e (starts : Starts n k) Ψ, e ≤ t → (waits → e < 2 ^ 10 * (t / 2 ^ 10)) →
        V H (x, due, lowDigits 140 e, waits, starts) Ψ =
          banked E addressing H (κ.present x) e starts (if waits then (onWires E.hash (xorOracle H) ⊗ₖ 1) *ᵥ Ψ else Ψ) := by
  have few := (Fintype.card_fin _).trans_le E.few
  have short := range.len_control
  induction t with
  | zero =>
    refine ⟨_, (Simulates.output (w := 2 ^ 73 + 10 * cost) few short (by omega) E.output).mono (by omega),
      fun H _ _ waits e _ _ ended waiting => ?_⟩
    rw [ite_eq_right fun h => by have := waiting h; omega, Nat.le_zero.1 ended, banked]
  | succ t ih =>
    -- The query, if this tick has one.
    obtain ⟨V, simulates, same⟩ : ∃ V, Simulates G addressing κ t ((t + 1) / 2 ^ 10) (t * cost + 9 * 2 ^ 66 * t + 2 ^ 57)
        (2 ^ 73 + 10 * cost + 2 ^ 45 * t + 2 ^ 43) V ∧
        ∀ H x (due waits : Bool) e (starts : Starts n k) Ψ, e ≤ t → (waits → e < 2 ^ 10 * ((t + 1) / 2 ^ 10)) →
          V H (x, due, lowDigits 140 e, waits, starts) Ψ =
            banked E addressing H (κ.present x) e starts (if waits then (onWires E.hash (xorOracle H) ⊗ₖ 1) *ᵥ Ψ else Ψ) := by
      obtain ⟨V, simulates, same⟩ := ih (by omega)
      by_cases no : (t + 1) / 2 ^ 10 = t / 2 ^ 10
      · exact no ▸ ⟨V, simulates.mono (by omega), same⟩
      have settled := simulates.measure (flag := fun _ => false) (next := fun c _ => settle c) (s := 0) few short (by omega)
        (IsProj.const _).hasCirc E.scratch (IsProj.hasCirc (by unfold settle; fun_prop)) (Nat.zero_le _)
      exact ⟨_, (settled.when (flag := (·.2.2.1)) few short (by omega) IsProj.id.snd.snd.fst.hasCirc (applies_query E.hash)
        fun H => IsIsometry.onWires (isUnitary_xorOracle H) _).mono (by omega), fun H x due _ e starts _ le _ =>
          same H x due false e starts _ le nofun⟩
    have measured := (serves simulates (by omega)).measure few short (by omega) (hasCirc_active t) E.scratch
      (range.reacts E.toProcessor t) le_rfl
    refine ⟨_, (measured.when few short (by omega) (hasCirc_active t) (applies_circuit E.step)
      fun _ => QCircuit.isUnitary_op (fun _ h => (G.small h).2) _).mono (by have := E.small; rw [add_mul t]; omega),
      fun H x due waits e starts Ψ early waiting => ?_⟩
    obtain rfl | later := early.eq_or_lt
    · rw [ite_eq_right (c := waits = true) fun h => by have := waiting h; omega, banked]
      simp only [active_now, react_now, ite_true]
      refine congrArg _ (funext₂ fun z Ψ => ?_)
      have same (due starts) := funext fun Ψ => same H x due (E.queries t z) (E.timeLeft t z) starts Ψ Processor.timeLeft_le (query_in_time _ z)
      cases z E.session <;> simp only [same, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    · have later := Nat.le_of_lt_succ later
      simp only [active_later _ _ _ later (le.trans range.small), react_later _ _ _ _ _ later (le.trans range.small), Bool.false_eq_true, ite_false]
      exact same _ _ _ _ _ _ _ later waiting

/-- Hadamard gates put the spare cell into uniform superposition. -/
theorem exists_spread : ∃ A : Op Cell, Applies G n k 0 64 (fun _ => A) ∧ A *ᵥ ket (fun _ => false) = uniformKet Cell := by
  obtain ⟨C, length, -, does⟩ : Implementable G.gates (hadamardTransform (Fin 64)) _ 0 1 := implementable_qubitwise fun _ => G.hadamard
  let e := Equiv.sumEmpty (Fin 64) (Fin 0)
  refine ⟨onWires e.toEmbedding C.op, fun ι _ _ wires => ?_, hadamardTransform_mulVec_zeros (ι := Fin 64) ▸ funext fun y => ?_⟩
  · obtain ⟨ops, within, effect⟩ := applies_circuit (n := n) (k := k) C ι (e.toEmbedding.trans wires)
    exact ⟨ops, ⟨within.1, within.2.1, within.2.2.trans (by simpa using length)⟩, by simpa only [onWires_onWires] using effect⟩
  · have nothing (v : Fin 0 → Bool) : zeros v = 1 := by rw [zeros, ket_apply, ite_eq_left (Subsingleton.elim _ _)]
    have := congrFun (does fun _ => false) (y ∘ e)
    rw [nothing, mul_one, show inputState (fun _ : Fin 64 => false) zeros = ket ((fun _ => false) ∘ e) from
      (sideBySide_ket _ _).trans (congrArg _ (funext (by rintro (_ | _) <;> rfl)))] at this
    simp only [zeros, mulVec_ket, onWires_equiv_apply] at this ⊢
    exact this

theorem push_beside {A B C : Type} [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C] (x : A) (y : B) (ψ : Ket C) :
    basisMap (fun v => (x, y, v)) *ᵥ ψ = tensor (ket x) (tensor (ket y) ψ) := by
  ext ⟨x', y', v⟩
  by_cases h : x' = x <;> by_cases h' : y' = y <;> simp [RAM.basisMap_mulVec_eq, Finset.sum_apply, ket_apply, h, h']

/-- The classical data and the keeper's wires are computed from the input, which is then left aside. -/
theorem Simulates.start {α K W : Type} [Bits α] [Bits K] [Fintype W] [DecidableEq W] {κ : Keeper n k L k' X β}
    {V : Hash → X × K → Ket ((W → Bool) × Store k (Fin n × Fin L)) → ℝ} (h : Simulates G addressing κ a q g w V)
    (few : Fintype.card W ≤ 2 ^ 40) (short : len K ≤ 2 ^ 41) (c : K) (d : α → Fin n → Delivery L) (table : Memory k)
    (loads : HasCirc (fun x => κ.wires (κ.file (d x)) (Sum.elim table (κ.banks (d x)))) s) (room : 8 * s + 5 * len β + 2 ^ 50 ≤ w) :
    ∃ r : Hash → Keys n → α → Ket Unit → ℝ,
      Plays G addressing a q (g + 64 + (2 * s + len β + 2 ^ 43)) (w + 2 * len α) (fun x _ => (x, κ.table table)) r ∧
      ∀ H keys x, r H keys x (ket ()) = V H (κ.file (d x), c) (ket (fun _ => false, Sum.elim table (κ.banks (d x)))) := by
  obtain ⟨r, plays, simulates⟩ := h
  obtain ⟨A, applies, spreads⟩ := exists_spread (G := G) (n := n) (k := k')
  letI := shortModel G
  let zero : W → Bool := fun _ => false
  have spread := Plays.unitary (x := fun (p : α) (_ : Unit) => (zero, zero, c, κ.wires (κ.file (d p)) (Sum.elim table (κ.banks (d p)))))
    (m := fun _ _ => κ.table table)
    ((plays.comap
      (f' := fun (p : α) (s : Cell × Unit) => (((c, zero, zero, s.1), κ.wires (κ.file (d p)) (Sum.elim table (κ.banks (d p)))), κ.table table))
      (fun p => (κ.file (d p), c)) (fun p s => ((zero, Sum.elim table (κ.banks (d p))), zero, s.1))
      fun _ _ => congrArg _ (κ.memory_start _ _).symm).shuffle (by lengths)) applies
  have dropped := (spread.comap id (fun _ (_ : Unit) => (fun _ => false, ())) fun _ _ => rfl).discard (fun _ _ => ()) (fun p _ => p) (fun _ => id)
    (fun p _ => p) (fun _ _ _ _ => rfl) fun _ _ => rfl
  have loading := rewrites_prepend (Circuit.pair (Circuit.const (fun _ => false : Cell)) (Circuit.pair (Circuit.const zero)
    (Circuit.pair (Circuit.const zero) (Circuit.pair (Circuit.const c) loads)))) (Prod.fst : α × Unit → α)
  refine ⟨_, dropped.rewrite (x := fun p _ => p) (loading.mono (by rw [Nat.cast_le]; lengths)) (by lengths), fun H keys x => ?_⟩
  have spare : beside (fun z => ket zero z * uniformKet Cell default) = tensor (ket zero) (uniformKet Cell) := rfl
  rw [← simulates H keys _ _ _ (spare ▸ ((isState_ket zero).tensor isState_uniformKet).normSq_eq), spare]
  simp only [measureThen, Fintype.sum_unique, basisMap_id, one_mulVec, id, show proj (fun _ : Unit => True) = 1 by simp [proj],
    eq_iff_true_of_subsingleton, basisMap_mulVec_ket, first_ket, spreads, push_push]
  rw [push_beside]

/-- The wires of the requests, and those of all answers. -/
abbrev KeyWires (n : ℕ) : Type := Fin 2 ⊕ Fin n × Option (Fin 512) → Bool

def keyWires (answers : Fin n → Answer) : KeyWires n := Sum.elim (fun _ => true) fun x => answers x.1 x.2

theorem len_keyWires (n : ℕ) : len (KeyWires n) = 2 + n * 513 := by simp [len_fun]

/-- Tests of the sessions in `J`. -/
theorem plays_tests {table : Memory k} {r : Hash → Keys n → In × (Fin n → Answer) → Ket Unit → ℝ} {value : Hash → In × (Fin n → Answer) → ℝ}
    (h : Plays G addressing a q g w (fun p _ => ((keyWires p.2, p.1), table)) r) (same : ∀ H keys p, r H keys p (ket ()) = value H p)
      (J : Finset (Fin n)) :
    ∃ r : Hash → Keys n → In × (Fin n → Answer) → Ket Unit → ℝ, Plays G addressing a q (g + 2 ^ 27 * J.card) w (fun p _ => ((keyWires p.2, p.1), table)) r ∧
      ∀ H keys p, r H keys p (ket ()) = value H (p.1, fun j i => p.2 j i ^^ (decide (j ∈ J) && keys.answer j (fun _ => true) i)) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨r, h, by simpa using same⟩
  | insert j J new ih =>
    obtain ⟨r, h, same⟩ := ih
    rw [Finset.card_insert_of_notMem new, mul_add_one, ← add_assoc]
    refine ⟨_, h.key j (.sumMap (.refl _) (.sectR j _)) (fun y p => (p.1, fun j' i => p.2 j' i ^^ (decide (j' = j) && y i)))
      (fun _ _ => rfl) fun y p => ⟨(eq_overwrite_iff ..).2 ⟨?_, funext ?_⟩, rfl, rfl⟩, fun H keys p => (same ..).trans (congrArg (value H ⟨_, ·⟩) ?_)⟩
    · rintro (_ | ⟨j', i⟩) outside
      · rfl
      · simp [keyWires, show j' ≠ j from fun e => outside ⟨.inr i, e ▸ rfl⟩]
    · rintro (_ | i)
      exacts [rfl, congrArg (fun b => p.2 j i ^^ (b && y i)) (decide_eq_true rfl)]
    · ext j' i
      by_cases e : j' = j <;> simp [e, new, answer_after]

/-- At most `a` accesses, `q` queries, `g` operations and `w` wires. -/
def _root_.EKEX.QuantumMachine.Bounded (M : QuantumMachine G k In n) (a q g w : ℕ) : Prop :=
  M.accesses ≤ a ∧ M.queries ≤ q ∧ M.steps.length + 2 ^ 26 * M.requests ≤ g ∧ M.wires ≤ w

/-- A machine from the rules. -/
theorem Plays.machine {table : Memory k} {r : Hash → Keys n → In → Ket Unit → ℝ} (h : Plays G addressing a q g w (fun x _ => (x, table)) r)
    (fits : len In ≤ w) :
    ∃ M : QuantumMachine G k In n, M.table = table ∧ M.Bounded a q g w ∧
      ∀ H x keys, M.strategy addressing H x keys = r H keys x (ket ()) := by
  obtain ⟨u⟩ : Nonempty (Empty ⊕ Idx In ↪ Fin w) := Embedding.nonempty_of_card_le (by simpa [card_idx] using fits)
  obtain ⟨ops, out, within, runs⟩ := h (Fin w) Empty u (by simp)
  let M : QuantumMachine G k In n := ⟨⟨w, extend u (Sum.elim Empty.elim some) fun _ => none, ops, out⟩, table⟩
  refine ⟨M, rfl, ⟨(List.countP_congr fun op _ => by cases op <;> rfl).trans_le within.1,
    (List.countP_congr fun op _ => by rcases op with (_ | _ | _) | _ <;> rfl).trans_le within.2.1,
    (congrArg (_ + 2 ^ 26 * ·) (List.countP_congr fun op _ => by rcases op with (_ | _ | _) | _ <;> rfl)).trans_le within.2.2, le_rfl⟩,
    fun H x keys => ?_⟩
  have start : lay u Empty.elim x = M.start x :=
    pad_eq (fun | .inr j => congrArg (Option.elim · false (wiresOf x)) (u.injective.extend_apply (Sum.elim Empty.elim some) (fun _ => none) (.inr j)))
      fun i hi => congrArg (Option.elim · false (wiresOf x)) (extend_apply' (f := u) (Sum.elim Empty.elim some) (fun _ => none) i hi)
  have := runs H keys Unit (fun _ => Empty.elim) (fun _ => x) (fun _ => ket ()) fun _ _ _ => rfl
  rwa [Fintype.sum_unique, Fintype.sum_unique, basisMap_mulVec_ket, start] at this

/-- The machine begins by testing all sessions. -/
theorem Plays.testing {table : Memory k} {r : Hash → Keys n → KeyWires n × In → Ket Unit → ℝ} {value : Hash → KeyWires n × In → ℝ}
    (h : Plays G addressing a q g w (fun y _ => (y, table)) r) (same : ∀ H keys y, r H keys y (ket ()) = value H y)
      (room : 2 ^ 12 * (n + 1) + 2 * len In ≤ w) :
    ∃ M : QuantumMachine G k In n, M.table = table ∧ M.Bounded a q (g + 2 ^ 27 * n + (515 * n + 2)) w ∧
      ∀ H x keys, M.strategy addressing H x keys = value H (keyWires fun j => keys.answer j fun _ => true, x) := by
  letI := shortModel G
  have length := len_keyWires n
  obtain ⟨r, tests, tested⟩ := plays_tests (h.comap (fun p : In × _ => (keyWires p.2, p.1)) (fun _ => id) fun _ _ => rfl)
    (value := fun H p => value H (keyWires p.2, p.1)) (by simp only [basisMap_id, one_mulVec, same, implies_true]) .univ
  have begun := (tests.comap (fun x => (x, fun _ _ => false)) (fun _ => id) fun _ _ => rfl).rewrite (x := fun x _ => x) (c := 515 * n + 2)
    ((rewrites_prepend (Circuit.const (keyWires fun (_ : Fin n) _ => false)) Prod.fst).mono (Nat.cast_le.2 (by omega))) (by rw [len_prod]; omega)
  obtain ⟨M, table, bounded, behaves⟩ := begun.machine (by omega)
  rw [Finset.card_univ, Fintype.card_fin] at bounded
  refine ⟨M, table, bounded, fun H x keys => ?_⟩
  simp only [behaves, basisMap_id, one_mulVec, tested, Finset.mem_univ, decide_true, Bool.true_and, Bool.false_xor]

/-- **A quantum processor is a machine** with as many accesses as it has steps. The number `s` bounds all that is done only once. -/
theorem Keeper.unroll_quantum (range : InRange n k T) (short : len Shown ≤ 2 ^ 64) (E : QuantumProcessor G k (Shown × Option Key))
    (κ : Keeper n k E.cells k' X β) (serves : κ.Serves G addressing E.port cost) (loads : κ.Loads s)
    (sizes : len β ≤ cost ∧ cost ≤ s ∧ n * 2 ^ 81 ≤ s) :
    ∃ M : QuantumMachine G k' (Fin n → Shown) n, M.table = κ.table E.table ∧
      M.Bounded T (T / 2 ^ 10) (T * cost + 9 * 2 ^ 66 * T + 6 * s) (2 ^ 45 * T + 23 * s) ∧
      ∀ H x keys deliver, Delivers T (fun j => E.format (x j, keys j true)) deliver → κ.Holds (fun j => E.format (x j, keys j true)) →
        E.run addressing H deliver T 0 (ket (fun _ => false, E.table)) = M.strategy addressing H x keys := by
  obtain ⟨V, simulates, same⟩ := quantum_ticks range E serves sizes.1 T le_rfl
  have input : len (Fin n → Shown) ≤ n * 2 ^ 64 := by simpa [len_fun] using Nat.mul_le_mul_left n short
  have answers := len_keyWires n
  have pos := range.pos
  obtain ⟨r, plays, started⟩ := (simulates.mono (w' := 2 ^ 45 * T + 22 * s) ⟨le_rfl, le_rfl, le_rfl, by omega⟩).start
    ((Fintype.card_fin _).trans_le E.few) range.len_control (false, lowDigits 140 T, false, fun _ => none)
    (fun (y : KeyWires n × (Fin n → Shown)) j => E.format (y.2 j, keyOf fun i => y.1 (.inr (j, i)))) E.table
    (Circuit.after (loads E.table) _ ((hasCirc_formats E.toProcessor).comp_proj
      (f := fun y : KeyWires n × (Fin n → Shown) => (y.2, fun j i => y.1 (.inr (j, i)))) (by fun_prop))) (by omega)
  obtain ⟨M, table, ⟨accesses, queries, size, wires⟩, behaves⟩ := plays.testing started (by omega)
  rw [len_prod] at wires
  refine ⟨M, table, ⟨accesses, queries, by omega, by omega⟩, fun H x keys deliver delivers holds => ?_⟩
  have banks := banked_eq E addressing H _ deliver T 0 _ (fun _ : Unit => _) (fun _ => delivers.ready holds E.table) (fun _ _ _ => rfl)
    fun _ => ket (fun _ => false, E.table)
  rw [branches, Fintype.sum_unique, Fintype.sum_unique, basisMap_mulVec_ket, home_none, Prod.map_apply,
    ← eq_extend Sum.inl_injective (store := Sum.elim E.table _) (m := E.table) rfl fun _ _ => rfl] at banks
  simp only [behaves, keyWires, Sum.elim_inr, keyOf_answer]
  exact ((same H _ false false T _ _ le_rfl nofun).trans banks).symm

end EKEX.Unrolling
