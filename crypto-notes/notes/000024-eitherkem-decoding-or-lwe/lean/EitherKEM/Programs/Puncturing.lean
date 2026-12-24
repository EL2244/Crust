import EitherKEM.Programs.Classical
import EitherKEM.Programs.PuncturingHost
/-!
# The punctured run as a program (Step 6 of Theorem 11.5)

Suppose that the solver has routines that answer the attacker's queries and decide where her run stops. Then one
program, the *test*, accepts with exactly the probability of a stop that counts. It takes each of her own steps and
gates once, and replaces each query by a check and an answer.
-/
noncomputable section
namespace EitherKEM
open Classical Sum Function ShannonKEM.KEM Punctured Reversible
open ShannonKEM (Bits)
open Complexity (HasCirc IsProj len)
variable {I : QuantumInterface} {Given In Out U Q X A B S : Type} [Wired S] {c : Cost}

namespace Puncturing

/-! ## Instruction by instruction -/

section
variable (X) (tables : List (Table (StateBit S))) (O : randomFunction.Oracles → S → I.Oracles)
  (Y : randomFunction.Oracles → S → QuerySet I) (F : randomFunction.Oracles → S → Stop I → Prop) (n₁ n₂ n₃ : ℕ)

/-- The verdict on one query. -/
abbrev verdictAt (superposed : Bool) (k : I.Kind) (R : randomFunction.Oracles) (s : S)
    (q : Bits (I.Query k)) : Verdict :=
  verdict (Y R s k q) (F R s ⟨superposed, k, q⟩)

/-- The test can check and answer a classical hash query for `n₁`, any other classical query for `n₂`, and a query in
superposition for `n₃`. -/
structure Equipped : Prop where
  classical : ∀ k, ∃ a b, (a + b ≤ if k = I.hash then n₁ else n₂) ∧
    Callable tables (recording (verdictAt Y F false k)) a ∧ Callable tables (O · · k) b
  superposed : ∃ a r b, 2 * (a + 2) + r + b ≤ n₃ ∧ Superposable X (verdictAt Y F true I.hash) a ∧
    Callable tables (recording fun _ _ o => o) r ∧ Superposable X (O · · I.hash) b

variable {X tables O Y F n₁ n₂ n₃} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

variable (Given In U) in
/-- Parallel queries are checked one after another. -/
theorem exists_measured_checks {a r : ℕ} (decides : Superposable X (verdictAt Y F true I.hash) a)
    (records : Callable tables (recording fun _ _ o => o) r) (inputs : List (I.Query I.hash ↪ Q)) :
    ∃ l : Code Given In U Q X S, work l ≤ (2 * (a + 2) + r) * inputs.length ∧ ∀ R s, (setting tables R s).Checks l
      fun _ z => verdictOn (Y R s).Has (F R s) (inputs.map fun input : _ ↪ Q => ⟨true, I.hash, z ∘ input⟩) := by
  induction inputs with
  | nil => exact ⟨[], le_rfl, fun _ _ => Setting.checks_nil⟩
  | cons input inputs later =>
    obtain ⟨l, cost, checks⟩ := exists_measured_check Given In U decides records input
    obtain ⟨l', cost', checks'⟩ := later
    exact ⟨l ++ l', by rw [work_append, List.length_cons, Nat.mul_succ _ inputs.length]; omega,
      fun R s => (checks R s).append (checks' R s)⟩

variable (Given) in
/-- The test checks and performs any instruction. -/
theorem Equipped.exists_step (equipped : Equipped X tables O Y F n₁ n₂ n₃) (i : Instruction I (In ⊕ U) Q) :
    ∃ checks performs : Code Given In U Q X S,
      Takes (checks ++ performs) (Count.steps i + n₁ * Count.hashes i + n₂ * Count.decapsulations i)
        (i.gateCount + n₃ * Count.superpositions i) ∧
      ∀ R s, ((setting tables R s).Checks checks fun g z => verdictOn (Y R s).Has (F R s) (asked g z i)) ∧
        (setting tables R s).Performs performs (O R s) i := by
  rcases same : moved (I' := randomFunction) (placement (Given := Given) (S := S) (X := X)) i with _ | i'
  case some =>
    have silent (g z) : asked g z i = [] := by rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> cases same <;> rfl
    refine ⟨[], [i'], (takes_moved same).mono (by omega), fun R s => ⟨?_, Setting.performs_moved status_stable same⟩⟩
    simp only [silent]
    exact Setting.checks_nil
  rcases i with (_ | _ | _ | ⟨k, query, answer⟩) | _ | ⟨n, registers⟩ | _ | _ | _
  case none.classical.ask =>
    obtain ⟨a, b, total, records, answers⟩ := equipped.classical k
    obtain ⟨l, cost, checks⟩ := exists_classical_check Given Q X records query
    obtain ⟨l', cost', performs⟩ := exists_answer Given Q X answers query answer
    refine ⟨l, l', (cost.append cost').mono ?_, fun R s => ⟨?_, performs R s⟩⟩
    · simp only [Count.hashes, Count.decapsulations]
      split_ifs at * <;> omega
    · exact l.append_nil ▸ (checks R s).append Setting.checks_nil
  case none.queries =>
    obtain ⟨a, r, b, total, decides, records, answers⟩ := equipped.superposed
    obtain ⟨l, cost, checks⟩ := exists_measured_checks Given In U decides records <|
      .ofFn fun j : Fin n => ⟨fun p => registers (j, inl p), fun _ _ same => by simpa using same⟩
    obtain ⟨l', cost', performs⟩ := exists_superposed_answers (tables := tables) Given In U answers registers
    refine ⟨l, l', ((takes_of_work cost).append (takes_of_work cost')).mono ⟨Nat.zero_le _, ?_⟩,
      fun R s => ⟨?_, performs R s⟩⟩
    · rw [List.length_ofFn, ← Nat.add_mul]
      exact Nat.le_add_left_of_le (Nat.mul_le_mul_right n total)
    · specialize checks R s
      simp only [List.map_ofFn] at checks
      exact checks
  all_goals cases same

variable (Given) in
theorem Equipped.exists_simulation (equipped : Equipped X tables O Y F n₁ n₂ n₃) (E : QuantumProgram I In Out) :
    ∃ l : Code Given In E.Wire E.Qubit X S,
      Takes l ((usage E).steps + n₁ * (usage E).N + n₂ * (usage E).Nd) ((usage E).g + n₃ * (usage E).Q) ∧
      ∀ R s, (setting tables R s).Simulates l (O R s) (Y R s).Has (F R s) E.instructions := by
  simp only [usage, QuantumProgram.gates]
  induction E.instructions with
  | nil => exact ⟨[], ⟨le_rfl, le_rfl⟩, fun _ _ => Setting.simulates_nil fun _ _ status => congrArg weight status.2⟩
  | cons i program later =>
    obtain ⟨checks, performs, cost, step⟩ := equipped.exists_step Given i
    obtain ⟨l, cost', simulates⟩ := later
    refine ⟨checks ++ performs ++ l, (cost.append cost').mono ?_, fun R s => ?_⟩
    · simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega
    · exact List.append_assoc .. ▸ .cons (step R s).1 (step R s).2 (simulates R s)

/-- The whole test is the setup, followed by this simulation. -/
theorem Equipped.exists_test [Finite Given] [Fintype In] (equipped : Equipped X tables O Y F n₁ n₂ n₃)
    (E : QuantumProgram I In Out) {prepare : randomFunction.Oracles → Bits Given → S} {input : S → Bits In}
    (prepares : Routine randomFunction (fun R (_ : Unit) => prepare R) c) (noTables : c.stored = 0)
    (wired : IsProj input) : ∃ M : QuantumProgram randomFunction Given Unit,
      Takes M.instructions ((c + .gates ((tables.map Table.size).sum + 2 * len S + Fintype.card In + 6)).classical +
        ((usage E).steps + n₁ * (usage E).N + n₂ * (usage E).Nd)) ((usage E).g + n₃ * (usage E).Q) ∧
      ∀ R y, M.accepts R y =
        stopsAt E (O R (prepare R y)) (Y R (prepare R y)) (input (prepare R y)) (F R (prepare R y)) := by
  obtain ⟨setup, cost, starts⟩ := exists_setup (E.Wire ⊕ Fin 2 ⊕ Fin 2) prepares noTables wired tables
  obtain ⟨l, cost', simulates⟩ := equipped.exists_simulation Given E
  refine ⟨⟨_, E.Qubit ⊕ X, setup.map .classical ++ l, fun _ => guestWire (statusWire 1)⟩,
    ((takes_steps cost).append cost').mono ⟨le_rfl, (Nat.zero_add _).le⟩, fun R y => ?_⟩
  obtain ⟨ready, start⟩ := starts R y
  have run := simulates R (prepare R y) 0 _ zeroState ⟨ready, by rw [start]; rfl⟩
  have begins : own (guestState (runSteps R setup (.start y))) = .start (input (prepare R y)) := by
    rw [start]
    exact congrArg (State.mk · _) (funext fun | inl _ | inr _ => rfl)
  rw [resume, ite_eq_left rfl, Setting.value, beside_zeroState] at run
  rw [stopsAt_eq, ← begins, accepts_eq_mean]
  exact (mean_steps ..).trans run

end

/-! ## From routines -/

theorem _root_.EitherKEM.Routine.verdict [Wired A] {stops counts : I.Oracles → S → A → Prop}
    (h : Routine I (fun R s q => (decide (stops R s q), decide (counts R s q))) c) :
    Routine I (fun R s q => verdict (stops R s q) (counts R s q)) (c + .gates 12) := by
  have constant (σ : Verdict) : HasCirc (fun _ : Bool × Bool => σ) 0 := (IsProj.const σ).hasCirc
  have choice : HasCirc (fun p : Bool × Bool => if p.1 then if p.2 then ![1, 1] else ![1, 0] else (0 : Verdict)) _ :=
    .ifThenElse (u := 0) (IsProj.id.fst.hasCirc.congr (by simp))
      (.ifThenElse (u := 0) (IsProj.id.snd.hasCirc.congr (by simp)) (constant _) (constant _)) (constant _)
  refine (h.map (choice.mono (by simp))).congr fun R s q => ?_
  by_cases counted : counts R s q <;> simp [Puncturing.verdict, counted]

theorem _root_.EitherKEM.Routine.recording [Finite A] {v : randomFunction.Oracles → S → Bits A → Verdict}
    (h : Routine randomFunction v c) : Routine randomFunction (recording v) (c + .gates 10) := by
  have earlier : HasCirc (fun p : Verdict × Verdict => first p.1 p.2) _ :=
    .ifThenElse (s := 0) (t := 0) (.decideEq (s := 0) (t := 0) IsProj.id.fst.hasCirc (IsProj.const _).hasCirc)
      IsProj.id.snd.hasCirc IsProj.id.fst.hasCirc
  have status : Routine randomFunction (fun _ (_ : S) (x : Bits (Fin 2 ⊕ A)) => x ∘ inl) 0 :=
    .wires (isProj_comp IsProj.id.snd inl)
  have latest := h.comp_proj (w := fun _ (x : Bits (Fin 2 ⊕ A)) => x ∘ inr) (isProj_comp IsProj.id.snd inr)
  exact ((status.prodMk latest).map earlier).mono (by simp)

end Puncturing

open Puncturing

/-- The solver has two routines for one kind of query, which together cost `c`. One computes the answer. The other
decides whether the run stops, and whether that stop counts, which may depend on whether the query is in
superposition. -/
def Handles [Finite A] [Finite B] (answer : randomFunction.Oracles → S → Bits A → Bits B)
    (stops : randomFunction.Oracles → S → Bits A → Prop) (counts : randomFunction.Oracles → S → Bool → Bits A → Prop)
    (c : Cost) : Prop :=
  ∃ a b, a + b ≤ c ∧ Routine randomFunction answer a ∧ ∀ superposed,
    Routine randomFunction (fun R s q => (decide (stops R s q), decide (counts R s superposed q))) b

section
variable [Finite A] [Fintype B] {answer : randomFunction.Oracles → S → Bits A → Bits B}
  {stops : randomFunction.Oracles → S → Bits A → Prop} {counts : randomFunction.Oracles → S → Bool → Bits A → Prop}

theorem Handles.callable (h : Handles answer stops counts c) :
    ∃ needed : List (Table (StateBit S)), (needed.map Table.size).sum ≤ c.stored ∧ ∀ tables, needed ⊆ tables →
      ∃ a b, a + b ≤ c.classical + 2 * Fintype.card B + 2 ^ 10 ∧
        Callable tables (recording fun R s q => verdict (stops R s q) (counts R s false q)) a ∧
        Callable tables answer b := by
  obtain ⟨a, b, total, answers, decides⟩ := h
  obtain ⟨needed, size, records⟩ := (decides false).verdict.recording.callable
  obtain ⟨needed', size', answers⟩ := answers.callable
  refine ⟨needed ++ needed', ?_, fun tables enough => ⟨_, _, ?_, records tables (List.append_subset.1 enough).1,
    answers tables (List.append_subset.1 enough).2⟩⟩ <;>
  · simp [Cost.classical, hashGates] at total size ⊢
    omega

theorem Handles.superposable (h : Handles answer stops counts c) :
    ∃ (X : Type) (_ : Fintype X) (a b : ℕ), 2 * a + b ≤ 2 * c.reversible + 18 * len S + 3 * Fintype.card B + 2 ^ 10 ∧
      Superposable X (fun R s q => verdict (stops R s q) (counts R s true q)) a ∧ Superposable X answer b := by
  obtain ⟨a, b, total, answers, decides⟩ := h
  obtain ⟨Spare, _, decides⟩ := (decides true).verdict.exists_adder
  obtain ⟨Spare', _, answers⟩ := answers.exists_adder
  refine ⟨Fin 2 ⊕ Spare ⊕ Spare', inferInstance, _, _, ?_, ⟨Spare, .sumMap (.refl _) .inl, decides⟩,
    Spare', .sumMap (.refl _) .inr, answers⟩
  simp [Cost.reversible] at total ⊢
  omega

end

variable {P : Params} {CT V : Type} {h d : ℕ} {c₀ c₁ c₂ : Cost}

/-- **The test** prepares a state from its input. It runs the attacker `E` with the oracles `O`, punctured at `Y`, and
accepts if the run stops at a query in `F`. It has quantum gates only if she has. -/
theorem exists_punctured [Finite CT] [Fintype V] [Finite Given] [Fintype In]
    (E : QuantumProgram (queries P CT V h d) In Out) (priced : 0 < h)
    {prepare : randomFunction.Oracles → Bits Given → S} {input : S → Bits In}
    (O : randomFunction.Oracles → S → (queries P CT V h d).Oracles)
    (Y : randomFunction.Oracles → S → QuerySet (queries P CT V h d))
    (F : randomFunction.Oracles → S → Stop (queries P CT V h d) → Prop)
    (prepares : Routine randomFunction (fun R (_ : Unit) => prepare R) c₀) (noTables : c₀.stored = 0)
    (wired : IsProj input)
    (hashes : Handles (A := P.HashInput) (B := Fin 1088) (O · · .hash) (Y · · .hash)
      (fun R s superposed q => F R s ⟨superposed, .hash, q⟩) c₁)
    (decapsulations : Handles (A := CT) (B := V ⊕ Fin P.keyLength) (O · · .decaps) (Y · · .decaps)
      (fun R s superposed q => F R s ⟨superposed, .decaps, q⟩) c₂) :
    ∃ M : QuantumProgram randomFunction Given Unit,
      M.classicalCost + 2 ^ 12 * M.gates ≤ (usage E).steps + (c₁.classical + 2 ^ 12) * (usage E).N +
        (c₂.classical + 2 * (Fintype.card V + P.keyLength) + 2 ^ 10) * (usage E).Nd +
        2 ^ 12 * ((usage E).g + (2 * c₁.reversible + 18 * len S + 2 ^ 13) * (usage E).Q) +
        (c₀.classical + c₁.stored + c₂.stored + 2 * len S + Fintype.card In + 6) ∧
      (E.gates = 0 → M.gates = 0) ∧
      ∀ R y, M.accepts R y =
        stopsAt E (O R (prepare R y)) (Y R (prepare R y)) (input (prepare R y)) (F R (prepare R y)) := by
  obtain ⟨tables₁, size₁, hash⟩ := hashes.callable
  obtain ⟨tables₂, size₂, decaps⟩ := decapsulations.callable
  obtain ⟨tables₃, size₃, record⟩ := (Routine.input (S := S) (X := Verdict)).recording.callable
  obtain ⟨X, _, a, b, total, decides, answers⟩ := hashes.superposable
  have equipped : Equipped X (tables₁ ++ (tables₂ ++ tables₃)) O Y F (c₁.classical + 2 ^ 12)
      (c₂.classical + 2 * (Fintype.card V + P.keyLength) + 2 ^ 10) (2 * c₁.reversible + 18 * len S + 2 ^ 13) := by
    refine ⟨fun | .hash => ?_ | .decaps => ?_, a, _, b, ?_, decides, record _ fun _ mem => by simp [mem], answers⟩
    · obtain ⟨a, b, total, both⟩ := hash (tables₁ ++ (tables₂ ++ tables₃)) fun _ mem => by simp [mem]
      exact ⟨a, b, total.trans (by rw [ite_eq_left rfl, Fintype.card_fin]; omega), both⟩
    · obtain ⟨a, b, total, both⟩ := decaps (tables₁ ++ (tables₂ ++ tables₃)) fun _ mem => by simp [mem]
      exact ⟨a, b, total.trans (by rw [ite_eq_right Request.noConfusion, Fintype.card_sum, Fintype.card_fin]), both⟩
    · simp [Cost.classical] at total ⊢
      omega
  obtain ⟨M, ⟨cost, gates⟩, accepts⟩ := equipped.exists_test E prepares noTables wired
  replace cost : M.classicalCost + M.gates ≤ _ := (work_eq M.instructions).ge.trans cost
  replace gates : M.gates ≤ _ := gates
  refine ⟨M, ?_, fun none => Nat.le_zero.1 (gates.trans ?_), accepts⟩
  · simp only [Cost.classical, Cost.add_def, Cost.gates, Cost.zero_def, List.map_append, List.sum_append,
      Nat.add_zero] at size₃ cost ⊢
    omega
  · have none : (usage E).g = 0 := none
    have unused : (usage E).Q = 0 :=
      (Nat.mul_eq_zero.1 (Nat.le_zero.1 (none ▸ (usage_bounds E).1))).resolve_left priced.ne'
    simp [none, unused]

end EitherKEM
