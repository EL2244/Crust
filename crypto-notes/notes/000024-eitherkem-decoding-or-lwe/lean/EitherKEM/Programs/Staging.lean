import EitherKEM.Definitions.Usage
import EitherKEM.Programs.Host
import ShannonKEM.Quantum.Programs.Basic
/-!
# Staging a game for the attacker

A reduction prepares the attacker's input, runs her, passes on her hash queries, and answers her decapsulation queries
by a routine. It is again a program. Her own steps, gates and hash queries are unchanged (Step 4 of Theorem 10.4).
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (IsProj len)

/-! ## What classical steps use -/

section
variable {I : QuantumInterface} {W Q : Type}

theorem count_steps (l : Steps I W) : ((l.map (.classical (Q := Q))).map Count.steps).sum = (stepsCost l).steps := by
  induction l with
  | nil => rfl
  | cons step l rest =>
    rw [List.map_cons, List.map_cons, List.sum_cons, rest]
    cases step <;> simp [stepsCost, Count.steps, Instruction.classicalCost, Cost.query, apply_ite Cost.steps]

theorem count_hashes (l : Steps I W) : ((l.map (.classical (Q := Q))).map Count.hashes).sum = (stepsCost l).hashes := by
  induction l with
  | nil => rfl
  | cons step l rest =>
    rw [List.map_cons, List.map_cons, List.sum_cons, rest]
    cases step <;> simp [stepsCost, Count.hashes, Cost.query, apply_ite Cost.hashes]

theorem count_decapsulations (l : Steps I W) :
    ((l.map (.classical (Q := Q))).map Count.decapsulations).sum = (stepsCost l).decaps := by
  induction l with
  | nil => rfl
  | cons step l rest =>
    rw [List.map_cons, List.map_cons, List.sum_cons, rest]
    cases step <;> simp [stepsCost, Count.decapsulations, Cost.query, apply_ite Cost.decaps]

theorem accepts_eq_mean {In : Type} (E : QuantumProgram I In Unit) (O x) : E.accepts O x =
    mean O (fun s => if s.wires (E.output ()) = 1 then 1 else 0) E.instructions (.start x) zeroState := by
  refine congrArg (mean O · _ _ _) (funext fun s => ?_)
  by_cases one : s.wires (E.output ()) = 1
  exacts [(ite_eq_left (funext fun _ => one)).trans (ite_eq_left one).symm,
    (ite_eq_right fun same => one (congrFun same ())).trans (ite_eq_right one).symm]

variable {weight : Instruction I W Q → ℕ} (free : ∀ step, weight (.classical step) = 0)
include free

/-- Classical steps use no quantum resources. -/
theorem count_quantum (l : Steps I W) : ((l.map .classical).map weight).sum = 0 := by
  induction l with
  | nil => rfl
  | cons step l rest => rw [List.map_cons, List.map_cons, List.sum_cons, rest, free]

/-- Classical steps at the start and at the end do not lengthen a coherent phase. -/
theorem longestPhase_between (first : Steps I W) (l : List (Instruction I W Q)) (last : Step I.toInterface W) :
    longestPhase weight 0 (first.map .classical ++ (l ++ [.classical last])) = longestPhase weight 0 l := by
  rw [longestPhase_append (by simp), count_quantum free]
  suffices ∀ d, longestPhase weight d (l ++ [.classical last]) = longestPhase weight d l from this 0
  induction l with
  | nil => simp [longestPhase, free]
  | cons i l rest => cases i <;> simp [longestPhase, rest]

end

/-! ## The reduction -/

/-- `b` uses what `e` uses, with a `setup` at the start and the cost `each` in place of every decapsulation query. -/
structure Usage.Extends (b e : Usage) (setup each : Cost) : Prop where
  steps : b.steps ≤ e.steps + each.steps * e.Nd + setup.steps
  hashes : b.N ≤ e.N + each.hashes * e.Nd + setup.hashes
  decaps : b.Nd ≤ each.decaps * e.Nd + setup.decaps
  quantum : b.Q ≤ e.Q ∧ b.Δ ≤ e.Δ ∧ b.g ≤ e.g ∧ b.D ≤ e.D

variable {P : Params} {CT V CT' V' Given In U Q S : Type} [Wired S] {h d h' d' : ℕ} {setup each : Cost}

/-- Hash queries are passed on, and a subroutine takes the place of each decapsulation query. -/
def staging (subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) → Steps (queries P CT' V' h' d') (HostWire Given U S)) :
    Translation (queries P CT V h d) (queries P CT' V' h' d') U (HostWire Given U S) Q Q where
  toPlacement := guest (.refl Q)
  ask
    | .hash, query, answer => [.classical (.ask Request.hash (guestWire ∘ query) (answer.trans guestWire))]
    | .decaps, query, answer => (subroutine query answer).map .classical
  queries n registers := [.queries n registers]

variable {subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) → Steps (queries P CT' V' h' d') (HostWire Given U S)}

/-- The instructions `l` use what `i` uses, with the cost `each` in place of a decapsulation query. -/
structure Replaces {I I' : QuantumInterface} {W W' : Type} (l : List (Instruction I' W' Q)) (i : Instruction I W Q)
    (each : Cost) : Prop where
  steps : (l.map Count.steps).sum ≤ Count.steps i + each.steps * Count.decapsulations i
  hashes : (l.map Count.hashes).sum ≤ Count.hashes i + each.hashes * Count.decapsulations i
  decaps : (l.map Count.decapsulations).sum ≤ each.decaps * Count.decapsulations i
  superpositions : (l.map Count.superpositions).sum ≤ Count.superpositions i
  rounds : (l.map fun j => min 1 (Count.superpositions j)).sum ≤ min 1 (Count.superpositions i)
  gates : (l.map Instruction.gateCount).sum ≤ i.gateCount
  layers : (l.map Instruction.layers).sum ≤ i.layers
  coherent : i ≠ .restart → .restart ∉ l

/-- One instruction takes the place of another. -/
theorem Replaces.single {I I' : QuantumInterface} {W W' : Type} {j : Instruction I' W' Q} {i : Instruction I W Q}
    (steps : Count.steps j ≤ Count.steps i) (hashes : Count.hashes j ≤ Count.hashes i)
    (decaps : Count.decapsulations j = 0) (superpositions : Count.superpositions j = Count.superpositions i)
    (gates : j.gateCount ≤ i.gateCount) (layers : j.layers ≤ i.layers) (restart : j = .restart → i = .restart) :
    Replaces [j] i each := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun other mem => other (restart (List.mem_singleton.1 mem).symm)⟩ <;>
    rw [List.map_singleton, List.sum_singleton] <;> omega

theorem staging_replaces (cheaper : h' ≤ h) (cost : ∀ query answer, stepsCost (subroutine query answer) ≤ each)
    (i : Instruction (queries P CT V h d) U Q) : Replaces ((staging subroutine).instruction i) i each := by
  rcases i with (_ | _ | _ | ⟨_ | _, query, answer⟩) | ⟨_ | _, _⟩ | _ | ⟨_ | _, _, _⟩ | _ | _
  case classical.ask.decaps =>
    obtain ⟨steps, hashes, decaps, -⟩ := cost query answer
    show Replaces ((subroutine query answer).map .classical) _ _
    exact ⟨(count_steps _).trans_le (by simpa [Count.steps, Count.decapsulations] using steps),
      (count_hashes _).trans_le (by simpa [Count.hashes, Count.decapsulations] using hashes),
      (count_decapsulations _).trans_le (by simpa [Count.decapsulations] using decaps),
      (count_quantum (fun _ => rfl) _).le, (count_quantum (fun _ => rfl) _).le, (count_quantum (fun _ => rfl) _).le,
      (count_quantum (fun _ => rfl) _).le, by simp⟩
  case gates.nil | measure.zero => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun _ => List.not_mem_nil⟩
  case classical.ask.hash =>
    exact .single le_rfl (by simp [Count.hashes]) (ite_eq_left rfl) rfl le_rfl le_rfl nofun
  case queries n _ => exact .single le_rfl le_rfl rfl rfl (Nat.mul_le_mul_left n cheaper) le_rfl nofun
  case restart => exact .single le_rfl le_rfl rfl rfl le_rfl le_rfl fun _ => rfl
  all_goals
    refine .single ?_ le_rfl rfl rfl ?_ le_rfl nofun <;>
      simp [Count.steps, Instruction.gateCount, Instruction.classicalCost, Step.cost, Placement.layer, comp_def]

/-- **Staging.** The reduction outputs the attacker's bit if its state is `ok`, and 0 otherwise. -/
theorem exists_staged [Finite CT] [Fintype V] [Finite Given] [Fintype In]
    (E : QuantumProgram (queries P CT V h d) In Unit) (cheaper : h' ≤ h)
    {prepare : (queries P CT' V' h' d').Oracles → Bits Given → S} {ok : S → Bool} {input : S → Bits In}
    {decaps : (queries P CT' V' h' d').Oracles → S → Bits CT → Bits (V ⊕ Fin P.keyLength)}
    (prepares : Routine (queries P CT' V' h' d') (fun O (_ : Unit) => prepare O) setup) (noTables : setup.stored = 0)
    (okWire : IsProj ok) (inputWires : IsProj input) (answers : Routine (queries P CT' V' h' d') decaps each) :
    ∃ B : QuantumProgram (queries P CT' V' h' d') Given Unit,
      (usage B).Extends (usage E) (setup + .gates (each.stored + 2 * len S + Fintype.card In + 7))
        (each + .gates (2 * Fintype.card (V ⊕ Fin P.keyLength))) ∧
      ∀ (O : (queries P CT' V' h' d').Oracles) y (staged : (queries P CT V h d).Oracles),
        staged .hash = O .hash → staged .decaps = decaps O (prepare O y) →
        B.accepts O y = if ok (prepare O y) then E.accepts staged (input (prepare O y)) else 0 := by
  obtain ⟨tables, size, subroutines⟩ := answers.exists_subroutine
  choose subroutine cost answered using subroutines Given (V := In ⊕ E.Wire) (List.Subset.refl tables)
  obtain ⟨first, firstCost, started⟩ := exists_setup E.Wire prepares noTables inputWires tables
  obtain ⟨name, named⟩ := exists_names okWire
  let T := staging (h := h) (d := d) (Q := E.Qubit) subroutine
  let last : Step (queries P CT' V' h' d').toInterface (HostWire Given (In ⊕ E.Wire) S) :=
    .gate (fun a b => if a = 1 then b else 0) (stateWire (name ())) (guestWire (E.output ())) (scratchWire 0)
  refine ⟨{ Wire := (In ⊕ E.Wire) ⊕ StateBit S ⊕ ℕ, Qubit := E.Qubit, output := fun _ => scratchWire 0
            instructions := first.map .classical ++ (E.instructions.flatMap T.instruction ++ [.classical last]) },
    ?_, fun O y staged hash decapsulates => ?_⟩
  · have one (i) : Replaces (T.instruction i) i _ := staging_replaces cheaper cost i
    have steps := sum_flatMap_le (l := E.instructions) fun i _ => (one i).steps
    have hashes := sum_flatMap_le (l := E.instructions) fun i _ => (one i).hashes
    have decaps := sum_flatMap_le (l := E.instructions) fun i _ => (one i).decaps
    have superpositions := sum_flatMap_le (l := E.instructions) fun i _ => (one i).superpositions
    have gates := sum_flatMap_le (l := E.instructions) fun i _ => (one i).gates
    have phase {w w'} (le : ∀ i, ((T.instruction i).map w').sum ≤ w i) :
        longestPhase w' 0 (E.instructions.flatMap T.instruction) ≤ longestPhase w 0 E.instructions := by
      simpa only [one_mul] using longestPhase_flatMap_le (l := E.instructions) (T := T.instruction) (a := 1) (b := 1)
        (d := 0) rfl (fun i _ other => ⟨(one i).coherent other, Nat.mul_le_mul_left 1 (le i)⟩) le_rfl
    simp only [List.sum_map_add, List.sum_map_mul_left] at steps hashes decaps
    rw [Cost.le_iff, ← count_steps (Q := E.Qubit), ← count_hashes (Q := E.Qubit),
      ← count_decapsulations (Q := E.Qubit)] at firstCost
    have tiny : Count.steps (.classical (Q := E.Qubit) last) = 1 ∧ Count.hashes (.classical (Q := E.Qubit) last) = 0 ∧
        Count.decapsulations (.classical (Q := E.Qubit) last) = 0 := ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, (longestPhase_between (fun _ => rfl) ..).trans_le (phase fun i => (one i).rounds), ?_,
      (longestPhase_between (fun _ => rfl) ..).trans_le (phase fun i => (one i).layers)⟩ <;>
      simp only [usage, QuantumProgram.gates, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    iterate 3
      simp only [Cost.add_def, Cost.gates] at firstCost steps hashes decaps ⊢
      omega
    · rwa [count_quantum (fun _ => rfl), Nat.zero_add]
    · rwa [count_quantum (fun _ => rfl), Nat.zero_add]
  obtain ⟨ready, start⟩ := started O y
  generalize prepare O y = s at ready start decapsulates
  -- The guest does not notice that she runs inside the reduction.
  have same := T.mean_eq (O := staged) (O' := O) (f := fun st => if ok s ∧ st.wires (E.output ()) = 1 then 1 else 0)
    (f' := fun st => if st.wires (scratchWire 0) = 1 then 1 else 0) (Ready tables s) E.instructions [.classical last]
    (fun _ _ => Ready.stable) ?ask ?queries ?last _ zeroState ready
  case ask =>
    rintro (_ | _) query answer st ψ rest ready
    · exact ⟨_, ready.write answer (O .hash _), (guestState_write st answer _).trans (by rw [← hash]; rfl), rfl⟩
    · obtain ⟨ready', answer⟩ := answered query answer O s st ready
      exact ⟨_, ready', answer.trans (by rw [← decapsulates]; rfl), mean_steps ..⟩
  case queries =>
    exact fun n registers _ st ψ rest _ => congrArg (mean O _ rest st)
      ((applyQueries_beside (isOutside_blank (.refl E.Qubit)) (O .hash) registers ψ).trans (by rw [← hash]; rfl))
  case last =>
    intro st ψ ready
    have flag : st.wires (stateWire (name ())) = if ok s then 1 else 0 := (ready.wires _).trans (congrFun (named s) ())
    rw [mean_classical, mean_nil, run_gate]
    show _ = _ * if ok s ∧ st.wires (guestWire (E.output ())) = 1 then 1 else 0
    cases okay : ok s <;> simp [flag, okay]
  rw [beside_zeroState, show T.pull _ = _ from start] at same
  rw [accepts_eq_mean, accepts_eq_mean]
  refine (mean_steps ..).trans (same.trans ?_)
  cases ok s <;> simp [mean_const]

end EitherKEM
