import ShannonKEM.Quantum.Watching.ProbingCost
import ShannonKEM.Quantum.Watching.WatchedRuns
/-!
# The program that watches

The *detector* runs a program with probes for two flags, and measures them after each layer of queries.
It accepts if the first flag is seen before the second. After a detection it goes on running the
program, whose state no longer matters.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Sum Function Shared.Quantum
variable {I J : QuantumInterface} {In W Q : Type} [Fintype Q] [DecidableEq Q]

/-- The latches hold the verdict `o`, or none. -/
def Holds (s : State (In ⊕ W ⊕ Extra)) (o : Option Bool) : Prop :=
  ∀ v, s.wires (extra (.latch v)) = if o = some v then 1 else 0

theorem run_records (O : J.Oracles) (v : Bool) (l : List ℕ) (s : State (In ⊕ W ⊕ Extra))
    {o : Option Bool} (h : Holds s o) :
    let s' := (l.flatMap (record v)).foldl (Step.run O) s
    oldState s' = oldState s ∧ (∀ i, s'.wires (extra (.flag i)) = s.wires (extra (.flag i))) ∧
      Holds s' (o.or (if ∃ i ∈ l, s.wires (extra (.flag i)) = 1 then some v else none)) := by
  induction l generalizing s o with
  | nil => simpa using h
  | cons i l ih =>
    have first : let s' := (record v i).foldl (Step.run O) s
        oldState s' = oldState s ∧ (∀ i, s'.wires (extra (.flag i)) = s.wires (extra (.flag i))) ∧
          Holds s' (o.or (if s.wires (extra (.flag i)) = 1 then some v else none)) := by
      refine ⟨congrArg (State.mk · _) (funext fun w => ?_), fun _ => ?_, fun u => ?_⟩
      iterate 2 simp [record, Step.run, State.write, extend]
      by_cases up : s.wires (extra (.flag i)) = 1 <;> rcases o with _ | _ | _ <;> cases u <;>
        cases v <;> simp [record, Step.run, State.write, extend, up, h true, h false]
    obtain ⟨old, flags, holds⟩ := ih _ first.2.2
    simp only [List.flatMap_cons, List.foldl_append]
    refine ⟨old.trans first.1, fun i => (flags i).trans (first.2.1 i), ?_⟩
    simp only [first.2.1] at holds
    by_cases up : s.wires (extra (.flag i)) = 1 <;> cases o <;> simpa [up] using holds

/-- The detector accepts if the latch of the first flag is set. -/
def result (s : State (In ⊕ W ⊕ Extra)) : ℝ := if s.wires (extra (.latch true)) = 1 then 1 else 0

/-- Once there is a verdict, the instructions do not change it. -/
def Settled (O : J.Oracles) (l : List (Instruction J (In ⊕ W ⊕ Extra) Q)) : Prop :=
  ∀ s v ψ, Holds s (some v) → mean O result l s ψ = normSq ψ * if v then 1 else 0

section
variable {O : J.Oracles} {rest : List (Instruction J (In ⊕ W ⊕ Extra) Q)} {m : ℕ}

private theorem after_readout (q : Fin m → Q) (v : Bool) {s : State (In ⊕ W ⊕ Extra)} {o : Option Bool}
    (h : Holds s o) : ∃ next : Bits (Fin m) → State _,
      (∀ x, oldState (next x) = oldState s ∧ Holds (next x) (o.or (if x = 0 then none else some v))) ∧
      ∀ ψ, mean O result (readout q v ++ rest) s ψ = ∑ x, mean O result rest (next x) (collapse q x ψ) := by
  let wire (i : Fin m) : In ⊕ W ⊕ Extra := extra (.flag i)
  refine ⟨fun x => ((List.range m).flatMap (record v)).foldl (Step.run O) (s.write wire x), fun x => ?_,
    fun ψ => by simp only [readout, List.cons_append, mean_measure, mean_steps, wire]⟩
  have read (i : Fin m) : (s.write wire x).wires (extra (.flag i)) = x i :=
    Injective.extend_apply (f := wire) (fun i j => by simp [wire, Fin.ext_iff]) _ _ i
  obtain ⟨old, -, holds⟩ := run_records O v (List.range m) (s.write wire x) (o := o)
    fun u => (extend_outside _ _ (by simp [wire])).trans (h u)
  refine ⟨old.trans (congrArg (State.mk · _) (funext fun w => extend_outside _ _ (by simp [wire]))), ?_⟩
  have one : ∀ b : Bit, b = 1 ↔ ¬ b = 0 := by decide
  have : (∃ i ∈ List.range m, (s.write wire x).wires (extra (.flag i)) = 1) ↔ ¬ x = 0 := by
    simp only [funext_iff, not_forall, Pi.zero_apply, ← one, ← read, List.mem_range]
    exact ⟨fun ⟨i, lt, h⟩ => ⟨⟨i, lt⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  simpa only [this, ite_not] using holds

theorem Settled.readout (settled : Settled O rest) (q : Fin m → Q) (v : Bool) :
    Settled O (readout q v ++ rest) := fun s u ψ h => by
  obtain ⟨next, holds, run⟩ := after_readout (O := O) (rest := rest) q v h
  rw [run, ← sum_normSq_collapse q ψ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => settled _ u _ (holds x).2

/-- Without a verdict so far, any outcome but 0 gives the verdict `v`. -/
theorem Settled.mean_readout (settled : Settled O rest) (q : Fin m → Q) (v : Bool)
    {s : State (In ⊕ W ⊕ Extra)} (h : Holds s none) : ∃ s', oldState s' = oldState s ∧ Holds s' none ∧
      ∀ ψ, mean O result (Watching.readout q v ++ rest) s ψ =
        (normSq ψ - normSq (collapse q 0 ψ)) * (if v then 1 else 0) +
          mean O result rest s' (collapse q 0 ψ) := by
  obtain ⟨next, holds, run⟩ := after_readout (O := O) (rest := rest) q v h
  refine ⟨next 0, (holds 0).1, by simpa using (holds 0).2, fun ψ => ?_⟩
  rw [run, ← sum_normSq_collapse q ψ, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_sub_cancel_left, add_comm, Finset.sum_mul]
  exact congrArg (· + _) (Finset.sum_congr rfl fun x hx =>
    settled _ v _ (by simpa [(Finset.mem_erase.1 hx).1] using (holds x).2))

end

variable (ρ : Reflection) (a₀ : I.Answer I.hash)

def detector : Translation I (I.flagged 2) (In ⊕ W) (In ⊕ W ⊕ Extra) Q (Q ⊕ Q × Fin 2) :=
  probing ρ (fun _ => Equiv.refl _) a₀ [(0, true), (1, false)]

variable (O : I.Oracles) (F : Fin 2 → I.QuerySet)

private theorem Holds.write {ι : Type} {s : State (In ⊕ W ⊕ Extra)} {o} (h : Holds s o)
    (w : ι → In ⊕ W) (x : Bits ι) : Holds (s.write (oldWire ∘ w) x) o :=
  fun v => (extend_outside _ _ (by simp)).trans (h v)

private theorem oldState_write {ι : Type} (s : State (In ⊕ W ⊕ Extra)) (w : ι → In ⊕ W) (x : Bits ι) :
    oldState (s.write (oldWire ∘ w) x) = (oldState s).write w x :=
  congrArg (State.mk · _) (extend_comp_embedding _ _ _ _)

/-- A classical step of the program, with a look at its flags. -/
private theorem detector_step (step : Step I.toInterface (In ⊕ W)) {s : State (In ⊕ W ⊕ Extra)} {o}
    (h : Holds s o) : ∃ s', oldState s' = step.run O (oldState s) ∧
      Holds s' (o.or (if Asks (F 0) (oldState s) step then some true
        else if Asks (F 1) (oldState s) step then some false else none)) ∧
      ∀ rest (ψ : Ket (Bits (Q ⊕ Q × Fin 2))),
        mean (withFlags O F) result ((detector ρ a₀).instruction (.classical step) ++ rest) s ψ =
          mean (withFlags O F) result rest s' ψ := by
  cases step with
  | gate op a b c =>
    exact ⟨_, oldState_write s _ _, by simpa [Asks] using h.write _ _, fun _ _ => rfl⟩
  | load m address word =>
    refine ⟨_, oldState_write s _ _, by simpa [Asks] using h.write _ _, fun _ _ => ?_⟩
    simp [Translation.instruction, detector, probing, mean_classical, Step.run, oldState]
  | store m address word =>
    exact ⟨Step.run (withFlags O F) s (.store m (address.map oldWire) (word.map oldWire)),
      by simp [Step.run, oldState], by simpa [Asks, Holds, Step.run] using h, fun _ _ => rfl⟩
  | ask k query answer =>
    obtain ⟨old, flags, latches⟩ := run_flaggedAnswer (fun _ => Equiv.refl _) O F k query answer s
    obtain ⟨old₁, flags₁, h₁⟩ := run_records (withFlags O F) true [0] _ fun v => (latches v).trans (h v)
    obtain ⟨old₂, -, h₂⟩ := run_records (withFlags O F) false [1] _ h₁
    refine ⟨_, old₂.trans (old₁.trans old), fun v => (h₂ v).trans ?_, fun _ _ => rfl⟩
    have first := flags 0
    have second := flags 1
    simp only [Fin.val_zero, Fin.val_one] at first second
    simp only [List.mem_singleton, exists_eq_left, flags₁, first, second, Asks]
    by_cases up : F 0 k ((oldState s).wires ∘ query) <;>
      by_cases up' : F 1 k ((oldState s).wires ∘ query) <;> cases o <;> simp [up, up']

private theorem detector_queries (m registers rest) (s : State (In ⊕ W ⊕ Extra))
    (ψ : Ket (Bits (Q ⊕ Q × Fin 2))) :
    mean (withFlags O F) result ((detector ρ a₀).instruction (.queries m registers) ++ rest) s ψ =
      mean (withFlags O F) result (readout (fun i => inr (probe a₀ registers 0 i)) true ++
        (readout (fun i => inr (probe a₀ registers 1 i)) false ++ rest)) s
      (applyGates s.wires (reflections ρ a₀ registers 2)
        (applyQueries (fun x => (O I.hash x ⧺ fun j => if F j I.hash x then 1 else 0) ∘ Equiv.refl _)
          (probedRegisters (Equiv.refl _) a₀ registers)
          (applyGates s.wires (reflections ρ a₀ registers 2) ψ))) := by
  simp only [Translation.instruction, detector, probing, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.append_assoc, List.nil_append]
  rfl

theorem settled_detector (l : List (Instruction I (In ⊕ W) Q)) :
    Settled (withFlags O F) (l.flatMap (detector ρ a₀).instruction) := by
  induction l with intro s v ψ h
  | nil => cases v <;> simp [mean_nil, result, h true]
  | cons i l ih =>
    rw [List.flatMap_cons]
    cases i with
    | classical step =>
      obtain ⟨s', -, holds, run⟩ := detector_step (Q := Q) ρ a₀ O F step h
      exact (run _ _).trans (ih _ v _ holds)
    | queries m registers =>
      rw [detector_queries, ((ih.readout _ _).readout _ _) s v _ h,
        (actsUnitarily_applyGates _ _).normSq_eq, (actsUnitarily_applyQueries _ _).normSq_eq,
        (actsUnitarily_applyGates _ _).normSq_eq]
    | gates layer _ =>
      rw [Translation.instruction]; split
      · exact ih _ v _ h
      · exact (ih _ v _ h).trans (congrArg (· * _) ((actsUnitarily_applyGates _ _).normSq_eq _))
    | measure m q outcomes =>
      rw [Translation.instruction]; split
      · exact ih _ v _ h
      · rw [← sum_normSq_collapse (inl ∘ q) ψ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => ih _ v _ (h.write _ _)
    | rename w a b =>
      exact (ih _ v _ h).trans (congrArg (· * _) ((actsUnitarily_applyRename _ _ _).normSq_eq _))
    | restart => exact (congrArg (normSq ψ * ·) (ih _ v _ h)).trans (by simp)

/-- The detector makes a watched run. -/
theorem mean_detector {S : I.QuerySet} (union : ∀ k q, S k q ↔ F 0 k q ∨ F 1 k q)
    (disjoint : ∀ k q, F 0 k q → ¬ F 1 k q) (l : List (Instruction I (In ⊕ W) Q))
    (s : State (In ⊕ W ⊕ Extra)) (ψ : Ket (Bits Q)) (h : Holds s none) :
    mean (withFlags O F) result (l.flatMap (detector ρ a₀).instruction) s (withProbes ψ) =
      watched O S (F 0) ρ.z 1 (fun _ => 0) l (oldState s) ψ := by
  induction l generalizing s ψ with
  | nil => simp [mean_nil, watched, result, h true]
  | cons i l ih =>
    have settled := settled_detector ρ a₀ O F l
    rw [List.flatMap_cons]
    cases i with rw [watched]
    | classical step =>
      obtain ⟨s', old, holds, run⟩ := detector_step (Q := Q) ρ a₀ O F step h
      have : Asks S (oldState s) step ↔ Asks (F 0) (oldState s) step ∨ Asks (F 1) (oldState s) step := by
        cases step <;> simp [Asks, union]
      rw [run]
      split_ifs at holds with first second
      · simp [settled _ true _ holds, this, first, normSq_beside]
      · simp [settled _ false _ holds, this, first, second]
      · simp [ih _ _ holds, this, first, second, old]
    | queries m registers =>
      obtain ⟨s₁, old₁, h₁, run₁⟩ := (settled.readout (fun i => inr (probe a₀ registers 1 i))
        false).mean_readout (fun i => inr (probe a₀ registers 0 i)) true h
      obtain ⟨s₂, old₂, h₂, run₂⟩ := settled.mean_readout (fun i => inr (probe a₀ registers 1 i)) false h₁
      have cleared (φ) : probed ρ φ (fun y a => (raised a₀ registers (F · I.hash) y a ∧
          ∀ i, probe a₀ registers 0 i ≠ a) ∧ ∀ i, probe a₀ registers 1 i ≠ a) = withProbes φ := by
        rw [← attach_idle, probed]
        congr 1; funext y a
        refine ite_eq_right fun ⟨⟨⟨i, j, same, _⟩, zero⟩, one⟩ => ?_
        fin_cases j
        exacts [zero i same, one i same]
      have both (y) : hits (S I.hash) registers y =
          hits (F 1 I.hash) registers y + hits (F 0 I.hash) registers y := by
        simp only [hits, Finset.card_filter, ← Finset.sum_add_distrib, union]
        exact Finset.sum_congr rfl fun i _ => by have := disjoint _ (queryInput registers y i); grind
      have commute (T φ) : damp (passing ρ.z T registers) (applyQueries (O I.hash) registers φ) =
          applyQueries (O I.hash) registers (damp (passing ρ.z T registers) φ) := by
        funext y; simp only [applyQueries_apply, damp, passing, hits, queryInput_answered]
      have first : (fun y => ρ.z ^ (Finset.univ.filter fun i =>
          raised a₀ registers (F · I.hash) y (probe a₀ registers 0 i)).card) =
          passing ρ.z (F 0 I.hash) registers := by funext y; simp [passing, hits]
      rw [detector_queries, reflect_query_reflect, run₁, run₂, collapse_probed, collapse_probed,
        cleared, ih _ _ h₂, old₂, old₁, first, normSq_probed, normSq_probed]
      simp only [commute, (actsUnitarily_applyQueries _ _).normSq_eq, normSq_damp, sub_sub_cancel,
        ite_true, Bool.false_eq_true, ite_false, mul_zero, zero_add]
      congr 2; funext y
      simp only [← commute, damp, passing, both, pow_add]
      simp [hits, mul_assoc]
    | gates layer _ =>
      rw [Translation.instruction, ← ih _ _ h]; split
      · obtain rfl := List.eq_nil_of_length_eq_zero ‹_›; rfl
      · exact congrArg (mean _ _ _ s) ((detector ρ a₀).layer_beside (isOutside_blank _) s layer ψ)
    | measure m q outcomes =>
      rw [Translation.instruction]; split
      · subst m
        have nothing (x) : (oldState s).write outcomes x = oldState s ∧ collapse q x ψ = ψ :=
          ⟨congrArg (State.mk · _) (funext fun _ => extend_outside _ _ (·.elim0)),
            funext fun _ => ite_eq_left (funext (·.elim0))⟩
        simp [nothing, ih _ _ h]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← oldState_write, ← ih _ _ (h.write _ _)]
        exact congrArg (mean (withFlags O F) result (l.flatMap (detector ρ a₀).instruction)
          (s.write (oldWire ∘ outcomes) x)) (collapse_beside (e := oldQubit) (α := blank oldQubit) q x ψ)
    | rename w a b =>
      rw [← ih _ _ h, Translation.instruction, List.singleton_append, mean_rename]
      refine congrArg (mean _ _ _ s) ?_
      show applyRename ((oldState s).wires w) (oldQubit a) (oldQubit b) _ = _
      unfold applyRename; split
      exacts [swap_beside (isOutside_blank _) a b ψ, rfl]
    | restart =>
      have scale (c : ℂ) : withProbes (A := Q × Fin 2) (c • (zeroState : Ket (Bits Q))) = c • zeroState := by
        rw [← beside_zeroState oldQubit]; exact funext fun _ => mul_assoc _ _ _
      rw [← ih _ _ h, scale, mean_smul]
      simp [Translation.instruction, mean_restart, normSq_beside, norm₂_sq]

/-- **A watched run is a program**, which costs little more than the one that it watches. -/
theorem exists_detector (ordinary : I.IsOrdinary) {E : QuantumProgram I In Unit} {r : Resources}
    (hE : E.Within r) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    ∃ D : QuantumProgram (I.flagged 2) In Unit, D.Within r.watched ∧
      ∀ O (F : Fin 2 → I.QuerySet) S x, (∀ k q, S k q ↔ F 0 k q ∨ F 1 k q) →
        (∀ k q, F 0 k q → ¬ F 1 k q) → D.accepts (withFlags O F) x = caught E z O S (F 0) x := by
  obtain ⟨ρ, rfl⟩ := Reflection.exists_z hz
  obtain ⟨a₀⟩ := ordinary.answer
  refine ⟨probedProgram ρ (fun _ => Equiv.refl _) a₀ [(0, true), (1, false)] E
    fun _ => extra (.latch true), probedProgram_within _ _ _ _ hE ordinary (by simp) _,
    fun O F S x union disjoint => ?_⟩
  have run := mean_detector ρ a₀ O F union disjoint E.instructions (.start x) zeroState fun _ => rfl
  rw [oldState_start, withProbes, beside_zeroState] at run
  refine Eq.trans (congrArg (mean _ · _ _ _) (funext fun s => ?_)) run
  simp [result, probedProgram, funext_iff]

end ShannonKEM.KEM.Watching
