import ShannonKEM.Quantum.Simulation.ProductStates
import ShannonKEM.Quantum.Simulation.TranslationCosts
/-!
# Copies of a program in lock step

A program has no jumps. So its copies carry out each instruction at the same time, whatever their inputs,
oracles and outcomes. Together they are one program of the same depth, which makes joint queries. The
copies stay in a product state, so their outputs are independent (`program_prob`).
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.LockStep
open Classical Sum Function Shared.Quantum Instruction
variable {I : QuantumInterface} {ν : ℕ} {In V Q X : Type}

/-- The wires of all copies, and one more for outcomes that are thrown away. -/
abbrev Wires (ν : ℕ) (In V : Type) : Type := Fin ν × In ⊕ Option (Fin ν × V)

/-- The wires, memories and qubits of copy `i`. -/
def place (In V Q : Type) (i : Fin ν) : Placement (In ⊕ V) (Wires ν In V) Q (Fin ν × Q) :=
  ⟨⟨Sum.map (i, ·) fun v => some (i, v), by rintro (_ | _) (_ | _) <;> simp⟩,
    ⟨(i.1 :: ·), fun _ _ h => (List.cons.inj h).2⟩, qubitsOf i⟩

theorem place_wire (i : Fin ν) (a : In ⊕ V) :
    (place In V Q i).wire a = a.map (i, ·) fun v => some (i, v) := rfl

theorem wire_inj {i j : Fin ν} {a b : In ⊕ V} :
    (place In V Q i).wire a = (place In V Q j).wire b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [place_wire]

/-! ## Classical steps -/

/-- A step of copy `i`. -/
def stepOf (Q : Type) (i : Fin ν) :
    Step I.toInterface (In ⊕ V) → Step (interface I ν).toInterface (Wires ν In V) :=
  let p := place In V Q i
  fun
  | .gate op a b c => .gate op (p.wire a) (p.wire b) (p.wire c)
  | .load m address word => .load (p.memory m) (address.map p.wire) (p.wire ∘ word)
  | .store m address word => .store (p.memory m) (address.map p.wire) (word.map p.wire)
  | .ask k query answer => .ask (some (i, k)) (p.wire ∘ query) (answer.trans p.wire)

variable (O : Fin ν → I.Oracles) (step : Step I.toInterface (In ⊕ V)) (s : State (Wires ν In V))

theorem pull_own_step (i : Fin ν) : (place In V Q i).pull ((stepOf Q i step).run (oracles O) s) =
    step.run (O i) ((place In V Q i).pull s) := by
  cases step with
  | gate op a b c => exact (place In V Q i).pull_write s (fun _ : Unit => c) _
  | ask k query answer => exact (place In V Q i).pull_write s answer _
  | load m address word =>
    refine ((place In V Q i).pull_write s word _).trans ?_
    simp only [List.map_map]; rfl
  | store m address word =>
    refine congrArg (State.mk _) (funext fun a => ?_)
    simp [stepOf, Step.run, Placement.pull, update_apply, Prod.ext_iff]

theorem pull_other_step {i j : Fin ν} (other : i ≠ j) :
    (place In V Q j).pull ((stepOf Q i step).run (oracles O) s) = (place In V Q j).pull s := by
  have write {ι : Type} (v : ι → In ⊕ V) (x) :
      (place In V Q j).pull (s.write ((place In V Q i).wire ∘ v) x) = (place In V Q j).pull s :=
    congrArg (State.mk · _) (funext fun _ => extend_outside _ _ fun _ h => other (wire_inj.1 h).1)
  cases step with
  | gate op a b c => exact write (fun _ : Unit => c) _
  | ask k query answer => exact write answer _
  | load m address word => exact write word _
  | store m address word =>
    refine congrArg (State.mk _) (funext fun a => ?_)
    exact update_of_ne (fun h => other (Fin.ext (List.cons.inj (Prod.mk.inj h).1).1.symm)) ..

theorem pull_steps (j : Fin ν) :
    (place In V Q j).pull (((List.finRange ν).map (stepOf Q · step)).foldl (Step.run (oracles O)) s) =
      step.run (O j) ((place In V Q j).pull s) := by
  suffices ∀ l : List (Fin ν), l.Nodup →
      (place In V Q j).pull ((l.map (stepOf Q · step)).foldl (Step.run (oracles O)) s) =
        if j ∈ l then step.run (O j) ((place In V Q j).pull s) else (place In V Q j).pull s by
    rw [this _ (List.nodup_finRange ν), ite_eq_left (List.mem_finRange j)]
  intro l nodup
  induction l generalizing s with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at nodup
    rw [List.map_cons, List.foldl_cons, ih _ nodup.2]
    by_cases same : i = j
    · subst same
      simp [nodup.1, pull_own_step]
    · simp [pull_other_step O step s same, Ne.symm same]

/-! ## Measurements -/

/-- Of several outcomes that go to the same wire, only one is kept. -/
def IsKept (outcomes : X → V) (k : X) : Prop := ∀ (x : Bits X) z, extend outcomes x z (outcomes k) = x k

theorem exists_kept (outcomes : X → V) (k : X) : ∃ k', outcomes k' = outcomes k ∧ IsKept outcomes k' := by
  have used : ∃ k', outcomes k' = outcomes k := ⟨k, rfl⟩
  exact ⟨_, used.choose_spec, fun x z => by rw [used.choose_spec, extend_def, dite_eq_left used]⟩

def outcomeWire (Q : Type) (outcomes : X → In ⊕ V) (p : Fin ν × X) : Wires ν In V :=
  if IsKept outcomes p.2 then (place In V Q p.1).wire (outcomes p.2) else inr none

theorem pull_outcomes {ι : Type} (e : ι ≃ Fin ν × X) (outcomes : X → In ⊕ V) (x : Bits (Fin ν × X)) (i) :
    (place In V Q i).pull (s.write (outcomeWire Q outcomes ∘ e) (x ∘ e)) =
      ((place In V Q i).pull s).write outcomes fun k => x (i, k) := by
  refine congrArg (State.mk · _) (funext fun a => ?_)
  have hits (p) : outcomeWire Q outcomes p = (place In V Q i).wire a ↔
      IsKept outcomes p.2 ∧ p.1 = i ∧ outcomes p.2 = a := by
    unfold outcomeWire
    split_ifs with kept
    · simp [wire_inj, kept]
    · cases a <;> simp [place_wire, kept]
  show extend (outcomeWire Q outcomes ∘ e) (x ∘ e) s.wires ((place In V Q i).wire a) = _
  rw [extend_def]
  split_ifs with used
  · obtain ⟨kept, copy, wire⟩ := (hits _).1 used.choose_spec
    refine Eq.trans ?_ (congrArg (extend outcomes _ _) wire)
    rw [kept]
    exact congrArg x (Prod.ext copy rfl)
  · refine (extend_outside (v := outcomes) _ (s.wires ∘ (place In V Q i).wire) fun k hk => used ?_).symm
    obtain ⟨k', same, kept⟩ := exists_kept outcomes k
    exact ⟨e.symm (i, k'), (hits _).2 (by simp [kept, same, hk])⟩

/-! ## The program -/

/-- One instruction, for all copies. -/
def instruction (ν : ℕ) :
    Instruction I (In ⊕ V) Q → List (Instruction (interface I ν) (Wires ν In V) (Fin ν × Q))
  | .classical step => ((List.finRange ν).map (stepOf Q · step)).map .classical
  | .gates layer disjoint =>
    [.gates ((List.finRange ν).flatMap fun i => (place In V Q i).layer layer) <| List.pairwise_flatMap.2
      ⟨fun _ _ => List.pairwise_map.2 (disjoint.imp fun h a b same => h a b (congrArg Prod.snd same)),
        (List.nodup_finRange ν).imp fun other => List.forall_mem_map.2 fun _ _ =>
          List.forall_mem_map.2 fun _ _ _ _ same => other (congrArg Prod.fst same)⟩]
  | .queries n registers => [.queries n (jointRegisters registers)]
  | .measure n qubits outcomes => [.measure (ν * n) (Prod.map id qubits ∘ finProdFinEquiv.symm)
      (outcomeWire Q outcomes ∘ finProdFinEquiv.symm)]
  | .rename w a b => (List.finRange ν).map fun i => .rename ((place In V Q i).wire w) (i, a) (i, b)
  | .restart => [.restart]

theorem mean_eq_prod [Fintype Q] [DecidableEq Q] (f : Fin ν → State (In ⊕ V) → ℝ)
    (l : List (Instruction I (In ⊕ V) Q)) (ψ : Fin ν → Ket (Bits Q)) :
    mean (oracles O) (fun s => ∏ i, f i ((place In V Q i).pull s)) (l.flatMap (instruction ν))
      s (product ψ) = ∏ i, mean (O i) (f i) l ((place In V Q i).pull s) (ψ i) := by
  induction l generalizing s ψ with
  | nil => simp only [List.flatMap_nil, mean_nil, normSq_product, Finset.prod_mul_distrib]
  | cons first l ih =>
    rw [List.flatMap_cons]
    generalize l.flatMap (instruction ν) = rest, (fun s => ∏ i, f i ((place In V Q i).pull s)) = F at ih
    cases first with
    | classical step =>
      exact (mean_steps ..).trans ((ih ..).trans (Finset.prod_congr rfl fun i _ =>
        congrArg (mean (O i) (f i) l · (ψ i)) (pull_steps O step s i)))
    | gates layer disjoint =>
      refine Eq.trans (congrArg (mean _ F rest s) ?_) (ih s _)
      rw [List.foldl_flatMap]
      exact foldl_product (U := fun i => applyGates ((place In V Q i).pull s).wires layer)
        (U' := fun i => applyGates s.wires ((place In V Q i).layer layer))
        (fun i _ φ outside => (place In V Q i).layer_beside outside s layer φ) ψ
    | queries n registers =>
      exact (congrArg (mean _ F rest s) (applyQueries_product (O · I.hash) registers ψ)).trans (ih s _)
    | measure n qubits outcomes =>
      simp only [instruction, List.singleton_append, mean_measure]
      rw [← sum_prod]
      refine (Fintype.sum_equiv ⟨(· ∘ finProdFinEquiv.symm), (· ∘ finProdFinEquiv),
        fun x => funext fun _ => congrArg x (Equiv.symm_apply_apply ..),
        fun x => funext fun _ => congrArg x (Equiv.apply_symm_apply ..)⟩ _ _ fun x => ?_).symm
      simp only [Equiv.coe_fn_mk, collapse_product, ih, pull_outcomes]
    | rename w a b =>
      have renames (copies : List (Fin ν)) (Ψ) : mean (oracles O) F
          (copies.map (fun i => .rename ((place In V Q i).wire w) (i, a) (i, b)) ++ rest) s Ψ =
          mean (oracles O) F rest s (copies.foldl
            (fun Ψ i => applyRename (s.wires ((place In V Q i).wire w)) (i, a) (i, b) Ψ) Ψ) := by
        induction copies generalizing Ψ with
        | nil => rfl
        | cons i copies ih => exact ih _
      refine (renames _ _).trans (Eq.trans (congrArg (mean _ F rest s) ?_) (ih s _))
      refine foldl_product (U := fun i => applyRename (s.wires ((place In V Q i).wire w)) a b)
        (fun i _ φ outside => ?_) ψ
      unfold applyRename
      split_ifs
      exacts [swap_beside outside a b φ, rfl]
    | restart =>
      simp only [instruction, List.singleton_append, mean_restart]
      rw [← product_zeroState, ih, normSq_product, Finset.prod_mul_distrib]

/-- **`ν` copies of `E` as one program.** -/
def program (ν : ℕ) (E : QuantumProgram I In Unit) :
    QuantumProgram (interface I ν) (Fin ν × In) (Fin ν) where
  Wire := Option (Fin ν × E.Wire)
  Qubit := Fin ν × E.Qubit
  instructions := E.instructions.flatMap (instruction ν)
  output i := (place In E.Wire E.Qubit i).wire (E.output ())

theorem prob_bit (E : QuantumProgram I In Unit) (O x) (b : Bit) :
    E.prob O x (fun _ => b) = if b = 1 then E.accepts O x else 1 - E.accepts O x := by
  have total : ∑ b : Bit, E.prob O x (fun _ => b) = 1 :=
    (Fintype.sum_equiv (Equiv.funUnique Unit Bit).symm _ _ fun _ => rfl).trans (E.sum_prob O x)
  rw [show (Finset.univ : Finset Bit) = {0, 1} from rfl, Finset.sum_pair zero_ne_one] at total
  split_ifs with h
  · rw [h]; rfl
  · rw [(by decide : ∀ b : Bit, b ≠ 1 → b = 0) b h]
    exact eq_sub_of_add_eq total

/-- **The copies are independent.** -/
theorem program_prob (E : QuantumProgram I In Unit) (x : Bits (Fin ν × In)) (y : Bits (Fin ν)) :
    (program ν E).prob (oracles O) x y = ∏ i, E.prob (O i) (fun a => x (i, a)) fun _ => y i := by
  have start (i) : (place In E.Wire E.Qubit i).pull (.start x) = .start fun a => x (i, a) :=
    congrArg (State.mk · _) (funext fun a => by cases a <;> rfl)
  have same := mean_eq_prod O (.start x) (fun i s => if s.wires ∘ E.output = fun _ => y i then 1 else 0)
    E.instructions fun _ => zeroState
  simp only [start, product_zeroState] at same
  refine Eq.trans (congrArg (mean _ · _ _ _) (funext fun s => ?_)) (same.trans ?_)
  · split_ifs with all
    · exact (Finset.prod_eq_one fun i _ => ite_eq_left (funext fun _ => congrFun all i)).symm
    · obtain ⟨i, hi⟩ := ne_iff.1 all
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun h => hi (congrFun h ()))).symm
  · exact Finset.prod_congr rfl fun i _ => congrArg (mean _ · _ _ _) (funext fun _ => by congr)

/-! ## Costs -/

theorem instruction_costs (positive : 0 < ν) (i : Instruction I (In ⊕ V) Q) :
    let total (w : Instruction (interface I ν) _ _ → ℕ) := ((instruction ν i).map w).sum
    (total classicalCost ≤ ν * i.classicalCost ∧ total askedCost ≤ ν * i.askedCost ∧
      total plainGates ≤ ν * i.plainGates) ∧ total queryCount ≤ i.queryCount ∧ total layers ≤ i.layers ∧
      total plainLayers ≤ i.plainGates := by
  have constant {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
    induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]
  have empty (n : ℕ) : 1 ≤ n ∨ ν * n ≤ n := by cases n <;> simp
  rcases i with (_ | _ | _ | _) | ⟨layer, _⟩ | ⟨n, _⟩ | ⟨n, _, _⟩ | _ | _ <;>
    simp [instruction, stepOf, classicalCost, askedCost, plainGates, queryCount, layers, plainLayers,
      Step.cost, Function.comp_def, constant, Placement.layer, List.flatMap_def]
  exacts [empty _, Nat.le_mul_of_pos_left n positive, empty _, positive]

theorem coherent {i : Instruction I (In ⊕ V) Q} (other : i ≠ .restart) : .restart ∉ instruction ν i := by
  intro h
  cases i with
  | restart => exact other rfl
  | classical | rename => obtain ⟨_, -, ⟨⟩⟩ := List.mem_map.1 h
  | _ => cases List.mem_singleton.1 h

/-- The copies multiply the steps and the gates, but not the depth or the number of (joint) queries. -/
theorem program_within (positive : 0 < ν) {E : QuantumProgram I In Unit} {r : Resources} (h : E.Within r) :
    (program ν E).Within ⟨ν * r.steps, ν * r.asked, ν * r.plainGates, r.queries, r.depth⟩ ∧
      (((program ν E).instructions.map plainLayers).sum : ℕ) ≤ r.plainGates := by
  have each := instruction_costs (I := I) (In := In) (V := E.Wire) (Q := E.Qubit) positive
  have same {w w'} {b : ℝ} (le : ∀ i, ((instruction ν i).map w').sum ≤ w i)
      (bound : ((E.instructions.map w).sum : ℕ) ≤ b) : (((program ν E).instructions.map w').sum : ℕ) ≤ b :=
    (Nat.cast_le.2 (sum_flatMap_le (w := w) fun i _ => le i)).trans bound
  have times {w} {b : ℝ} (bound : ((E.instructions.map w).sum : ℕ) ≤ b) :
      ((E.instructions.map fun i => ν * w i).sum : ℕ) ≤ ν * b := by
    rw [List.sum_map_mul_left, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg ν)
  have depth : 1 * (program ν E).depth ≤ 1 * E.depth :=
    longestPhase_flatMap_le rfl (fun i _ other => ⟨coherent other,
      Nat.mul_le_mul_left 1 (each i).2.2.1⟩) le_rfl
  exact ⟨⟨same (each · |>.1.1) (times h.steps), same (each · |>.1.2.1) (times h.asked),
    same (each · |>.1.2.2) (times h.plainGates), same (each · |>.2.1) h.queries,
    (Nat.cast_le.2 (by omega)).trans h.depth⟩, same (each · |>.2.2.2) h.plainGates⟩

end ShannonKEM.KEM.Simulation.LockStep
