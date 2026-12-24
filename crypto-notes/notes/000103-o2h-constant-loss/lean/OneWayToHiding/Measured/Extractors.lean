import OneWayToHiding.Statements
import OneWayToHiding.Circuits.Ancillas
import OneWayToHiding.Measured.Bounds

/-! # The measured run and the guessing extractor, as programs -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q W : Type}

/-! ## The measured run -/

/-- Run `C`. Before each query, test its input into the ancilla `t` and stop if it lies in `S`, with that input as the output if
`report` is set. -/
def watch (report : Bool) (t : W) : Circuit a b Q → Program a b (Q ⊕ W)
  | [] => []
  | .query w :: C =>
    .test (testWires w t) :: (if report then .outputIf (.inr t) (inputRegister w) else .giveUpIf (.inr t)) ::
      .hers (.query w) :: watch report t C
  | o :: C => .hers o :: watch report t C

theorem cost_watch (report : Bool) (t : W) (p : Prices) (C : Circuit a b Q) :
    (watch report t C).cost p = C.cost p + C.queries * (p.test + 1) := by
  induction C with
  | nil => simp [watch]
  | cons o C ih => cases o <;> cases report <;> simp [watch, ih, Instruction.cost, Operation.queries] <;> ring

theorem accessesOf_watch (report : Bool) (t : W) (C : Circuit a b Q) : (watch report t C).AccessesOf Embedding.inl C := by
  induction C with
  | nil => simp [watch, Program.AccessesOf]
  | cons o C ih =>
    intro m' hm
    have : .apply (.access m') = Instruction.hers o ∨ .apply (.access m') ∈ watch report t C := by
      cases o <;> cases report <;> simpa [watch] using hm
    rcases this with h | h
    · obtain ⟨m, rfl, e⟩ := Instruction.access_eq_hers h
      exact ⟨m, .head _, e⟩
    · exact (ih.mono fun _ => .tail _) m' h

variable [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W] (O side : Oracle a b) (S : Set (Bits a))

theorem watch_withAncilla (report : Bool) {t : W} {c : W → Bool} (clear : c t = false) (C : Circuit a b Q)
    (ψ : Ket (Q → Bool)) :
    (watch report t C).op O side S *ᵥ withAncilla ψ c = withAncilla (C.watched O side S *ᵥ ψ) c ∧
    ∀ goal, S ⊆ goal →
      (watch report t C).outputs O side S goal (withAncilla ψ c) = if report then C.caught O side S ψ else 0 := by
  induction C generalizing ψ with
  | nil => simp [watch, Circuit.watched]
  | cons o C ih =>
    cases o with
    | query w =>
      simp only [watch, Program.op_cons, Program.outputs_cons, ← mulVec_mulVec, test_withAncilla, Circuit.watched,
        Circuit.caught_cons, one_sub_proj, Operation.Crucial]
      have stop : (if report then .outputIf (.inr t) (inputRegister w) else .giveUpIf (.inr t) :
            Instruction a b (Q ⊕ W)).op O side S =
          proj fun z => z (.inr t) = false := by cases report <;> rfl
      rw [stop, mulVec_add, measure_withAncilla, measure_withAncilla]
      simp only [clear, update_self, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, add_zero, hers_withAncilla]
      refine ⟨(ih _).1, fun goal sub => ?_⟩
      rw [(ih _).2 goal sub]
      cases report
      · simp [Instruction.outputs]
      · simp only [ite_true, Instruction.outputs, zero_add, add_left_inj]
        have none : proj (fun z => Sum.elim z c (.inr t) = true ∧ Sum.elim z c ∘ inputRegister w ∈ goal) = 0 := by
          simp [proj, clear]
        rw [outcomeProb_eq_normSq, mulVec_add, proj_withAncilla, proj_withAncilla, none, zero_mulVec, withAncilla_zero, zero_add,
          normSq_withAncilla, mulVec_mulVec, proj_mul_proj, ← outcomeProb_eq_normSq]
        exact outcomeProb_congr ψ fun z _ => ⟨And.right, fun h => ⟨⟨by simp, sub h⟩, h⟩⟩
    | _ =>
      simp only [watch, Program.op_cons, Program.outputs_cons, ← mulVec_mulVec, hers_withAncilla, Circuit.watched,
        Circuit.caught_cons, Operation.Crucial, show proj (fun _ : Q → Bool => False) = 0 by simp [proj], sub_zero, one_mulVec,
        Instruction.outputs, outcomeProb_false, zero_add]
      exact ih _

/-- The measured run of Definition 12.1. -/
def measuredExtractor (A : Attacker a b) : Extractor A := ⟨Unit, .pure (watch true () A.thereAndBack)⟩

theorem outputs_measuredExtractor {A : Attacker a b} (e : Environment A) {goal : Set (Bits a)} (sub : e.S ⊆ goal) :
    (measuredExtractor A).outputs e goal = A.thereAndBack.caught e.O e.side e.S e.start :=
  (watch_withAncilla e.O e.side e.S true (t := ()) (c := fun _ => false) rfl _ _).2 goal sub

theorem measured_run : MeasuredRun := by
  refine fun a b A d depth => ⟨measuredExtractor A, fun p P hP => ?cost, fun μ p h => ?falseAlarms, fun μ => ?loss⟩
  case cost =>
    obtain rfl := Finset.mem_singleton.1 (Law.support_pure (watch true () A.thereAndBack) ▸ hP)
    refine ⟨?_, ((accessesOf_watch _ _ _).mono A.access_mem_thereAndBack).memory_le⟩
    have : (watch true () A.thereAndBack).cost p ≤ 2 * A.run p 1 := by
      rw [cost_watch, A.cost_thereAndBack, A.queries_thereAndBack, Attacker.run]; nlinarith [Nat.zero_le A.circuit.queries]
    exact_mod_cast this
  case falseAlarms => exact (μ.ex_congr fun s => outputs_measuredExtractor _ (Set.subset_univ _)).trans_le h.caught_le
  case loss =>
    rw [Extractor.finds, ← Law.ex_const_mul]
    exact μ.ex_mono fun s => outputs_measuredExtractor s.toEnvironment subset_rfl ▸ s.gap_le_caught depth

/-! ## Without a test -/

theorem advantage_le_weight {A : Attacker a b} {d : ℕ} (depth : A.circuit.HasQueryDepth d) (μ : Law (Setting A)) :
    advantage μ ≤ 4 * d * μ.ex fun s => A.thereAndBack.weight s.O s.side s.S s.start := by
  rw [← Law.ex_const_mul]; exact μ.ex_mono fun s => s.gap_le_weight depth

theorem unpredictable_set : UnpredictableSet := fun a b A d depth μ p h =>
  calc advantage μ ≤ 4 * d * μ.ex fun s => A.thereAndBack.weight s.O s.side s.S s.start := advantage_le_weight depth μ
    _ ≤ 4 * d * (A.thereAndBack.queries * p) := mul_le_mul_of_nonneg_left (h.weight_le _) (by positivity)
    _ = 8 * d * A.circuit.queries * p := by rw [A.queries_thereAndBack]; push_cast; ring

/-- Run `C` up to its query number `j`, and output the input of that query (Definition 12.4). -/
def guess : Circuit a b Q → ℕ → Program a b (Q ⊕ Unit)
  | [], _ => []
  | .query w :: _, 0 => [.gate (basisMap (flipIf (.inr ()) fun _ => true)), .outputIf (.inr ()) (inputRegister w)]
  | .query w :: C, j + 1 => .hers (.query w) :: guess C j
  | o :: C, j => .hers o :: guess C j

theorem cost_guess (p : Prices) (C : Circuit a b Q) (j : ℕ) : (guess C j).cost p ≤ C.cost p + 2 := by
  fun_induction guess C j
  case case2 => exact Nat.le_add_left 2 _
  all_goals simp [Instruction.cost] <;> omega

theorem test_not_mem_guess (C : Circuit a b Q) (j : ℕ) (w) : .test w ∉ guess C j := by
  fun_induction guess C j <;> simp_all

theorem accessesOf_guess (C : Circuit a b Q) (j : ℕ) : (guess C j).AccessesOf Embedding.inl C := by
  have cons (o : Operation a b Q) {C} {P : Program a b (Q ⊕ Unit)} (h : P.AccessesOf Embedding.inl C) :
      Program.AccessesOf (.hers o :: P) Embedding.inl (o :: C) := fun m' hm => by
    rcases List.mem_cons.1 hm with e | hm
    · obtain ⟨m, rfl, mapped⟩ := Instruction.access_eq_hers e
      exact ⟨m, .head _, mapped⟩
    · exact (h.mono fun _ => .tail _) m' hm
  fun_induction guess C j
  case case1 | case2 => simp [Program.AccessesOf]
  case case3 ih | case4 ih => exact cons _ ih

theorem sum_outputs_guess (C : Circuit a b Q) (ψ : Ket (Q → Bool)) :
    ∑ j ∈ Finset.range C.queries, (guess C j).outputs O side S S (withAncilla ψ fun _ => false) = C.weight O side S ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons o C ih =>
    cases o with
    | query w =>
      rw [Circuit.queries_cons, Operation.queries, add_comm, Finset.sum_range_succ', add_comm, Circuit.weight, ← ih]
      congr 1
      · have raise := isGate_flipIf (t := (.inr () : Q ⊕ Unit)) (f := fun _ => true) [] (by simp) (by simp) (by simp)
        simp only [guess, Program.outputs_cons, raise.op_gate, flipIf_withAncilla ψ _ () (f := fun _ => true) fun _ _ => rfl]
        simp only [Instruction.outputs, proj, not_true, ite_true, ite_false, diagonal_zero, diagonal_one, zero_mulVec, one_mulVec,
          withAncilla_zero, zero_add, Program.outputs_nil, add_zero, outcomeProb_withAncilla]
        exact outcomeProb_congr ψ fun z _ => and_iff_right rfl
      · simp only [guess, Program.outputs_cons, hers_withAncilla, Instruction.outputs, zero_add]
    | _ =>
      simp only [guess, Program.outputs_cons, hers_withAncilla, Instruction.outputs, zero_add, Circuit.queries_cons,
        Operation.queries, ih, Circuit.weight, Operation.Crucial, outcomeProb_false]

theorem without_test : WithoutTest := by
  intro a b A d depth
  obtain ⟨choice, uniform⟩ : ∃ choice : Law ℕ,
      ∀ f, ∑ j ∈ Finset.range A.thereAndBack.queries, f j = A.thereAndBack.queries * choice.ex f := by
    rcases A.thereAndBack.queries with _ | k
    · exact ⟨.pure 0, by simp⟩
    · exact ⟨unifOn (.range (k + 1)) (by simp), fun f => by rw [ex_unifOn, Finset.card_range]; field_simp⟩
  refine ⟨⟨Unit, choice.map (guess A.thereAndBack)⟩, fun p P hP => ?cost, fun P hP => ?noTest, fun μ => ?loss⟩
  case cost =>
    obtain ⟨j, -, rfl⟩ := Law.mem_support_map.1 hP
    refine ⟨?_, ((accessesOf_guess _ _).mono A.access_mem_thereAndBack).memory_le⟩
    have : (guess A.thereAndBack j).cost p ≤ 2 * A.run p 0 :=
      (cost_guess ..).trans (by rw [A.cost_thereAndBack, Attacker.run]; omega)
    exact_mod_cast this
  case noTest =>
    obtain ⟨j, -, rfl⟩ := Law.mem_support_map.1 hP
    exact test_not_mem_guess _ j
  case loss =>
    refine (advantage_le_weight depth μ).trans_eq ?_
    simp only [← sum_outputs_guess, uniform, Law.ex_const_mul]
    rw [← mul_assoc, A.queries_thereAndBack]
    congr 1; push_cast; ring

end OneWayToHiding
