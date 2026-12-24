import EarlyWarning.Statements.Sanity
import EarlyWarning.Programs.Runs

/-! # A program depends only on the input words that it names -/

noncomputable section
namespace EarlyWarning

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {In V : Type}

def Instruction.operands : Instruction ops I In V → List (Operand In V)
  | .mulAdd _ a b c _ => [a, b, c]
  | .op _ a b _ => [a, b]
  | .draw .. => []
  | .store _ address entry => address ++ entry
  | .load _ address _ => address
  | .ask _ query _ => listed query

mutual
def programOperands : List (Command ops I In V) → List (Operand In V)
  | [] => []
  | c :: rest => c.operands ++ programOperands rest

def Command.operands : Command ops I In V → List (Operand In V)
  | .instruction i => i.operands
  | .ifThenElse c yes no => c :: (programOperands yes ++ programOperands no)
  | .whileDo c body => c :: programOperands body
end

attribute [local simp] programOperands Command.operands

@[simp] theorem programOperands_append (a b : List (Command ops I In V)) :
    programOperands (a ++ b) = programOperands a ++ programOperands b := by
  induction a <;> simp [*]

theorem length_programOperands_le (a : List (Command ops I In V)) : (programOperands a).length ≤ 3 * programLength a := by
  refine Command.rec_1 (motive_1 := fun c => c.operands.length ≤ 3 * c.length)
    (motive_2 := fun a => (programOperands a).length ≤ 3 * programLength a) (fun i => ?_) ?_ ?_ ?_ ?_ a
  · cases i <;> simp [Instruction.operands, Instruction.steps, size] <;> omega
  all_goals intros; simp <;> omega

variable {O : I.Oracles} {x y : In → ℕ}

theorem Instruction.run_congr {i : Instruction ops I In V} {s : State V} (h : ∀ a ∈ i.operands, a.value x s = a.value y s) :
    i.run O x s = i.run O y s := by
  cases i with
  | mulAdd | op | draw => simp_all [operands, run]
  | store _ address entry =>
    rw [run, run, List.map_congr_left fun a ha => h a (List.mem_append_left entry ha),
      List.map_congr_left fun a ha => h a (List.mem_append_right address ha)]
  | load _ address => rw [run, run, List.map_congr_left (l := address) h]
  | ask _ query =>
    have := List.map_congr_left (l := listed query) h
    rw [map_listed, map_listed] at this
    rw [run, run, listed_injective this]

theorem Runs.congr_input {a : List (Command ops I In V)} {s T μ} (h : Runs O x a s T μ)
    (same : ∀ b ∈ programOperands a, ∀ s, b.value x s = b.value y s) : Runs O y a s T μ := by
  induction h with
  | halt => exact .halt
  | instruction _ ih =>
    rw [Instruction.run_congr (y := y) fun b hb => same b (by simp [hb]) _] at ih ⊢
    exact .instruction fun s' hs' => ih s' hs' fun b hb => same b (by simp [hb])
  | ifThenElse _ ih | whileDo _ ih =>
    constructor
    rw [← same _ (by simp)]
    exact ih fun b hb => same b (by split_ifs at hb <;> simp at hb ⊢ <;> tauto)

theorem programs_read_few_words : ProgramsReadFewWords := by
  classical
  rintro ops α β _ _ A T ⟨V, program, output, steps, cost, runs⟩
  let named : List (Words.Place α) := (programOperands program ++ listed output).filterMap fun | .input p => some p | _ => none
  refine ⟨named.toFinset, le_trans ?_ (mul_le_mul_of_nonneg_left cost zero_le_three), fun x y agree => ?_⟩
  · have few := named.toFinset_card_le.trans (List.length_filterMap_le _ _)
    have := length_programOperands_le program
    rw [List.length_append, length_listed, ← size] at few
    exact_mod_cast few.trans (by omega)
  have same (b) (hb : b ∈ programOperands program ++ listed output) (s) : b.value (Words.write x) s = b.value (Words.write y) s := by
    cases b
    exacts [rfl, agree _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hb, rfl⟩)), rfl]
  obtain ⟨μ, run, law⟩ := runs nofun x
  obtain ⟨ν, run', law'⟩ := runs nofun y
  obtain rfl := (run.congr_input fun b hb => same b (List.mem_append_left _ hb)).unique run'
  refine (law.trans (Law.map_congr _ fun s => congrArg _ (listed_injective ?_))).trans law'.symm
  simpa only [map_listed] using List.map_congr_left fun b hb => same b (List.mem_append_right _ hb) s

end EarlyWarning
