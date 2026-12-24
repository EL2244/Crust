import Shared.Quantum.Programs.Program

/-! # Writing a program and its proof together

To show `∃ p, p.cost ≤ c ∧ ∀ …, p.Sends H ε P Q`, begin with `apply Program.exists_of`, introduce the variables, and list the
steps:

    steps [h₁, h₂, h₃]

Each `hᵢ` is a fact `pᵢ.Sends H εᵢ A B`. The tactic looks for the conjuncts of `A` among the registers at hand, applies `pᵢ` to
them, and in the end keeps the conjuncts of `Q`. It leaves the goal `ε₁ + ε₂ + ε₃ ≤ ε`. After that, `count_gates` adds up the
costs. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
variable {α β γ δ ρ σ : Type} {_ : Register α} {_ : Register β} {_ : Register γ} {_ : Register δ} {_ : Register ρ}
  {_ : Register σ}

/-- A way to regroup the register `α` into the two parts `β` and `ρ`. -/
structure Split (α β ρ : Type) [Register α] [Register β] [Register ρ] : Type where
  equiv : α ≃ β × ρ
  isWiring : IsWiring equiv

namespace Split

/-- The regrouping turns `P` into `A ⊠ F`. -/
def Takes (w : Split α β ρ) (P : Assertion α) (A : Assertion β) (F : Assertion ρ) : Prop :=
  ∀ x y, A.op (w.equiv x).1 (w.equiv y).1 * F.op (w.equiv x).2 (w.equiv y).2 = P.op x y

def whole : Split α α Unit := ⟨_, .withUnit⟩
def first : Split (α × β) α β := ⟨_, .refl⟩
def second : Split (α × β) β α := ⟨_, .comm⟩
def inFirst (w : Split α β ρ) : Split (α × γ) β (ρ × γ) := ⟨_, (w.isWiring.prod .refl).trans .assoc⟩
def inSecond (w : Split α β ρ) : Split (γ × α) β (ρ × γ) := ⟨_, IsWiring.comm.trans ((w.isWiring.prod .refl).trans .assoc)⟩
def pair (w : Split α β ρ) (w' : Split ρ γ σ) : Split α (β × γ) σ :=
  ⟨_, w.isWiring.trans ((IsWiring.refl.prod w'.isWiring).trans IsWiring.assoc.symm)⟩

variable {P : Assertion α} {A : Assertion β} {B : Assertion γ} {F : Assertion ρ} {F' : Assertion σ} {w : Split α β ρ}

theorem takes_whole : whole.Takes P P anything := fun _ _ => by simp [whole, anything]
theorem takes_first : first.Takes (P ⊠ A) P A := fun _ _ => rfl
theorem takes_second : second.Takes (P ⊠ A) A P := fun _ _ => mul_comm _ _

theorem Takes.inFirst (h : w.Takes P A F) : w.inFirst.Takes (P ⊠ B) A (F ⊠ B) :=
  fun x y => (mul_assoc _ _ _).symm.trans (congrArg (· * B.op x.2 y.2) (h x.1 y.1))

theorem Takes.inSecond (h : w.Takes P A F) : w.inSecond.Takes (B ⊠ P) A (F ⊠ B) :=
  fun x y => (h.inFirst (B := B) x.swap y.swap).trans (mul_comm _ _)

theorem Takes.pair {w' : Split ρ γ σ} (h : w.Takes P A F) (h' : w'.Takes F B F') : (w.pair w').Takes P (A ⊠ B) F' :=
  fun x y => by rw [← h, ← h']; exact mul_assoc _ _ _

end Split

namespace Program
variable [Model] {H : Oracle} {ε ε' : ℝ} {P : Assertion α} {A : Assertion β} {B : Assertion γ} {Q : Assertion δ}
  {F : Assertion ρ} {w : Split α β ρ} {p : Program β γ} {q : Program (γ × ρ) δ}

/-- Applies `p` to some of the registers, and goes on with `q`. -/
def step (w : Split α β ρ) (p : Program β γ) (q : Program (γ × ρ) δ) : Program α δ :=
  ((wire w.isWiring).andThen (p.frame ρ)).andThen q

/-- Keeps some of the registers. -/
def keep (w : Split α β ρ) : Program α β := (wire w.isWiring).andThen fst

theorem Sends.step (h : p.Sends H ε A B) (takes : w.Takes P A F) (rest : q.Sends H ε' (B ⊠ F) Q) :
    (step w p q).Sends H (ε + ε') P Q :=
  (((sends_wire w.isWiring (Q := A ⊠ F) takes).andThen (h.frame F)).andThen rest).weaken (by simp)

theorem Sends.keep (takes : w.Takes P A F) : (keep w).Sends H 0 P A :=
  ((sends_wire w.isWiring (Q := A ⊠ F) takes).andThen (sends_fst A F)).weaken (by simp)

@[simp] theorem cost_step : (step w p q).cost = p.cost + q.cost := by simp [step]
@[simp] theorem cost_keep : (keep w).cost = 0 := by simp [keep]

theorem exists_of {c : ℝ} {spec : Program β γ → Prop} (correct : spec p) (gates : p.cost ≤ c) :
    ∃ p : Program β γ, p.cost ≤ c ∧ spec p := ⟨p, gates, correct⟩

end Program

/-- Finds the conjuncts of one assertion among those of another. -/
scoped syntax "find_registers" : tactic
macro_rules | `(tactic| find_registers) => `(tactic| with_reducible first
  | apply Split.takes_first | apply Split.takes_second | apply Split.takes_whole
  | (apply Split.Takes.pair; find_registers; find_registers)
  | (apply Split.Takes.inFirst; find_registers) | (apply Split.Takes.inSecond; find_registers))

/-- Applies the listed steps in order, and keeps what the goal asks for. -/
scoped syntax "run_steps" "[" term,* "]" : tactic
macro_rules
  | `(tactic| run_steps []) => `(tactic| (apply Program.Sends.keep; find_registers))
  | `(tactic| run_steps [$h]) => `(tactic| (apply Program.Sends.step $h; find_registers; run_steps []))
  | `(tactic| run_steps [$h, $hs,*]) => `(tactic| (apply Program.Sends.step $h; find_registers; run_steps [$hs,*]))

/-- Applies the listed steps in order, and leaves the sum of their errors to be bounded. -/
scoped macro "steps" "[" hs:term,* "]" : tactic => `(tactic| (apply Program.Sends.weaken; run_steps [$hs,*]))

/-- Writes the cost of a program as the sum of the costs of its steps. -/
scoped macro "count_gates" : tactic => `(tactic| simp only [Program.cost_step, Program.cost_keep, Program.of, Program.withOutput,
  Program.cost_wire, Program.cost_andThen, Program.cost_frame, Program.cost_fst])

end Shared.Quantum
