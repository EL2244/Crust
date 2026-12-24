import EKEM.ChosenCiphertexts.Trees.Process
import Shared.Quantum.Circuits.Basic

/-! # The tree of a program -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

variable {ι State : Type} [Fintype ι] [DecidableEq ι]

/-- The query `|x, y⟩ ↦ |x, y ⊕ H x⟩` on the given wires. -/
def Superposed.ofWires {a b : ℕ} (wires : Fin a ⊕ Fin b ↪ ι) : Superposed (ι → Bool) where
  question z := .ofFn fun i => z (wires (.inl i))
  op H := onWires wires (xorOracle fun x j => H (.ofFn x) j)
  isometry H := (IsIsometry.onWires (isIsometry_basisMap (Function.Involutive.injective fun z => by
    funext i; cases i <;> simp)) wires).normSq_mulVec
  reads H H' ψ same := by
    funext y
    simp only [xorOracle, onWires_basisMap]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : ψ z = 0
    · simp [h]
    · simp only [basisMap, of_apply, Function.comp_def, same z h]

namespace Process

def unitary (V : Op ι) (h : IsUnitary V) (next : Process ι) : Process ι :=
  branch (fun b => if b then V else 0) (fun ψ => by simp [h.normSq_mulVec]) fun b => if b then next else halt false

theorem normSq_half (ψ : Ket ι) : normSq ((((√2)⁻¹ : ℝ) : ℂ) • ψ) = normSq ψ / 2 := by
  rw [normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt two_pos.le, inv_mul_eq_div]

def coin (next : Bool → Process ι) : Process ι :=
  branch (fun _ => (((√2)⁻¹ : ℝ) : ℂ) • 1) (fun ψ => by
    simp only [smul_mulVec, one_mulVec, normSq_half, Fintype.sum_bool, add_halves]) next

def measure (f : ι → Bool) (next : Bool → Process ι) : Process ι :=
  branch (fun b => proj (f · = b)) (fun ψ => by simp only [← outcomeProb_eq_normSq, sum_outcomeProb]) next

/-- The probability of the output 1 against a game that makes its random choices as it goes. -/
def plays (H : Hash) (game : Game Query State) : Process ι → State → Ket ι → ℝ
  | halt b, _, ψ => if b then normSq ψ else 0
  | branch K _ next, s, ψ => ∑ b, plays H game (next b) s (K b *ᵥ ψ)
  | ask none x next, s, ψ => plays H game (next (H x)) s ψ
  | ask (some kind) x next, s, ψ => (game kind x s).ex fun r => r.elim 0 fun r => plays H game (next (padded r.1)) r.2 ψ
  | superposed q next, s, ψ => plays H game next s (q.op H *ᵥ ψ)

theorem plays_half (H : Hash) (game : Game Query State) (P : Process ι) (s : State) (ψ : Ket ι) :
    P.plays H game s ((((√2)⁻¹ : ℝ) : ℂ) • ψ) = P.plays H game s ψ / 2 := by
  induction P generalizing s ψ with
  | halt b => cases b <;> simp only [plays, normSq_half] <;> simp
  | branch K _ next ih => simp only [plays, mulVec_smul, ih, Finset.sum_div]
  | ask kind x next ih =>
    cases kind <;> simp only [plays, ih, ← Law.ex_div_const]
    exact Law.ex_congr _ fun r => by cases r <;> simp
  | superposed q next ih => simp only [plays, mulVec_smul, ih]

theorem weight_half (W : World) (Z Y : Marks) (P : Process ι) (s : Record) (ψ : Ket ι) :
    P.weight W Z Y s ((((√2)⁻¹ : ℝ) : ℂ) • ψ) = P.weight W Z Y s ψ / 2 := by
  induction P generalizing s ψ with
  | halt b => simp [weight]
  | branch K _ next ih => simp only [weight, mulVec_smul, ih, Finset.sum_div]
  | ask kind x next ih =>
    simp only [weight, ih, normSq_half, add_div]
    cases W.pass Z s kind x <;> split_ifs <;> simp
  | superposed q next ih => simp only [weight, outcomeProb_eq_normSq, mulVec_smul, ih, normSq_half, add_div]

end Process

namespace Program
variable (A : Program Query) (input : ℕ → Bool)

/-- The tree of the next `t` instructions. -/
def unfold : (t : ℕ) → Option A.Line → Memory A.Array → Process (A.Qubit → Bool)
  | _, none, M => .halt (M (A.output, 0))
  | 0, some _, _ => .halt false
  | t + 1, some l, M =>
    let go (outcome : ℕ → Bool) := unfold t (A.after l M) ((A.instr l).effect input outcome M)
    match A.instr l with
    | .coin _ => .coin fun b => go (padded [b])
    | .gate g => .unitary g.op ((selfInverse_of_mem_toffoliHadamard g.mem).1.onWires _) (go (padded []))
    | .measure q _ => .measure (· q) fun b => go (padded [b])
    | .hash question _ => .ask none (question.read M) go
    | .superposedHash _ _ wires => .superposed (.ofWires wires) (go (padded []))
    | .ask kind question _ => .ask (some kind) (question.read M) go
    | _ => go (padded [])

theorem probFrom_eq_plays (H : Hash) (game : Game Query State) (t l M s ψ) :
    A.probFrom H game input (· 0 = true) t l M s ψ = (A.unfold input t l M).plays H game s ψ := by
  induction t generalizing l M s ψ with
  | zero => cases l <;> simp [probFrom, unfold, Process.plays]
  | succ t ih =>
    obtain _ | l := l
    · simp [probFrom, unfold, Process.plays]
    simp only [probFrom, unfold, ih]
    cases A.instr l <;> simp only [Process.plays, Process.coin, Process.measure, Superposed.ofWires, smul_mulVec,
      one_mulVec, Process.plays_half, Finset.sum_div]
    simp [Process.unitary, Process.plays]

theorem caughtFrom_eq_weight (W : World) (Z Y : Marks) (t l M s ψ) :
    A.caughtFrom W Z Y input t l M s ψ = (A.unfold input t l M).weight W Z Y s ψ := by
  induction t generalizing l M s ψ with
  | zero => cases l <;> rfl
  | succ t ih =>
    obtain _ | l := l
    · rfl
    simp only [caughtFrom, unfold, ih]
    cases A.instr l <;> simp only [Process.weight, Process.coin, Process.measure, Superposed.ofWires, smul_mulVec,
      one_mulVec, Process.weight_half, Finset.sum_div, Superposed.pass, mulVec_mulVec, outcomeProb_eq_normSq]
    · simp [Process.unitary, Process.weight]
    all_goals rw [World.pass]; split_ifs <;> rfl

variable {A input} {price : Operation → ℕ} {l : Option A.Line} {M : Memory A.Array} {T : ℕ}

theorem HaltsWithin.asks {c : ℕ} (h : A.HaltsWithin price input l M T) (elementary : price .elementary = 0)
    (plain : ∀ a b, price (.query false a b) = c) (superposed : ∀ a b, price (.query true a b) = 1) (t : ℕ) :
    (A.unfold input t l M).Asks c T := by
  induction h generalizing t with
  | halt => cases t <;> trivial
  | @step l M T _ ih =>
    obtain _ | t := t
    · trivial
    simp only [unfold]
    revert ih
    cases A.instr l <;> intro ih <;>
      simp [Instr.operation, Process.Asks, Process.coin, Process.measure, Process.unitary, elementary, plain,
        superposed, ih]

theorem HaltsWithin.unfold_add (h : A.HaltsWithin (fun _ => 1) input l M T) (t : ℕ) :
    A.unfold input (t + T) l M = A.unfold input T l M := by
  induction h with
  | halt => simp only [unfold]
  | @step l M T _ ih => simp only [Nat.add_comm 1 T, ← Nat.add_assoc, unfold, ih]

end Program

end EKEM
