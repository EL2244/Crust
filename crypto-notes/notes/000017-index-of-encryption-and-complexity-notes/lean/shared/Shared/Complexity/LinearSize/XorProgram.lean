import Shared.Complexity.PolyTime.Circuit.Sized

/-!
# Linear maps computed in place, and the transposition principle

An instruction adds one bit of a string to another. A list of instructions computes a linear map with one gate for each.
Running the list backwards, with source and target exchanged, computes the transposed map at the same cost.
-/

noncomputable section
namespace Complexity

/-- The instruction `(s, t)` adds the bit at `s` to the bit at `t`. -/
abbrev XorProgram (ι : Type) : Type := List (ι × ι)

namespace XorProgram
section
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

def step (x : ι → F2) (op : ι × ι) : ι → F2 := fun j => x j + if op.2 = j then x op.1 else 0

def run (p : XorProgram ι) (x : ι → F2) : ι → F2 := p.foldl step x

def transpose (p : XorProgram ι) : XorProgram ι := p.reverse.map fun op => (op.2, op.1)

@[simp] theorem run_nil (x : ι → F2) : run [] x = x := rfl

@[simp] theorem run_cons (op : ι × ι) (p : XorProgram ι) (x : ι → F2) : run (op :: p) x = run p (step x op) := rfl

@[simp] theorem run_append (p q : XorProgram ι) (x : ι → F2) : run (p ++ q) x = run q (run p x) := List.foldl_append

theorem step_dotProduct [Fintype ι] (op : ι × ι) (x y : ι → F2) : step x op ⬝ᵥ y = x ⬝ᵥ step y (op.2, op.1) := by
  simp [step, dotProduct, add_mul, mul_add, Finset.sum_add_distrib]

/-- **The transposition principle.** -/
theorem run_dotProduct [Fintype ι] (p : XorProgram ι) (x y : ι → F2) : run p x ⬝ᵥ y = x ⬝ᵥ run (transpose p) y := by
  induction p generalizing x with
  | nil => rfl
  | cons op p ih =>
    rw [run_cons, ih, step_dotProduct]
    simp [transpose]

/-- Renaming the places. -/
theorem run_map {f : ι → κ} (inj : Function.Injective f) (p : XorProgram ι) (x : κ → F2) :
    run (p.map (Prod.map f f)) x ∘ f = run p (x ∘ f) := by
  induction p generalizing x with
  | nil => rfl
  | cons op p ih =>
    rw [List.map_cons, run_cons, ih, run_cons]
    exact congrArg _ (funext fun j => by simp [step, inj.eq_iff])

/-- If no instruction reads a place that is written, every instruction sees the original string. -/
theorem run_of_separated {p : XorProgram ι} (Read : ι → Prop) (separated : ∀ op ∈ p, Read op.1 ∧ ¬Read op.2) (x : ι → F2)
    (j : ι) : run p x j = x j + (p.map fun op => if op.2 = j then x op.1 else 0).sum := by
  induction p generalizing x with
  | nil => simp
  | cons op p ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 separated
    have unchanged : ∀ op' ∈ p, step x op op'.1 = x op'.1 := fun op' mem => by
      rw [step, ite_eq_right fun same : op.2 = op'.1 => first.2 (same ▸ (rest op' mem).1), add_zero]
    rw [run_cons, ih rest, List.map_cons, List.sum_cons, ← add_assoc]
    exact congrArg (step x op j + List.sum ·) (List.map_congr_left fun op' mem => by rw [unchanged op' mem])

end

/-- A program that is written in polynomial time gives a circuit with one gate for each instruction. -/
theorem uCirc_run {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, DecidableEq (ι a)]
    {p : ∀ a, XorProgram (ι a)} (hι : Listed e ι) (hp : PTime e p) :
    UCirc e (fun a => run (p a)) fun a => (p a).length := by
  have gate : UCirc (ext e fun a => ι a × ι a)
      (fun q (x : (ι q.1 → F2) × (ι q.1 → F2)) => x.2 q.2.2 + x.2 q.2.1) fun _ => 1 :=
    UProj.op (.const (· + ·)) (by ptime) (by ptime)
  have store : UProj (ext e fun a => ι a × ι a)
      fun q (x : ((ι q.1 → F2) × (ι q.1 → F2)) × F2) (j : ι q.1) => if q.2.2 = j then x.2 else x.1.2 j := by ptime
  have instruction : UCirc (ext e fun a => ι a × ι a)
      (fun q (x : (ι q.1 → F2) × (ι q.1 → F2)) => step x.2 q.2) fun _ => 1 :=
    (gate.share (store.uCirc (s := fun _ => 0))).congr fun q x => funext fun j => by
      by_cases same : q.2.2 = j <;> simp [step, same]
  exact (UCirc.foldl (s := fun _ => 1) (step := fun a op (x : (ι a → F2) × (ι a → F2)) => step x.2 op) hp (by ptime)
    (UProj.id.uCirc (s := fun _ => 0)) instruction).mono (by simp)

end XorProgram
end Complexity
