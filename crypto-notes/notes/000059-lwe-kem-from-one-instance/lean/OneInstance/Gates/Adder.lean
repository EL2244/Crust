import Shared.Complexity.Bits.Binary
import Shared.Complexity.Circuit.Boolean

/-!
# An adder with a carry input

This is the schoolbook circuit. A number is given by its digits `a`, lowest first, and its value is `num a`.
-/

noncomputable section
namespace OneInstance
open Complexity

/-- Five gates give the sum and the carry of three bits. -/
theorem hasCirc_fullAdder :
    HasCirc (fun p : F2 × F2 × F2 => (p.1 + p.2.1 + p.2.2, p.1 * p.2.1 + (p.1 + p.2.1) * p.2.2)) 5 := by
  have half : HasCirc (fun p : F2 × F2 × F2 => p.1 + p.2.1) 1 := IsProj.op (· + ·) (by fun_prop) (by fun_prop)
  have sum : HasCirc (fun p : (F2 × F2 × F2) × F2 => p.2 + p.1.2.2) 1 := IsProj.op (· + ·) (by fun_prop) (by fun_prop)
  have both : HasCirc (fun p : (F2 × F2 × F2) × F2 => p.1.1 * p.1.2.1) 1 := IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  have passed : HasCirc (fun p : (F2 × F2 × F2) × F2 => p.2 * p.1.2.2) 1 := IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  exact (half.share (sum.prodMk (both.op (· + ·) passed))).congr fun _ => rfl

/-- An adder for two numbers and a carry takes five gates for each digit. -/
theorem exists_adder (k : ℕ) : ∃ add : (Fin k → F2) × (Fin k → F2) × F2 → Fin (k + 1) → F2,
    HasCirc add (5 * k) ∧ ∀ a b c, num (add (a, b, c)) = num a + num b + c.val := by
  induction k with
  | zero => exact ⟨fun p _ => p.2.2, IsProj.hasCirc (by fun_prop), by simp [num]⟩
  | succ k ih =>
    obtain ⟨add, circuit, value⟩ := ih
    let Input := (Fin (k + 1) → F2) × (Fin (k + 1) → F2) × F2
    have low := circuit.comp_proj (f := fun p : Input => (Fin.init p.1, Fin.init p.2.1, p.2.2))
      (by unfold Input Fin.init; fun_prop)
    have top := hasCirc_fullAdder.comp_proj
      (f := fun p : Input × (Fin (k + 1) → F2) => (p.1.1 (.last k), p.1.2.1 (.last k), p.2 (.last k)))
      (by unfold Input; fun_prop)
    have join : IsProj fun p : (Input × (Fin (k + 1) → F2)) × F2 × F2 =>
        (Fin.snoc (Fin.snoc (Fin.init p.1.2) p.2.1 : Fin (k + 1) → F2) p.2.2 : Fin (k + 2) → F2) :=
      ((IsProj.pi fun i : Fin k => (IsProj.apply i.castSucc).comp IsProj.id.fst.snd).snoc IsProj.id.snd.fst).snoc
        IsProj.id.snd.snd
    refine ⟨_, (low.share (top.share (join.hasCirc (s := 0)))).mono (by omega), fun a b c => ?_⟩
    have bits : ∀ x y z : F2, (x + y + z).val + 2 * (x * y + (x + y) * z).val = x.val + y.val + z.val := by decide
    have below := value (Fin.init a) (Fin.init b) c
    rw [num_succ] at below
    simp only [num_succ, Fin.snoc_last, Fin.init_snoc]
    linear_combination below + 2 ^ k * bits (a (.last k)) (b (.last k)) (add (Fin.init a, Fin.init b, c) (.last k))

end OneInstance
