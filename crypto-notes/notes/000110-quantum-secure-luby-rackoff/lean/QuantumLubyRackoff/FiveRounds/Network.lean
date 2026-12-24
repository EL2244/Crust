import QuantumLubyRackoff.Feistel.Triples
import QuantumLubyRackoff.FiveRounds.Good

/-! # Five rounds are three inner rounds between two keyed ones -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Shared.Quantum
variable {G : Type} [AddCommGroup G]

/-- The network with the outer functions `k` and the inner functions `f`. -/
def cipher (k : Key G) (f : InnerRound × G → G) : Equiv.Perm (G × G) :=
  feistel ![k.1, fun a => f (side false, a), fun b => f (middle, b), fun c => f (side true, c), k.2]

/-- The outer round that a query passes first. -/
def enter (k : Key G) (z : Bool × G × G) : Bool × G × G := (z.1, mix k z.1 z.2, z.2.2)

/-- The outer round that it passes last. -/
def leave (k : Key G) (z : Bool × G × G) (y : G × G) : G × G := (mix k (!z.1) y, y.2)

theorem bothWays_cipher [Module (ZMod 2) G] (k : Key G) (f : InnerRound × G → G) (z : Bool × G × G) :
    bothWays (cipher k f) z = leave k z (innerRounds f (enter k z)) := by
  have forward (x : G × G) : cipher k f x = leave k (false, x) (innerRounds f (enter k (false, x))) := rfl
  rcases z with ⟨_ | _, x⟩
  · exact forward x
  · exact (Equiv.symm_apply_eq _).2 (by simp [forward, leave, enter, innerRounds, mix])

theorem network_eq [Fintype G] (f₁ f₅ : Law (G → G)) :
    network ![f₁, random, random, random, f₅] = (f₁.prod f₅).bind fun k => law (cipher k) := by
  have cons {n : ℕ} (μ : Law (G → G)) (ν : Fin n → Law (G → G)) (φ : (Fin (n + 1) → G → G) → ℝ) :
      (Law.pi (vecCons μ ν)).ex φ = μ.ex fun f => (Law.pi ν).ex fun g => φ (vecCons f g) := by
    rw [Law.pi_finCons]
    simp only [cons_val_zero, cons_val_succ]
    rfl
  let split : (InnerRound × G → G) ≃ (G → G) × (G → G) × (G → G) :=
    { toFun f := (fun a => f (side false, a), fun b => f (middle, b), fun c => f (side true, c))
      invFun f
        | (side false, a) => f.1 a
        | (middle, b) => f.2.1 b
        | (side true, c) => f.2.2 c
      left_inv f := by ext ⟨⟨_ | _⟩ | _, w⟩ <;> rfl
      right_inv _ := rfl }
  refine Law.ext' fun φ => ?_
  simp only [network, Law.ex_map, cons, Law.pi_of_isEmpty (ι := Fin 0) _ (![] : Fin 0 → G → G), Law.ex_pure, Law.ex_bind,
    Law.ex_prod, ex_law]
  refine f₁.ex_congr fun first => ?_
  have inner := ex_unif_equiv split fun f => f₅.ex fun last => φ (feistel ![first, f.1, f.2.1, f.2.2, last])
  simp only [ex_unif_pair] at inner
  exact inner.symm.trans (Law.ex_comm _ _ _)

end QuantumLubyRackoff.Five
