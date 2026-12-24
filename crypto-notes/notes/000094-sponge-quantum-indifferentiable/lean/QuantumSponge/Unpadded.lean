import QuantumSponge.Simulator
import QuantumSponge.Purified

/-! # The theorem without padding (Theorems 7.4 and 11.2)

Filing by paths gives a contraction Γ from the real world to the ideal world. It matches each call and each hash query up to an
error of O(√τ) for each unit of cost, where τ = (q + 4) / 2^c, and the errors add up. -/

noncomputable section
namespace QuantumSponge.Setting
open Shared.Quantum
variable {Φ Z M Ω X G A Kind : Type} {U B : Kind → Type} (S : Setting Φ Z M Ω X G)
  [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype A] [DecidableEq A] [AddCommGroup A]
  [∀ κ, Fintype (U κ)] [∀ κ, DecidableEq (U κ)] [∀ κ, Fintype (B κ)] [∀ κ, DecidableEq (B κ)] [∀ κ, AddCommGroup (B κ)]

/-- The construction query of the kind `κ` adds `γ κ u f` to its response, where `f` gives the states of the paths. If the inner
part has `c` bits and the outer part at least 8, then the simulator keeps the two worlds within the bounds. -/
theorem withinBounds {c q : ℕ} (capacity : Fintype.card G = 2 ^ c) (rate : 256 * Fintype.card G ≤ Fintype.card X)
    (e : S.prim.Embedding) (close : ∀ t, 4 * t ≤ Fintype.card X → e.Close t (2 / √(Fintype.card X)))
    (shown : X → A) (xorA : ∀ a : A, a + a = 0) (xorB : ∀ κ (b : B κ), b + b = 0)
    (γ : ∀ κ, U κ → (List M → X) → B κ) (price : Kind → ℕ) (reads : ∀ κ u, price κ ≤ q → S.ReadsPath (price κ) (γ κ u))
    (D : Distinguisher (Z × A) (fun κ => U κ × B κ) Unit) (cost : D.cost 1 price ≤ q) :
    WithinBounds c q
      ((unif Φ).ex fun φ => D.acceptance (.oracle fun φ z => shown (S.prim.answer φ z)) φ
        fun κ => standardOracle fun u => γ κ u (S.walk (S.prim.eval φ)))
      ((unif (S.paths → X)).ex fun f => D.acceptance (S.simulator shown) f
        fun κ => standardOracle fun u => γ κ u (S.extend S.iv f)) := by
  rw [WithinBounds, show theta c q = q * √(tau G q) by simp [theta, tau, capacity]]
  exact (S.bridge e).bounds xorA xorB (Real.sqrt_nonneg _) (S.isReflection_idealReading shown)
    (call := fun nontrivial => matches_call rate close nontrivial shown)
    (hash := fun nontrivial κ hκ u => matches_hash rate close nontrivial (reads κ u hκ) hκ) D cost
    (real := S.realWorld_prob shown xorA xorB γ D) (ideal := S.idealWorld_prob shown xorA xorB γ D)

end QuantumSponge.Setting
