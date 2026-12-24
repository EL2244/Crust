import Vrf.Qrom.Statement.Checked
import Vrf.Qrom.Statement.Played
/-! # Pins: what parts (b) and (f) of the normal form give, and the counts, written out -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Quantum Vrf.Core Vrf.Qrom.Normal
open Common hiding right

/-- Part (f) covers owners with any counts. -/
def LateGives : Prop := Late → ∀ (Q Y N : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R) (μ : PMF Y) (T : S.Truth) (m : ℕ)
  (χ : PMF (Fin m → S.In)) want (A : (S.hashed Y).Owner m N) (ε : ℝ) j q d h, Tabled E all → 0 ≤ ε →
  (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ ε) → Counted Sum.isLeft onHash j q d h (A ()) →
  (S.hashed Y).steers (world E _ μ) χ want A - (S.hashed Y).allowed (world E _ μ) χ want A μ ≤
    S.wrong E T ((toClaims μ χ).run A) + √(work (j * q) d h * ε)
/-- Part (b) has two terms. -/
def CheckedGives : Prop := Checked → Each fun {_ _ Y _ _ S} W cell name μ E =>
  ∀ m (A : Attacker S.Pub _ (Above cell name (Y := Y)) Prop) q d h (n : ℕ),
  let o := (hashed S Y cell name).mark; let L := toChecks W cell name μ true false
  W.Short m → A.Caps o 1 q d h → (∀ v : A.S.V, v + v = 0) → Real.log d ≤ n →
  (honest W Y cell name).delta (world E _ μ) (fun _ => μ) A.shadow ≤ (2 + Real.log d) *
    √((probed W true).chance E (guesses W true) fun k => (·.bind fun r => guess cell name r.2.2 r.2.1) <$>
      aside L.ν ((Damp.finder L A (toChecks W cell name μ true true).host o d n).shadow k)) + clashes name E
/-- Counted and played programs have all four counts. -/
def CountsGive : Prop := ∀ (I Q α : Type) (R : Q → Type) (a o : Q → Bool) j q d h,
  (∀ p : Prog Q R α, Counted a o j q d h p ↔ ∃ B : Attacker Unit Q R α, B.Meets o (Reads a o · j) q d h ∧ Same p (B.shadow ())) ∧
  ∀ p : I → Prog Q R α, Qrom.Played a o j q d h p ↔ ∃ A : Attacker I Q R α, A.Meets o (Reads a o · j) q d h ∧ ∀ i, Same (p i) (A.shadow i)
theorem gives : LateGives ∧ CheckedGives ∧ CountsGive :=
  ⟨fun c _ _ _ _ _ _ μ T _ _ want A _ _ _ _ _ a₁ a₂ a₃ a₄ => by
      have := c _ _ _ _ _ _ μ T _ _ want A _ _ _ _ _ a₁ a₂ a₃ a₄; linarith,
    fun c _ _ _ _ _ _ W cell name μ E t m A q d h n a₁ a₂ => (c _ _ _ _ _ _ W cell name μ E t m A q d h a₁ a₂).2.1 n,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => .rfl, fun _ => .rfl⟩⟩
end Vrf.Qrom.Witness
