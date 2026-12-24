import MaskedHiding.ResamplingCost
/-! A bound for quantum queries. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {B Pt Val Rq Rc Out : Type} [Fintype B] [Finite Pt] [Finite Val] [Nonempty Val]

/-- f is any test with values in [0, 1] of the output and of the whole last table; T counts queries and
calls before the last sample; any number may follow -/
theorem sample_query_quantum (L : Rq → Law Rc) (pt : Rq → Rc → Option Pt) {μ : ℝ} (h0 : 0 ≤ μ)
    (hμ : ∀ q x, ((L q).Pr fun r => pt q r = some x) ≤ μ) (f : Out → (Pt → Val) → ℝ)
    (f0 : ∀ o h, 0 ≤ f o h) (f1 : ∀ o h, f o h ≤ 1) (A : QAdv B Pt Val Rq Rc Out) (N T : ℕ)
    (hA : A.Samp T 0 N) (ψ : Vec B) (hψ : ‖ψ‖ = 1) :
    |world L pt f A ψ false - world L pt f A ψ true| ≤ √(2 * N * T * μ) := by
  have := Fintype.ofFinite Pt; have := Fintype.ofFinite Val
  have := resamp_cost L pt f (fun _ => h0) hμ f0 f1 A (by positivity) (samp_cost h0 T A 0 N _ hA le_rfl) ψ hψ
  rwa [← mul_assoc, ← mul_assoc] at this

/-- the standard query |x, y⟩ ↦ |x, y + h x⟩ is a `Qry` -/
def stdQry (Pt Val : Type) [AddGroup Val] : Qry (Pt × Val) Pt Val where
  s := 1
  pts b := [b.1]
  act h := Equiv.prodShear (Equiv.refl _) fun x => Equiv.addRight (h x)
  len _ := le_rfl
  loc h h' b e := by simp [Equiv.prodShear, e b.1 (by simp)]

end MaskedHiding.HidingStatements
