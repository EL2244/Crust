import Vrf.Symmetric.Rows.Statement.Schemes
import Vrf.Symmetric.Statement.AsconQuantum
/-! # Rows with hashed trees, against quantum queries (designs/d-symmetric/proofs.md, section 8) -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Qrom
open Nizk (rom)
variable {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (Γ : Gadget) (C : Circuit Γ.K R.St (128 + t)) (d c : ℕ) (z : Sizes)
  (co : Coins z.Key z.Sent) (sa : Salting R.St z.Sent z.Salt)

abbrev Direct.form : LeanForm := { R.lean Γ C d c z co 0 with sa }
/-- The VRF with any salt and chain, whose secret key also holds a key for the coins. The hashes cover the whole statement. -/
abbrev Direct.told (H : (R.form Γ C d c z co sa).X.Chain C.rel) (dg : H.D → z.D) (n₀ : H.counters = z.counters) (y₀ : R.Val) :
    Told RG (Pt.Ans (R := C.rel) (X := (R.form Γ C d c z co sa).X)) :=
  let L := R.form Γ C d c z co sa; let M := leanFaker Γ z H dg n₀ sa co; let say : L.R.Say := ((), fun _ _ => ())
  .keyed M (L.tells H M) (R.frame _) (Vole.Outer.fixed (S := L.S) L.R say).hiding say id (R.offset · ≠ 0) y₀
/-- **From δ to the telling game of the row,** where ε is the error of hiding and ρ bounds the chance of a value of law η. -/
def QuantumSecret : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] (t : ℕ) (R : Direct RG t) Γ C d c z co sa
  H dg n₀ y₀ (E : Env G RG) one ε ω η (ρ : ℝ), R.Exact C (Size.dm d + 1) → R.Opens → Quantum.Tabled E all → 0 ≤ ρ → Spread η ρ →
  (R.form Γ C d c z co sa).QHides H dg n₀ one ε → let D := R.told Γ C d c z co sa H dg n₀ y₀
  ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
  let W := work q l h
  (D.simulator Y ω η).Still (fun _ => μ) 3 ∧ (D.simulator Y ω η).delta (Normal.world (rom E Pt.law) _ μ) (fun _ => μ) A ≤
    ε D.M.stuck W n (work q l (h + n + 1)) + R.zero E + (R.frame _).keyed.telling (rom E Pt.law) ω η (D.reduce μ A) + √(W * ρ)
end Vrf.Symmetric.Rows
