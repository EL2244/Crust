import Vrf.Symmetric.Rows.Statement.QuantumKeys
import Vrf.Symmetric.Rows.Statement.Table
import Vrf.Vole.Statement.EndingsQuantumHide
/-! # Rows on a running transcript, with each ending

The transcript runs, one hash may give both the ground bits and Δ, and the verifier refuses Δ = 0. The hashes take the whole
statement, with the data that pk and x give. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Qrom Fintype AsconVrf
open Nizk (rom)
section
variable {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (Γ : Gadget) (C : Circuit Γ.K R.St (128 + t)) (d c : ℕ) (z : Sizes)
  (co : Coins z.Key z.Sent) (sa : Salting R.St z.Sent z.Salt)
/-- The VRF of Direct.told on a running transcript with the ending μ. -/
abbrev Direct.ended (μ : Ending (R.form Γ C d c z co sa).X) (e : Script (S := (R.form Γ C d c z co sa).S) C.rel z.Salt ↪ z.D)
    (y₀ : R.Val) : Told RG (Pt.Ans (R := C.rel) (X := (R.form Γ C d c z co sa).X)) :=
  let L := R.form Γ C d c z co sa; let M := L.runFakerAt μ e; let say : L.R.Say := ((), fun _ _ => ())
  .keyed M (L.tells _ M) (R.frame _) (Vole.Outer.fixed (S := L.S) L.R say).hiding say id (R.offset · ≠ 0) y₀
end
/-- **RunningAnyKey and QuantumSecret,** with each ending that refuses Δ = 0. Under each key for the coins, the
owner's prover fails only if no counter is valid. -/
def EndedRows : Prop := ∀ (G : Type) (RG : G → Type) (t : ℕ) (R : Direct RG t) Γ C d c z co sa μ e y₀ (E : Env G RG),
  let L := R.form Γ C d c z co sa; let D := R.ended Γ C d c z co sa μ e y₀
  ¬ μ matches .one .. → R.Exact C (Size.dm d + 1) →
  (∀ k κ, μ.Ok (S := L.S) L.R → Γ.Exact →
    ({ D.Γ with prove := D.prove (k, κ) } : Nizk.System D.rel _ _ _).Complete Pt.law (stall z (portion (μ.Valid fun _ => True)))) ∧
  (∀ b o n ε, μ.Ok (S := L.S) L.R → Whole E → Runs Γ d c b z → R.Binds E o n ε →
    AnyKey (D.scheme.hashed Cipher.Dg).toVerifier (R.outer (rom E Pt.law)) ((R.frame _).truth.hashed _) (unif _)
      fun e m => e.work ((m + 2) * nv L.S L.R) / 2 ^ 128 + e.work (n * m) * ε) ∧
  ∀ [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] one ε ω η (ρ : ℝ), R.Opens → Quantum.Tabled E all → 0 ≤ ρ → Spread η ρ →
    μ.QHides (S := L.S) D.M (L.tells _ _) one ε → ∀ (Y : Type) (ν : PMF Y) (A : (D.outputs Y).Player Prop) q l h n,
    (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n → let W := work q l h
    (D.simulator Y ω η).Still (fun _ => ν) 3 ∧ (D.simulator Y ω η).delta (Normal.world (rom E Pt.law) _ ν) (fun _ => ν) A ≤
      ε D.M.stuck W n (work q l (h + n + 1)) + R.zero E + (R.frame _).keyed.telling (rom E Pt.law) ω η (D.reduce ν A) + √(W * ρ)
end Vrf.Symmetric.Rows
