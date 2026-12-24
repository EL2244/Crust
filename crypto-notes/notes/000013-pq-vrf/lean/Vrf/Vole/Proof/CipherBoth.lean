import Vrf.Vole.Statement.CipherTwo
/-! # The AES form with and without a third hash, as one family -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common
variable (P : Params)
def chainB (b : Bool) : Chain P.R (V P) Dg P.S.First :=
  { chain P with
    chi h := match b with | true => pure 0 | false => (chain P).chi h
    third h a a0 := match b with | true => pure h | false => (chain P).third h a a0 }
def opsB (b : Bool) : Ops P.R (Z P) (V P) := { ops P with C := chainB P b }
/-- With no third hash there is no degree check. -/
def Flat (b : Bool) : Prop := b = true → P.dm = 0 ∧ P.nh = 0
variable {P} {X G : Type} {RX : X → Type} {RG : G → Type} (A : Names P RX) (b : Bool)
abbrev Names.opsB := Symmetric.naming (R := P.R) (Cipher.opsB P b) A.name
variable {b}
def Names.verifyB (y : P.St × Proof (A.opsB b)) : Prog (Z P ⊕ X) (Two (V P) RX) Bool := do
  let ok ← Core.left ((A.opsB b).verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1))
def Names.cheatsB {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG)
    (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG) (P.St × Proof (A.opsB b))) : ℝ :=
  Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verifyB y)) fun y => D.False y.1 () ()
abbrev Split.opsB (A : Split P RX) (b : Bool) : Ops P.R (Z P) (V P) := { A.toNames.opsB b with salt := fun s => (Cipher.opsB P b).salt (A.salt s) }
def Split.verifyB (A : Split P RX) {b : Bool} (y : P.St × Proof (A.opsB b)) : Prog (Z P ⊕ X) (Two (V P) RX) Bool := do
  let ok ← Core.left ((A.opsB b).verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1))
def Split.cheatsB (A : Split P RX) {b : Bool} {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG)
    (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG) (P.St × Proof (A.opsB b))) : ℝ :=
  Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verifyB y)) fun y => D.False y.1 () ()
end Vrf.Vole.Cipher
