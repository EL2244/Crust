import Vrf.Vole.Statement.Complete
import Vrf.Vole.Statement.CipherNamed
/-! # The slim proof with AES trees at degree 2

lean.c makes no third hash at degree 2, where all constraints go into the line check. The counters are tested under the second digest. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
namespace Cipher
variable (P : Params)
def chainTwo : Chain P.R (V P) Dg P.S.First := { chain P with chi _ := pure 0, third h _ _ := pure h }
def opsTwo : Ops P.R (Z P) (V P) := { ops P with C := chainTwo P }
end Cipher
def CipherTwoAccepts : Prop := ∀ P : Cipher.Params, P.dm = 0 → P.nh = 0 → P.G.Exact → P.R.Graded 1 → (Cipher.opsTwo P).Accepts
/-- **Completeness**, with the bound of CipherComplete. -/
def CipherTwoComplete : Prop := ∀ (P : Cipher.Params) (St W K : Type) (U : Outer P.R St W K) F once t,
  P.dm = 0 → P.nh = 0 → P.G.Exact → P.R.Graded 1 → U.Honest → U.Carries → P.thr ≤ 2 ^ 64 →
  ∀ (Q : Type) (RQ : Q → Type) (E : Env Q RQ) (B : Nizk.World RQ (Cipher.V P) (St × W)),
    ((Cipher.opsTwo P).system F U once t).incomplete (Core.beside E (Cipher.ideal P)) B ≤
      2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32
namespace Cipher
open Select Fintype
open Quantum (Tabled)
variable {X G : Type} {RX : X → Type} {RG : G → Type} {P : Params} (A : Names P RX)
abbrev Names.opsTwo := Symmetric.naming (R := P.R) (Cipher.opsTwo P) A.name
def Names.verifyTwo (y : P.St × Proof A.opsTwo) : Prog (Z P ⊕ X) (Two (V P) RX) Bool := do
  let ok ← Core.left (A.opsTwo.verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1))
def Names.cheatsTwo {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG)
    (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG) (P.St × Proof A.opsTwo)) : ℝ :=
  Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verifyTwo y)) fun y => D.False y.1 () ()
/-- **Theorem B at degree 2**, with the bounds of SoundClassical, SoundQuantum and SoundSystem. -/
def SoundTwo : Prop := ∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε), P.dm = 0 → P.nh = 0 → P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ →
  let c := fun h : ℕ => let N : ℝ := h + nv P + 13; N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000
  let b := fun q d h : ℕ => let W := Core.work q d (h + nv P + 1); W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → (opsTwo P).cheats (ideal P) D E p ≤ c h) ∧
  (opsTwo P).QSound (ideal P) D b ∧
  ∀ (St W K : Type) (U : Outer P.R St W K) F once t (G : Type) (RG : G → Type) (E : Env G RG) B, U.Dooms D →
    let x := ((opsTwo P).system F U once t).sound (Core.beside E (ideal P)) B
    (∀ h : ℕ, Law.Calls Sum.isRight B h → x ≤ c h) ∧
    ∀ a (q d h : ℕ), Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B → x ≤ b q d h
/-- The numbers of SoundAt. -/
def SoundTwoAt : Prop := ∀ (P : Params) (ε B : ℝ) (D : P.R.Doom ε), P.dm = 0 → P.nh = 0 → P.Sound → B ≤ 128.8 →
  Aes.Holds P.G (2 ^ P.c) (2 ^ B) (2 ^ (-140 : ℝ)) → 2 * P.thr * 2 ^ 64 ≤ card P.G.Chal →
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
    (opsTwo P).cheats (ideal P) D E p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧
  (opsTwo P).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W / 2 ^ 139 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12
/-- The bounds of SoundNamed. -/
def SoundTwoNamed : Prop := ∀ (P : Params) (ε n β : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type)
  [∀ x, Fintype (RX x)] (A : Names P RX) ρ (E : Env G RG) p, P.dm = 0 → P.nh = 0 → P.Sound → Aes.Holds P.G (2 ^ P.c) n β → A.Ok →
  (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
    A.cheatsTwo D ρ E p ≤ N * (err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
    A.cheatsTwo D ρ E p ≤ W * β + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
end Cipher
end Vrf.Vole
