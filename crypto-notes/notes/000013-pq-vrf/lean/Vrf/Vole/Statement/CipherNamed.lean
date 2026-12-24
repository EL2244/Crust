import Vrf.Vole.Statement.CipherSound
import Vrf.Symmetric.Statement.Frame
/-! # Theorem B where the hashes cover a name of the statement

The crate's salt hashes the key, the input and the value. The constraints also read further random oracles X, and matrices
that the proof's own AES-256 expands. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Fintype
open Quantum (Tabled)
variable {X G : Type} {RX : X → Type} {RG : G → Type}

/-- resolve reads the statement from its name, with n calls to the oracles of the proof. -/
structure Names (P : Params) (RX : X → Type) where
  (name : P.St → P.St) (resolve : P.St → Prog (Z P ⊕ X) (Two (V P) RX) P.St) (n : ℕ)
namespace Names
variable {P : Params} (A : Names P RX)
/-- resolve may call X and both ciphers, and calls no hash of the proof. -/
structure Ok : Prop where
  plain : ∀ s, NoDraw (A.resolve s)
  calls : ∀ s, Law.Calls Sum.isLeft (A.resolve s) A.n
  few : A.n ≤ 2 ^ 64
  apart : ∀ s, Law.Calls (Sum.elim Sum.isLeft fun _ => false) (A.resolve s) 0
abbrev ops := Symmetric.naming (R := P.R) (Cipher.ops P) A.name
/-- The proof passes, and the statement is the one that its name gives. -/
def verify (y : P.St × Proof A.ops) : Prog (Z P ⊕ X) (Two (V P) RX) Bool := do
  let ok ← Core.left (A.ops.verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1))
def cheats {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG)
    (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG) (P.St × Proof A.ops)) : ℝ :=
  Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verify y)) fun y => D.False y.1 () ()
end Names
/-- The bounds of Theorem B, with the calls of resolve counted once. Calls to X are free. -/
def SoundNamed : Prop := ∀ (P : Params) (ε n β : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type)
  [∀ x, Fintype (RX x)] (A : Names P RX) ρ (E : Env G RG) p, P.Sound → Aes.Holds P.G (2 ^ P.c) n β → A.Ok →
  (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
    A.cheats D ρ E p ≤ N * (err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
    A.cheats D ρ E p ≤ W * β + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000

/-- The salt may cover less than the name, if the first message shows the rest. -/
structure Split (P : Params) (RX : X → Type) extends Names P RX where (strip : P.St → P.St) (join : P.St → P.Y → P.St)
namespace Split
variable {P : Params} (A : Split P RX)
abbrev salt (s : P.St) : P.St := A.strip (A.name s)
structure Ok : Prop extends A.toNames.Ok where joins : ∀ s, A.join (A.salt s) (P.shown (A.name s)) = A.name s
abbrev ops : Ops P.R (Z P) (V P) := { A.toNames.ops with salt := fun s => (Cipher.ops P).salt (A.salt s) }
def verify (y : P.St × Proof A.ops) : Prog (Z P ⊕ X) (Two (V P) RX) Bool := do
  let ok ← Core.left (A.ops.verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1))
def cheats {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG)
    (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG) (P.St × Proof A.ops)) : ℝ :=
  Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verify y)) fun y => D.False y.1 () ()
end Split
/-- The same bounds. -/
def SoundSplit : Prop := ∀ (P : Params) (ε n β : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type)
  [∀ x, Fintype (RX x)] (A : Split P RX) ρ (E : Env G RG) p, P.Sound → Aes.Holds P.G (2 ^ P.c) n β → A.Ok →
  (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
    A.cheats D ρ E p ≤ N * (err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
    A.cheats D ρ E p ≤ W * β + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
end Vrf.Vole.Cipher
