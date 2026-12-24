import Vrf.Vole.AesHide.Statement.Quantum
/-! # What the simulator with tests gives: a secret offset stays hidden from quantum queries -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
variable {P : Params} {G U α : Type} {RG : G → Type}

/-- The offsets other than 0 and 1. -/
abbrev Off := {x : Blk // x ≠ 0 ∧ x ≠ num 1}
instance : Nonempty Off := ⟨⟨num 2, fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 0) (by decide)⟩⟩
/-- Each statement belongs to a user. If it is true, it has a witness for each offset of that user. A public key
that binds fixes the offset, so the statements of a VRF do not meet this. -/
structure Users (P : Params) (U : Type) where (owner : P.St → U) (true' : P.St → Prop) (wit : P.St → Blk → Bits P.S.Wit)
namespace Users
variable (A : Users P U)
def Ok : Prop := ∀ s x, A.true' s → P.R.Holds (say s) (A.wit s x) ∧ A.wit s x ∘ .inl = x
def at' (δ : U → Off) : Wits (S := P.S) P.R RG := fun s => pure (if A.true' s then some (A.wit s (δ (A.owner s)), (say s).2) else none)
/-- The replies without offsets: all tests and checks fail. -/
def mute : (c : Probes P G) → World RG (V P) (Replies P RG c)
  | .inl (.other g) => call (R := Two RG (V P)) (.inl g)
  | .inl (.hash z) => call (R := Two RG (V P)) (.inr z)
  | .inl (.said s) => pure (if A.true' s then some (say s).2 else none)
  | .inl (.test ..) => pure none
  | .inr _ => pure none
end Users
variable [Fintype U] (E : Env G RG)
/-- The chance of an event on independent uniform offsets and the result of a run. -/
def onOffsets (run : (U → Off) → World RG (V P) α) (win : (U → Off) → α → Prop) : ℝ :=
  (Core.beside E (ideal P)).Pr do let δ ← sample (unif (U → Off)); win δ <$> run δ
/-- A claim on each set of users, side world and player. -/
def EachUsers (C : ∀ {P : Params} [Fintype (Pt P)] [Fintype P.St] {G U : Type} [Fintype U] {RG : G → Type}, Env G RG → Users P U →
    (ν : ℕ) → Prop) : Prop :=
  ∀ (P : Params) [Fintype (Pt P)] [Fintype P.St] (G U : Type) [Fintype U] (RG : G → Type) [∀ g, Nonempty (RG g)] (E : Env G RG)
    (A : Users P U) (ν : ℕ), Math.Steady E → A.Ok → 0 < ν → C E A ν
/-- **The tests and checks seldom pass.** A query stands for 2ν guesses, and a request for 2 nvHide classical queries. -/
def Blind : Prop := EachUsers fun {P} _ _ _ _ _ RG E A ν => ∀ (α : Type) (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) win j q d h n,
  Plays j q d h n p → |onOffsets E (fun δ => (simulate ν p).via (replies (A.at' δ))) win -
    onOffsets E (fun _ => (simulate ν p).via A.mute) win| ≤ √(2 * ν * Core.work (j * q) d (h + n * (2 * nvHide P) : ℕ) / (2 ^ 128 - 2))
/-- **Real proofs hide the offsets.** The player sees real proofs under veiled salts, and names a user with an offset. -/
def QuantumOffset : Prop := EachUsers fun {P} _ _ _ U _ RG E A ν => P.Ok → P.G.Exact → P.R.Graded (P.dm + 1) →
  ∀ (p : Asker RG (V P) P.St Unit (Proof (ops P)) (U × Blk)) j q d h n, Plays j q d h n p →
  onOffsets E (fun δ => (veiled p).via (proving (A.at' δ) (ops P).prove)) (fun δ a => a.2 = (δ a.1).1) ≤
    2 * ν * Core.work (j * q) d (h + n * (2 * nvHide P) + 1 : ℕ) / (2 ^ 128 - 2) +
      quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ))
/-- At the sizes of the crate's sets, with 2^64 proofs and ν = 2, this is two bits short of key search. W counts the honest calls. -/
def OffsetFigure : Prop := EachUsers fun {P} _ _ _ U _ RG E A _ => P.Ok → P.G.Exact → P.R.Graded (P.dm + 1) → keys P ≤ 2 ^ 10 →
  nvHide P ≤ 2 ^ 24 → 2 ≤ Fintype.card P.G.Chal → 2 ^ 41 ≤ P.thr → P.thr ≤ 2 ^ 64 →
  ∀ (p : Asker RG (V P) P.St Unit (Proof (ops P)) (U × Blk)) j q d h, Plays j q d h (2 ^ 64) p →
  let W := Core.work (j * q) d (h + 2 ^ 64 * npHide P : ℕ)
  onOffsets E (fun δ => (veiled p).via (proving (A.at' δ) (ops P).prove)) (fun δ a => a.2 = (δ a.1).1) ≤
    4 * W / (2 ^ 128 - 2) + √(W / 2 ^ 169) + 2 ^ (-35 : ℝ)
end Vrf.Vole.Cipher
