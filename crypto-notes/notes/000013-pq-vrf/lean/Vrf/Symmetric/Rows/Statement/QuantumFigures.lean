import Vrf.Symmetric.Rows.Statement.QuantumKeys
import Vrf.Symmetric.Rows.Statement.QuantumSum
import Vrf.Vole.Gadget.Statement
/-! # The quantum bound of the AES-sum row at the page's sets, with the error of hiding put in -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype
open Common hiding right
open Nizk (rom)

/-- There are 2^32 counters that pass below 2^(b − 64)/d out of 2^64, and a key for coins has 256 bits. -/
def Grinds (z : Sizes) (b d : ℕ) : Prop := z.counters = 2 ^ 32 ∧ z.num = 2 ^ (b - 64) / d ∧ z.den = 2 ^ 64 ∧ card z.Key = 2 ^ 256
/-- Salts and digests of 256 bits, labels that cover the commitments, and a nonce in M that each proof sends. -/
@[reducible] def nonced (M : Type) [Fintype M] [Nonempty M] (b d : ℕ) : Sizes :=
  { Salt := Cipher.Dg, Sent := M, D := Cipher.Dg, Key := Unit, counters := 2 ^ 32, num := 2 ^ (b - 64) / d, den := 2 ^ 64,
    covers := true, binds := false }
/-- The error of hiding with digests and fresh coins, for a nonce with M values. -/
def freshErr (M W n W' : ℝ) : ℝ := √(W / 2 ^ 128) + 2 * √(W / 2 ^ 252) + 12 * √(W * n / 2 ^ 256) + (4 * W' ^ 2 + 12 * n ^ 2) / 2 ^ 256 +
  2 * n ^ 2 / M + 2 * n / 2 ^ 700 + 1 / 2 ^ 128

/-- **The AES-sum VRF,** with a running transcript, the statement as salt and a key for coins. -/
def SumFigure : Prop := ∀ (In : Type) [Finite In], ∀ x ∈ [(17, 121, 18), (9, 115, 17)], ∀ Γ, Γ = Crt.even x.1 x.2.1 → ∀ z r κ i e,
  Grinds z x.2.1 15 → let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let co := Coins.keyed r κ; let sa := Salting.direct i
  let L := R.form Γ C 15 x.2.2 z co sa; let D := R.told Γ C 15 x.2.2 z co sa (running (S := L.S) L.R L.X e) e rfl (0 : Blk)
  ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
  n ≤ 2 ^ 64 → let W := work q l (h + 3 * n + 1); W ≤ 2 ^ 124 → let S := sumSetting In
  let a := |prp S.world S.aes (S.prober.run (fun pk => apart Pt.law (D.reduce μ A pk)) ())| + S.second
  let δ := (D.simulator Y (unif _) (unif _)).delta (Normal.world (rom (.random (sumLaw In)) Pt.law) _ μ) (fun _ => μ) A
  δ ≤ a + 2 * √(W / 2 ^ 128) + √(W / 2 ^ 256) + (3 * W + 1) / 2 ^ 128 + 1 / 2 ^ 53 ∧ (W ≤ 2 ^ 100 → δ ≤ a + 1 / 2 ^ 12)
/-- **The premise of NamedSecret holds for fresh coins,** at the hashed sets (τ, b, c) of the table with the
degree of the proof. With a nonce of 256 bits the error is below 2^-13 at the work 2^100. With 128 bits it is above 1 at 2^64 requests. -/
def FreshHides : Prop := (∀ (G : Type) (RG : G → Type) (M : Type) [Fintype M] [Nonempty M],
  ∀ x ∈ [(12, 118, 17, 9), (9, 114, 17, 9), (17, 121, 18, 15), (14, 120, 17, 15), (9, 115, 17, 15)],
    ∀ Γ, Γ = Crt.even x.1 x.2.1 → ∀ t (R : Direct RG t) C, Finite R.St → R.Exact C (Size.dm x.2.2.2 + 1) →
    let L := R.lean Γ C x.2.2.2 x.2.2.1 (nonced M x.2.1 x.2.2.2) .fresh 0
    L.QHides (digests (S := L.S) _ _) id rfl true fun _ => freshErr (card M)) ∧
  (∀ W n W', 0 ≤ n → n ≤ 2 ^ 64 → W ≤ 2 ^ 100 → |W'| ≤ 2 ^ 100 → freshErr (2 ^ 256) W n W' ≤ 1 / 2 ^ 13) ∧ ∀ W W', 1 < freshErr (2 ^ 128) W (2 ^ 64) W'
end Vrf.Symmetric.Rows
