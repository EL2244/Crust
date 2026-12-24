import Vrf.Symmetric.Rows.Statement.QuantumFigures
import Vrf.Symmetric.Rows.Statement.QuantumServed
import Vrf.Symmetric.Statement.NamedKeyed
/-! # Rows whose hashes see (pk, x, y), with a key for the coins -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype AsconVrf
open Common hiding right
open Nizk (rom)

/-- The verifier of Direct.hashed, and its prover under the owner's key for coins. -/
@[reducible] def Direct.namedKeyed {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (Γ : Gadget) (C : Circuit Γ.K R.St (128 + t)) (d c : ℕ)
    (z : Sizes) (co : Coins z.Key z.Sent) (y₀ : R.Val) :
    (R.told Γ C d c z co .hashed (digests (S := (R.lean Γ C d c z co 0).S) _ _) id rfl y₀).Named :=
  { P := _, rel := _, Γ := R.leanSystem Γ C d c z co, J := hashedSubjects, rc := dress
    prove := fun k s => namedUnder (R.lean Γ C d c z co 0) Stmt.name k.2 (s, (), fun _ _ => ()) }
/-- **The VRF whose hashes see (pk, x, y),** where each owner has a key for its coins and a point makes k calls. -/
def KeyedSecret : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] (t : ℕ) (R : Direct RG t) Γ C d c z co y₀
  (E : Env G RG) one ε ω η (ρ : ℝ) k, R.Exact C (Size.dm d + 1) → R.Opens → Quantum.Tabled E all → 0 ≤ ρ → Spread η ρ →
  (∀ pk x, Law.Calls all (R.point pk x) k) → let N := R.namedKeyed Γ C d c z co y₀; let L := R.lean Γ C d c z co 0
  L.QHides (digests (S := L.S) _ _) id rfl one ε →
  ∀ μ (A : (N.outputs Cipher.Dg).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
  let W := work q l h
  (N.simulator _ ω η).Still (fun _ => μ) (max (k + 1) 3) ∧ (N.simulator _ ω η).delta (Normal.world (rom E Pt.law) _ μ) (fun _ => μ) A ≤
    ε L.faker.stuck W n (work q l (h + n + 1)) + R.zero E + (R.frame _).keyed.telling (rom E Pt.law) ω η (N.reduce μ A) + √(W * ρ)
/-- The verifier is that of Direct.hashed, and the prover takes the owner's key for its coins. -/
def KeyedVerifier : Prop := ∀ (G : Type) (RG : G → Type) (t : ℕ) (R : Direct RG t) Γ C d c z co y₀, let N := R.namedKeyed Γ C d c z co y₀
  (N.scheme.hashed Cipher.Dg).toVerifier = (R.hashed Γ C d c z co).toVerifier ∧
  ∀ k s w, N.prove k s w = namedUnder (R.lean Γ C d c z co 0) Stmt.name k.2 (s, (), fun _ _ => ()) w
/-- **The reduction of KeyedSecret lifts,** with the counts of RowsLift for named hashes. -/
def KeyedLift : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] t (R : Direct RG t) Γ C d c z co y₀ o r w k,
  R.Exact C (Size.dm d + 1) → R.Opens → R.Costs o r w → (∀ pk x, Law.Calls all (R.point pk x) k) → w ≤ 1 →
  let N := R.namedKeyed Γ C d c z co y₀
  ∀ μ (A : (N.outputs Cipher.Dg).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
    Lifted (R.frame _) (N.reduce μ A) o q l h (2 * r + (1 + w) * n + h) n
/-- Salts, digests and keys for coins of 256 bits, labels that cover the commitments, and nothing sent for the salt. -/
@[reducible] def unsent (b d : ℕ) : Sizes := { nonced Unit b d with Key := Cipher.Dg, finKey := inferInstance, neKey := inferInstance }
/-- The error of hiding with digests and keyed coins. -/
def keyedErr (W n W' : ℝ) : ℝ := √(W / 2 ^ 128) + 2 * √(W / 2 ^ 252) + √(W / 2 ^ 256) + 12 * √(W * n / 2 ^ 256) +
  (4 * W' ^ 2 + 12 * n ^ 2) / 2 ^ 256 + 2 * n / 2 ^ 700 + 1 / 2 ^ 128
/-- **The premise of KeyedSecret holds for keyed coins,** at the hashed sets (τ, b, c) of the table with the degree of the proof.
The error is below 2^-13 at the work 2^100. -/
def KeyedHides : Prop := (∀ (G : Type) (RG : G → Type),
  ∀ x ∈ [(12, 118, 17, 9), (9, 114, 17, 9), (17, 121, 18, 15), (14, 120, 17, 15), (9, 115, 17, 15)],
    ∀ Γ, Γ = Crt.even x.1 x.2.1 → ∀ t (R : Direct RG t) C κ, Finite R.St → R.Exact C (Size.dm x.2.2.2 + 1) →
    let L := R.lean Γ C x.2.2.2 x.2.2.1 (unsent x.2.1 x.2.2.2) (.keyed () κ) 0
    L.QHides (digests (S := L.S) _ _) id rfl true fun _ => keyedErr) ∧
  ∀ W n W', 0 ≤ n → n ≤ 2 ^ 64 → W ≤ 2 ^ 100 → |W'| ≤ 2 ^ 100 → keyedErr W n W' ≤ 1 / 2 ^ 13
end Vrf.Symmetric.Rows
