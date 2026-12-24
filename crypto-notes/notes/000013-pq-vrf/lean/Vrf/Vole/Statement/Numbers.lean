import Vrf.Vole.Statement.Claims
import Vrf.Vole.Count.Statement.Tree
/-! # Theorems 1 and 2 with the page's numbers

K has 2^128 elements, there are four lines, and salts and digests have 256 bits. N counts all calls. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype

/-- The case of the page: no pads, no further round, and constraints that read no message. -/
structure Rel.Flat {K W P : Type} (R : Rel K W P) : Prop where
  (pads : IsEmpty P) (more : R.more = 0)
  quad : ∀ s m m', R.quad s m = R.quad s m'
  high : ∀ s m m' l l', R.high s m l = R.high s m' l'
/-- The sizes that both theorems share. A challenge has b bits. -/
structure Form.Page (F : Form) (b : ℕ) : Prop where
  (field : card F.G.K = 2 ^ 128) (lines : F.ln = 4) (bits : card F.G.Chal = 2 ^ b) (digest : 2 ^ 256 ≤ card F.z.D)
  inj : Function.Injective F.G.lift
/-- The degree d of the page. -/
def Form.d (F : Form) : ℕ := max 2 (F.dm + 1)
/-- A counter passes with chance at most 2^(b - 128)/d. -/
def Form.Ground (F : Form) (b : ℕ) : Prop := F.d * F.z.num * 2 ^ 128 ≤ 2 ^ b * F.z.den
/-- The bound of Theorem 1, for g further bits. -/
def boundOne (b g d : ℕ) (N : ℝ) : ℝ := N * max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (d / 2 ^ (b + g))) + 7 * N ^ 2 / 2 ^ 256
/-- The bound of Theorem 2. -/
def boundTwo (N : ℝ) : ℝ := 1.03 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256

/-- **Theorem 1** at the page's sizes, for further rounds of error at most 2^-128, and for a list of polynomials that
includes w² + w. If b ≤ 128 and d·2^128 ≤ 2^(b + g), the first term is N/2^128. -/
def WholeAt : Prop := ∀ (F : Whole) (b g : ℕ), F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den → F.z.binds ∨ F.sa.Room (2 ^ 256) →
  2 ^ 256 ≤ card F.Com → F.R.Graded (F.dm + 1) → F.R.Boolean →
  let e := fun q n m : ℕ => boundOne b g F.toForm.d (q + (n + m) * nv F.S F.R)
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
    (F.system U).Extracts Pt.law e) ∧
  (F.R.Flat → ∀ a, (F.system (Outer.fixed (S := F.S) F.R a)).Extracts Pt.law e) ∧
  (b ≤ 128 → F.toForm.d * 2 ^ 128 ≤ 2 ^ (b + g) → ∀ N, 0 ≤ N → boundOne b g F.toForm.d N = N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256)
/-- With commitments of 256 bits, the extractor of Theorem 1 applies to the slim proof. At the density of Theorem 2 the
first term is N/2^128. -/
def LeanLongAt : Prop := ∀ (F : LeanForm) (b g : ℕ), F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den → F.z.binds ∨ F.sa.Room (2 ^ 256) →
  2 ^ 256 ≤ card F.Com → F.R.Graded (F.dm + 1) → F.R.Boolean →
  let e := fun q n m : ℕ => boundOne b g F.toForm.d (q + (n + m) * nv F.S F.R)
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
    (F.system U).Extracts Pt.law e) ∧
  (F.R.Flat → ∀ a, (F.system (Outer.fixed (S := F.S) F.R a)).Extracts Pt.law e) ∧
  (b ≤ 128 → F.toForm.Ground b → ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D →
    U.Carries → (F.system U).Extracts Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R; N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256)

/-- The bound of Theorem 2 holds beside simulated proofs, and for one proof with the verifier's calls counted. -/
def LeanForm.SoundAt (F : LeanForm) : Prop :=
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
    (F.system U).SimSound Pt.law (fun q n m => boundTwo (q + (n + m) * nv F.S F.R)) ∧
    (F.system U).Sound Pt.law fun q => boundTwo (q + nv F.S F.R)) ∧
  (F.R.Flat → F.R.Boolean → ∀ a,
    (F.system (Outer.fixed (S := F.S) F.R a)).SimSound Pt.law (fun q n m => boundTwo (q + (n + m) * nv F.S F.R)) ∧
    (F.system (Outer.fixed (S := F.S) F.R a)).Sound Pt.law fun q => boundTwo (q + nv F.S F.R))
/-- The trees and commitments of a set (τ, b, bytes of a commitment). -/
def LeanForm.Shaped (F : LeanForm) (y : ℕ × ℕ × ℕ) : Prop := F.G.τ = y.1 ∧ card F.Com = 2 ^ (8 * y.2.2) ∧
  ∀ i, F.G.n i + 1 = y.2.1 / y.1 + if i.val < y.2.1 % y.1 then 1 else 0
/-- **Theorem 2**, for any trees with 2^(3B - 512)/6 ≤ 2^-128, and at each set among which lean.price chooses. -/
def LeanAt : Prop := ∀ (F : LeanForm) (b : ℕ), F.toForm.Page b → F.toForm.Ground b → F.z.binds ∨ F.sa.Room (2 ^ 256) → card F.Head = 128 →
  F.R.Graded (F.dm + 1) →
  (∀ x : Fin F.G.τ → ℕ, 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
    (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
    (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i : ℝ)) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ) → F.SoundAt) ∧
  ∀ y ∈ Count.sets, F.Shaped y → F.SoundAt
/-- The test of lean.py, a 64-bit hash below 2^(b - 64) / d, has that density. -/
def Grinds : Prop := ∀ (F : Form) (b : ℕ), 64 ≤ b → F.z.den = 2 ^ 64 → F.z.num = 2 ^ (b - 64) / F.d → F.Ground b
end Vrf.Vole
