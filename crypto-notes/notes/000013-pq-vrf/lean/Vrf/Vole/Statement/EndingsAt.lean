import Vrf.Vole.Statement.Endings
/-! # The endings of the references, with the page's numbers -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype

/-- The challenge bits, the ground bits and the degree at the sets that crtmask.price chooses at the small preset, for a bare
key, for Ascon and for the AES designs. ref.py runs the second. -/
def refSets : List (ℕ × ℕ × ℕ) := [(128, 0, 2), (121, 9, 9), (121, 10, 15)]
/-- **Theorem 1** with the challenges of ref.py: one hash of 128 + g bits, whose top g bits are zero and which gives Δ, also Δ = 0.
At these sets the first term is at most 2.25 N/2^128. -/
def WholeOneAt : Prop := ∀ (F : Whole) (b g k : ℕ) (e : Fin F.z.num ≃ Fin k × F.G.Chal), F.toForm.Page b → F.z.num = 2 ^ 128 →
  F.z.den = 2 ^ (128 + g) → F.z.binds ∨ F.sa.Room (2 ^ 256) → 2 ^ 256 ≤ card F.Com → F.dm < 2 ^ 126 → F.R.Graded (F.dm + 1) → F.R.Boolean →
  let ε := fun q n m : ℕ => boundOne b g F.toForm.d (q + (n + m) * nv F.S F.R)
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
    (F.systemAt (.one k e) U).Extracts Pt.law ε) ∧
  (F.R.Flat → ∀ a, (F.systemAt (.one k e) (Outer.fixed (S := F.S) F.R a)).Extracts Pt.law ε) ∧
  ((b, g, F.toForm.d) ∈ refSets → ∀ N, 0 ≤ N → boundOne b g F.toForm.d N ≤ 2.25 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256)
/-- **Theorem 2** at degree 2 with no third hash, at each set among which lean.price chooses. -/
def LeanTwoAt : Prop := ∀ (F : LeanForm) (b : ℕ), IsEmpty F.R.NH → F.dm = 0 → F.toForm.Page b → F.toForm.Ground b →
  F.z.binds ∨ F.sa.Room (2 ^ 256) → card F.Head = 128 → F.R.Graded (F.dm + 1) → ∀ y ∈ Count.sets, F.Shaped y →
  let ε := fun N : ℝ => 1.03 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
    (F.systemAt .two U).SimSound Pt.law (fun q n m => ε (q + (n + m) * nv F.S F.R)) ∧
    (F.systemAt .two U).Sound Pt.law fun q => ε (q + nv F.S F.R)) ∧
  (F.R.Flat → F.R.Boolean → ∀ a,
    (F.systemAt .two (Outer.fixed (S := F.S) F.R a)).SimSound Pt.law (fun q n m => ε (q + (n + m) * nv F.S F.R)) ∧
    (F.systemAt .two (Outer.fixed (S := F.S) F.R a)).Sound Pt.law fun q => ε (q + nv F.S F.R))
/-- Completeness and **Theorem 3** in the same form, with the counters of lean.py and b ≥ 109. -/
def LeanTwoFigures : Prop := ∀ (F : LeanForm) (b : ℕ) (St W K : Type) (U : Outer (S := F.S) F.R St W K), IsEmpty F.R.NH → F.dm = 0 →
  F.G.Exact → F.R.Graded (F.dm + 1) → card F.z.D = 2 ^ 256 → 109 ≤ b → b ≤ 128 → card F.G.Chal = 2 ^ b →
  F.z.counters = 2 ^ 32 → F.z.num = 2 ^ (b - 64) / 2 → F.z.den = 2 ^ 64 →
  (U.Honest → U.Carries → (F.systemAt .two U).Complete Pt.law fun _ => 1 / 2 ^ 1044) ∧
  ∀ x a r, U.Direct x a → F.co = .derived r → F.t = 1 → F.sa.Room (2 ^ 256) → 2 ^ 256 ≤ card F.Com ^ F.G.τ →
    (F.systemAt .two U).Hides Pt.law fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256
end Vrf.Vole
