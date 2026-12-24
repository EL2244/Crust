import Vrf.Vole.Statement.Claims
/-! # Theorems 1 and 2 with a finer count

Only calls for challenges and for the digests that follow them can bring a lucky challenge. A simulated proof makes
2 more + 4 such calls and a check 2 more + 6. All q calls of the adversary count, and all calls count in the other terms. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype

/-- The calls that pay for lucky challenges. -/
def nc {K W P : Type} (R : Rel K W P) (q n m : ℕ) : ℝ := q + n * (2 * R.more + 4) + m * (2 * R.more + 6)
def WholeExtractsSharp : Prop := ∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    nc F.R q n m * roundErr F.S F.z (card F.G.Chal) ε + 7 * (q + (n + m) * nv F.S F.R) ^ 2 / M
def LeanExtractsSharp : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    nc F.R q n m * roundErr F.S F.z (card F.G.Chal) ε + 7 * (q + (n + m) * nv F.S F.R) ^ 2 / M
/-- Bad salts and ambiguous twigs are charged to all calls. -/
def LeanSoundSharp : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε)
  (x : Fin F.G.τ → ℕ), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → U.Dooms D → U.Carries →
  card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) → (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D →
  (F.system U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
    nc F.R q n m * roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + N / 2 ^ 134 + 6 * N ^ 2 / M
end Vrf.Vole
