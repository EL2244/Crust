import Vrf.Vole.Endings.Main
import Vrf.Vole.Endings.Running
import Vrf.Vole.Endings.Hide
import Vrf.Vole.Endings.Complete
import Vrf.Vole.Sound.Lawful
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole

section
open Classical Common Gadget Shape Fintype
/-- Counts, soundness and completeness for each ending. -/
theorem heads_endings :
  ((∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K), F.systemAt .plain U = F.system U) ∧
  ∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K), F.systemAt .plain U = F.system U) ∧
  ((∀ (F : LeanForm) μ (St W K : Type) (U : Outer (S := F.S) F.R St W K),
    (F.systemAt μ U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)) ∧
  ∀ (F : Whole) μ (St W K : Type) (U : Outer (S := F.S) F.R St W K),
    (F.systemAt μ U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)) ∧
  (∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ)
  (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.systemAt μ U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M) ∧
  (∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ)
  (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.systemAt μ U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M) ∧
  (∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ)
  (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → U.Dooms D →
  U.Carries → card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
  (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) → 0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D →
  (F.systemAt μ U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
    N * (roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + 1.02 / 2 ^ 134) + 7 * N ^ 2 / M) ∧
  (∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  μ.Ok (S := F.S) F.R → F.G.Exact → F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
  (F.systemAt μ U).Complete Pt.law (stall F.z (portion (μ.Valid fun _ => True)))) ∧
  (∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  μ.Ok (S := F.S) F.R → F.G.Exact → F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
  (F.systemAt μ U).Complete Pt.law (stall F.z (portion (μ.Valid (Fits F.G F.tree F.cap))))) ∧
  ((∀ (F : LeanForm) (μ : Ending F.X) e (St W K : Type) (U : Outer (S := F.S) F.R St W K) A once t, μ.Ok (S := F.S) F.R → F.G.Exact →
    F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
    (μ.system (F.runsAt μ e) A U once t).Complete Pt.law (stall F.z (portion (μ.Valid fun _ => True)))) ∧
  ∀ (F : Whole) (μ : Ending F.X) e (St W K : Type) (U : Outer (S := F.S) F.R St W K) A once t, μ.Ok (S := F.S) F.R → F.G.Exact →
    F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
    (μ.system (F.runsAt μ e) A U once t).Complete Pt.law (stall F.z (portion (μ.Valid (Fits F.G F.tree F.cap))))) ∧
  (∀ (S : Shape) (X : Space (S := S)) (μ : Ending X) (short : S.Chal → Prop), X.num ≤ X.den →
  portion (μ.Valid short) = X.num / X.den * portion fun c => μ.takes c ∧ short c) ∧
  ((∀ (F : LeanForm) μ, (F.fakerAt μ).stuck = (1 - portion (μ.Valid fun _ => True)) ^ F.z.counters) ∧
  ∀ (F : Whole) μ, (F.fakerAt μ).stuck = (1 - portion (μ.Valid (Fits F.G F.tree F.cap))) ^ F.z.counters) ∧
  (∀ P : Cipher.Params, P.dm = 0 → P.nh = 0 → P.G.Exact → P.R.Graded 1 → (Cipher.opsTwo P).Accepts) ∧
  (∀ (P : Cipher.Params) (St W K : Type) (U : Outer P.R St W K) F once t,
  P.dm = 0 → P.nh = 0 → P.G.Exact → P.R.Graded 1 → U.Honest → U.Carries → P.thr ≤ 2 ^ 64 →
  ∀ (Q : Type) (RQ : Q → Type) (E : Env Q RQ) (B : Nizk.World RQ (Cipher.V P) (St × W)),
    ((Cipher.opsTwo P).system F U once t).incomplete (Core.beside E (Cipher.ideal P)) B ≤
      2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32) :=
  ⟨endPlain,
    endLawful,
    wholeEndExtracts,
    leanEndExtracts,
    leanEndSound,
    leanEndComplete,
    wholeEndComplete,
    endRunComplete,
    endValid,
    endStuck,
    cipherTwoAccepts,
    cipherTwoComplete⟩
/-- Hiding for each ending. -/
theorem heads_endHides :
  (∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ),
  μ.Ok (S := F.S) F.R → U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (2 ^ card F.Head) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.systemAt μ U).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R; shared F.co n F.t + n * (F.fakerAt μ).stuck + 4 * N ^ 2 / M) ∧
  (∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ),
  μ.Ok (S := F.S) F.R → U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.systemAt μ U).Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv F.S F.R
    F.t * q / card F.Seed + shared F.co n F.t + n * (F.fakerAt μ).stuck + 4 * N ^ 2 / M) ∧
  (∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ) r,
  μ.Ok (S := F.S) F.R → U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co = .derived r → F.sa = .hashed → F.z.binds →
  0 < F.t → 0 < M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.systemAt μ U).Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv F.S F.R
    3 * F.t * N / min (2 ^ card F.Tail) (card F.Seed : ℝ) + (q + n).choose (F.t + 1) / card F.z.Salt ^ F.t +
      n * (F.fakerAt μ).stuck + 4 * N ^ 2 / M) :=
  ⟨leanEndHides,
    wholeEndHides,
    wholeEndHidesShort⟩
/-- The numbers of the page, and the list refSets. -/
theorem heads_endAt :
  (∀ (F : Whole) (b g k : ℕ) (e : Fin F.z.num ≃ Fin k × F.G.Chal), F.toForm.Page b → F.z.num = 2 ^ 128 →
  F.z.den = 2 ^ (128 + g) → F.z.binds ∨ F.sa.Room (2 ^ 256) → 2 ^ 256 ≤ card F.Com → F.dm < 2 ^ 126 → F.R.Graded (F.dm + 1) → F.R.Boolean →
  let ε := fun q n m : ℕ => boundOne b g F.toForm.d (q + (n + m) * nv F.S F.R)
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
    (F.systemAt (.one k e) U).Extracts Pt.law ε) ∧
  (F.R.Flat → ∀ a, (F.systemAt (.one k e) (Outer.fixed (S := F.S) F.R a)).Extracts Pt.law ε) ∧
  ((b, g, F.toForm.d) ∈ refSets → ∀ N, 0 ≤ N → boundOne b g F.toForm.d N ≤ 2.25 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256)) ∧
  (∀ (F : LeanForm) (b : ℕ), IsEmpty F.R.NH → F.dm = 0 → F.toForm.Page b → F.toForm.Ground b →
  F.z.binds ∨ F.sa.Room (2 ^ 256) → card F.Head = 128 → F.R.Graded (F.dm + 1) → ∀ y ∈ Count.sets, F.Shaped y →
  let ε := fun N : ℝ => 1.03 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
    (F.systemAt .two U).SimSound Pt.law (fun q n m => ε (q + (n + m) * nv F.S F.R)) ∧
    (F.systemAt .two U).Sound Pt.law fun q => ε (q + nv F.S F.R)) ∧
  (F.R.Flat → F.R.Boolean → ∀ a,
    (F.systemAt .two (Outer.fixed (S := F.S) F.R a)).SimSound Pt.law (fun q n m => ε (q + (n + m) * nv F.S F.R)) ∧
    (F.systemAt .two (Outer.fixed (S := F.S) F.R a)).Sound Pt.law fun q => ε (q + nv F.S F.R))) ∧
  (∀ (F : LeanForm) (b : ℕ) (St W K : Type) (U : Outer (S := F.S) F.R St W K), IsEmpty F.R.NH → F.dm = 0 →
  F.G.Exact → F.R.Graded (F.dm + 1) → card F.z.D = 2 ^ 256 → 109 ≤ b → b ≤ 128 → card F.G.Chal = 2 ^ b →
  F.z.counters = 2 ^ 32 → F.z.num = 2 ^ (b - 64) / 2 → F.z.den = 2 ^ 64 →
  (U.Honest → U.Carries → (F.systemAt .two U).Complete Pt.law fun _ => 1 / 2 ^ 1044) ∧
  ∀ x a r, U.Direct x a → F.co = .derived r → F.t = 1 → F.sa.Room (2 ^ 256) → 2 ^ 256 ≤ card F.Com ^ F.G.τ →
    (F.systemAt .two U).Hides Pt.law fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256) ∧
  (refSets =
  ([(128, 0, 2), (121, 9, 9), (121, 10, 15)] : List (ℕ × ℕ × ℕ))) :=
  ⟨wholeOneAt,
    leanTwoAt,
    leanTwoFigures,
    rfl⟩
end

section
open Classical Common Gadget Shape Fintype Ending
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X)
/-- What each ending asks and takes. -/
theorem terms_endings :
  (μ.Ok R ↔ ((μ matches .two | .least ..) → IsEmpty R.NH ∧ S.dm = 0) ∧ (μ matches .one .. → 2 * max 2 (S.dm + 1) < card S.K)) ∧
  (∀ c, μ.takes c ↔ μ matches .one .. ∨ c ≠ 0) ∧
  (∀ (short : S.Chal → Prop) (y : Fin X.den × S.Chal), μ.Valid short y ↔
  (y.1.val < X.num ∧ μ.takes (μ.chal y) ∧ short (μ.chal y))) :=
  ⟨by cases μ <;> simp [Ending.Ok],
    fun _ => by cases μ <;> simp [Ending.takes],
    by intros; rfl⟩
end
end Vrf.Vole
