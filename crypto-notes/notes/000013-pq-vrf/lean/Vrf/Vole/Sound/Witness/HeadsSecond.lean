import Vrf.Vole.Sound.Witness.Pins
import Vrf.Vole.Sound.Figures
import Vrf.Vole.Sound.Lawful
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole

section
open Classical Common Gadget Fintype
/-- Theorems 1 and 2 with free parameters, and the counts of calls. -/
theorem heads_free :
  (∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  (F.system U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)) ∧
  (∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  (F.system U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)) ∧
  (∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M) ∧
  (∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M) ∧
  (∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε)
  (x : Fin F.G.τ → ℕ), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → U.Dooms D → U.Carries →
  card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) → (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ 2 ^ 256 →
  (F.system U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
    N * (roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + 1.02 / 2 ^ 134) + 7 * N ^ 2 / M) ∧
  (∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    nc F.R q n m * roundErr F.S F.z (card F.G.Chal) ε + 7 * (q + (n + m) * nv F.S F.R) ^ 2 / M) ∧
  (∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    nc F.R q n m * roundErr F.S F.z (card F.G.Chal) ε + 7 * (q + (n + m) * nv F.S F.R) ^ 2 / M) ∧
  (∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε)
  (x : Fin F.G.τ → ℕ), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → U.Dooms D → U.Carries →
  card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) → (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D →
  (F.system U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
    nc F.R q n m * roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + N / 2 ^ 134 + 6 * N ^ 2 / M) :=
  ⟨leanLawful,
    wholeLawful,
    wholeExtracts,
    leanExtracts,
    leanSound,
    wholeExtractsSharp,
    leanExtractsSharp,
    leanSoundSharp⟩
/-- The same with the numbers of the page. -/
theorem heads_page :
  (∀ (F : Whole) (b g : ℕ), F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den → F.z.binds ∨ F.sa.Room (2 ^ 256) →
  2 ^ 256 ≤ card F.Com → F.R.Graded (F.dm + 1) → F.R.Boolean →
  let e := fun q n m : ℕ => boundOne b g F.toForm.d (q + (n + m) * nv F.S F.R)
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
    (F.system U).Extracts Pt.law e) ∧
  (F.R.Flat → ∀ a, (F.system (Outer.fixed (S := F.S) F.R a)).Extracts Pt.law e) ∧
  (b ≤ 128 → F.toForm.d * 2 ^ 128 ≤ 2 ^ (b + g) → ∀ N, 0 ≤ N → boundOne b g F.toForm.d N = N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256)) ∧
  (∀ (F : LeanForm) (b g : ℕ), F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den → F.z.binds ∨ F.sa.Room (2 ^ 256) →
  2 ^ 256 ≤ card F.Com → F.R.Graded (F.dm + 1) → F.R.Boolean →
  let e := fun q n m : ℕ => boundOne b g F.toForm.d (q + (n + m) * nv F.S F.R)
  (∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
    (F.system U).Extracts Pt.law e) ∧
  (F.R.Flat → ∀ a, (F.system (Outer.fixed (S := F.S) F.R a)).Extracts Pt.law e) ∧
  (b ≤ 128 → F.toForm.Ground b → ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D →
    U.Carries → (F.system U).Extracts Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R; N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256)) ∧
  (∀ (F : LeanForm) (b : ℕ), F.toForm.Page b → F.toForm.Ground b → F.z.binds ∨ F.sa.Room (2 ^ 256) → card F.Head = 128 →
  F.R.Graded (F.dm + 1) →
  (∀ x : Fin F.G.τ → ℕ, 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
    (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
    (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i : ℝ)) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ) → F.SoundAt) ∧
  ∀ y ∈ Count.sets, F.Shaped y → F.SoundAt) ∧
  (∀ (F : Form) (b : ℕ), 64 ≤ b → F.z.den = 2 ^ 64 → F.z.num = 2 ^ (b - 64) / F.d → F.Ground b) :=
  ⟨theorem1,
    theorem1_lean,
    theorem2,
    grinds⟩
/-- Terms and conditions that these claims name. -/
theorem terms_page :
  (∀ (F : LeanForm), F.SoundAt ↔
  ((∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
    (F.system U).SimSound Pt.law (fun q n m => boundTwo (q + (n + m) * nv F.S F.R)) ∧
    (F.system U).Sound Pt.law fun q => boundTwo (q + nv F.S F.R)) ∧
  (F.R.Flat → F.R.Boolean → ∀ a,
    (F.system (Outer.fixed (S := F.S) F.R a)).SimSound Pt.law (fun q n m => boundTwo (q + (n + m) * nv F.S F.R)) ∧
    (F.system (Outer.fixed (S := F.S) F.R a)).Sound Pt.law fun q => boundTwo (q + nv F.S F.R)))) ∧
  (∀ (F : LeanForm) (y : ℕ × ℕ × ℕ), F.Shaped y ↔
  (F.G.τ = y.1 ∧ card F.Com = 2 ^ (8 * y.2.2) ∧
  ∀ i, F.G.n i + 1 = y.2.1 / y.1 + if i.val < y.2.1 % y.1 then 1 else 0)) ∧
  (∀ (F : Form), F.d =
  (max 2 (F.dm + 1) : ℕ)) ∧
  (∀ (F : Form) (b : ℕ), F.Ground b ↔
  (F.d * F.z.num * 2 ^ 128 ≤ 2 ^ b * F.z.den)) ∧
  (∀ (b g d : ℕ) (N : ℝ), boundOne b g d N =
  (N * max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (d / 2 ^ (b + g))) + 7 * N ^ 2 / 2 ^ 256 : ℝ)) ∧
  (∀ (L C x : ℝ), Margin L C x ↔
  (
  let μ := L * 2 ^ 127 / C
  μ < x ∧ Real.exp (-μ) * (Real.exp 1 * μ / x) ^ x ≤ 2 ^ (-268 : ℝ) / (2 * L))) ∧
  (∀ (F : Form) b, card F.G.K = 2 ^ 128 → F.ln = 4 → card F.G.Chal = 2 ^ b → 2 ^ 256 ≤ card F.z.D → Function.Injective F.G.lift →
    F.Page b) ∧
  (∀ (K W P : Type) (R : Rel K W P), IsEmpty P → R.more = 0 → (∀ s m m', R.quad s m = R.quad s m') →
    (∀ s m m' l l', R.high s m l = R.high s m' l') → R.Flat) ∧
  (∀ (St Sent Salt : Type) [Fintype Salt] e M, (Salting.direct e : Salting St Sent Salt).Room M) ∧
  (∀ (St Sent Salt : Type) [Fintype Salt] (M : ℝ), (Salting.hashed : Salting St Sent Salt).Room M ↔ M ≤ card Salt) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    fun _ _ a b c d e => ⟨a, b, c, d, e⟩,
    fun _ _ _ _ a b c d => ⟨a, b, c, d⟩,
    fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => .rfl⟩
end

section
open Classical Common Gadget Fintype
variable (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes)
/-- The bounds on calls, with further rounds too. -/
theorem terms_calls :
  (nv S R =
  (4 * ∑ i, 2 ^ (S.n i + 1) + 2 * card S.E + 2 * R.more + 16 : ℕ)) ∧
  (np S R z =
  (nv S R + 2 * z.counters : ℕ)) :=
  ⟨rfl,
    rfl⟩
end

section
open Classical Polynomial
variable {K W P : Type} [Field K] [Algebra F2 K] (R : Rel K W P) {ε : ℝ} (D : R.Doom ε)
/-- What is asked of constraints and of rounds. -/
theorem terms_rel :
  (∀ (x : R.St × R.Say) (w : Bits W), R.Holds x w ↔
  (∀ u, (∀ k, R.quad x.1 x.2.1 k (up w u) = 0) ∧
  ∀ l : List R.Ch, l.length = R.more + 1 → ∀ k, R.high x.1 x.2.1 (R.said (x.2.2 u) l) k (up w u) = 0)) ∧
  (∀ (s : R.St) (m : R.M0) (c : R.Ch) (a : R.Msg) (x : W ⊕ P → K), D.Fails s m c a x ↔
  ((∃ k, R.quad s m k x ≠ 0) ∨ D.doomed s m x [(c, a)])) ∧
  (∀ (s : R.St) (m : R.M0) (a : R.Msg), D.False s m a ↔
  (∀ c x, D.Fails s m c a x)) ∧
  (R.Boolean ↔
  (∀ s m l x, (∀ k, R.quad s m k x = 0) → (∀ k, R.high s m l k x = 0) → ∀ i, x (.inl i) ^ 2 = x (.inl i))) ∧
  (∀ d, (∀ s m k, LineDeg 2 (R.quad s m k)) → (∀ s m l k, LineDeg d (R.high s m l k)) → R.Graded d) ∧
  (∀ d (φ : (W → K) → K), LineDeg d φ ↔ ∀ w v, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, φ (w + t • v) = p.eval t) ∧
  (∀ doomed : R.St → R.M0 → (W ⊕ P → K) → List (R.Ch × R.Msg) → Prop, (∀ s m x l, doomed s m x l → 0 < l.length → l.length ≤ R.more →
    (Nat.card {c // ∃ a, ¬ doomed s m x ((c, a) :: l)} : ℝ) ≤ ε * Fintype.card R.Ch) →
    (∀ s m x l, doomed s m x l → l.length = R.more + 1 → ∃ k, R.high s m l k x ≠ 0) → ∃ D : R.Doom ε, D.doomed = doomed) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    .rfl,
    fun _ a b => ⟨a, b⟩,
    fun _ _ => .rfl,
    fun d a b => ⟨⟨d, a, b⟩, rfl⟩⟩
end

section
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
/-- What is asked of a relation on top of the constraints. In both forms of message a string is read as it is. -/
theorem terms_outer :
  (∀ {St W K : Type} (U : Outer R St W K), U.Honest ↔
  (∀ s w, U.rel s w → ∀ y ∈ (U.wit s w).support, R.Holds (U.st s, y.2) y.1)) ∧
  (∀ {St W K : Type} (U : Outer R St W K) {ε : ℝ} (D : R.Doom ε), U.Reads D ↔
  (∀ s m c a l w u, U.fits s a → ¬ D.Fails (U.st s) m c a (up w u) → ∃ w' ∈ U.read s m c a l w, U.rel s w')) ∧
  (∀ {St W K : Type} (U : Outer R St W K) {ε : ℝ} (D : R.Doom ε), U.Dooms D ↔
  (∀ s, (¬ ∃ w, U.rel s w) → ∀ m a, U.fits s a → D.False (U.st s) m a)) ∧
  (∀ {St W K : Type} (U : Outer R St W K), U.Carries ↔
  ((∀ s w, ∀ y ∈ (U.wit s w).support, ∀ u c, U.fits s (y.2.2 u [c])) ∧ ∀ s, ∀ y ∈ (U.fake s).support, ∀ u c, U.fits s (y.2 u [c]))) ∧
  (∀ a s m c x l w, (Outer.fixed R a).read s m c x l w = some w ∧ (Outer.fixed R a).fits s x ∧ (Outer.fixed R a).st s = s) ∧
  (∀ s m c x l w, (Outer.leak R).read s m c x l w = some w ∧ (Outer.leak R).fits s x ∧ (Outer.leak R).st s = s.1) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    fun _ _ _ _ _ _ _ => ⟨rfl, trivial, rfl⟩,
    fun _ _ _ _ _ _ => ⟨rfl, trivial, rfl⟩⟩
end
end Vrf.Vole
