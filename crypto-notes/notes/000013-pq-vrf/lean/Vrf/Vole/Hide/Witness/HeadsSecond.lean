import Vrf.Vole.Hide.Main
/-! # Pins for Theorem 3 and for fresh strings: the reduction and the claims, written out -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {St W K G Z : Type} {RG : G → Type} {V : Z → Type}

/-- The reduction for fresh strings passes queries and side calls on, and numbers the valid requests. -/
theorem numberingSpelled {P α : Type} (U : Outer R St W K) (B : Asker RG V St W P α) (g : G) (z : Z) s w (k : ℕ) (η : ℝ) :
    U.numbering B = Prod.fst <$> B.serve U.numberHost 0 ∧
    U.numberHost (P := P) (V := V) (.other g) k = (·, k) <$> call (R := Ask.Reply RG V P) (Ask.other g) ∧
    U.numberHost (P := P) (RG := RG) (.hash z) k = (·, k) <$> call (R := Ask.Reply RG V P) (Ask.hash z) ∧
    U.numberHost (P := P) (RG := RG) (V := V) (.prove s w) k = (if U.rel s w then sample (U.wit s w) >>= fun y =>
      (·, k + 1) <$> call (R := Ask.Reply RG V P) (Ask.prove (k, U.st s, y.2) y.1) else pure (none, k)) ∧
    (U.Offset ↔ ∀ s w, U.rel s w → ∀ y ∈ (U.wit s w).support, Nonempty S.E → S.cut y.1 ≠ 0) ∧
    (U.Spread η ↔ ∀ s w, U.rel s w → ∀ a c,
      (U.wit s w).toOuterMeasure {y | y.2 = a ∧ S.cut y.1 = c} ≤ .ofReal η * (U.wit s w).toOuterMeasure {y | y.2 = a}) :=
  ⟨rfl, rfl, rfl, rfl, .rfl, .rfl⟩
/-- A fresh string gives zero knowledge at t q η, in each environment and from each bound on the numbered form. -/
theorem freshSpelled (O : Ops R Z V) (F : Faker O) (U : Outer R St W K) (once : Prop) (t : ℕ) (η : ℝ) (a : ¬ once) (b : U.Honest)
    (c : U.Padded) (d : U.Offset) (e : 0 ≤ η) (f : U.Spread η) (B : Asker RG V St W (Proof O) Prop) (q n : ℕ) (hB : B.Fits q n) :
    let Γ := O.system F U once t; let Γ₀ := O.system F (Outer.numbered R).hiding once t
    (U.numbering B).Fits q n ∧ (∀ E, Γ.zk E B ≤ max (Γ₀.slack E (U.numbering B)) (Γ₀.slack E (U.numbering (Not <$> B))) + t * q * η) ∧
      ∀ ν ε E, Γ₀.Hides ν ε → Γ.zk (rom E ν) B ≤ ε q n + t * q * η :=
  zkOfFresh S R Z V O F St W K U once t η a b c d e f G RG B q n hB
/-- Theorem 3 at the page's numbers, for each adversary with q queries and n requests, with one guess a query. -/
theorem atSpelled (F : LeanForm) (U : Outer (S := F.S) F.R St W K) x a r (b d : ℕ) (h : U.Direct x a) (ex : F.G.Exact)
    (gr : F.R.Graded (F.dm + 1)) (co : F.co = .derived r) (t : F.t = 1) (sa : F.sa.Room (2 ^ 256)) (hD : card F.z.D = 2 ^ 256)
    (hC : 2 ^ 256 ≤ card F.Com ^ F.G.τ) (b1 : 109 ≤ b) (b2 : b ≤ 128) (d1 : 0 < d) (d2 : d ≤ 9) (ch : card F.G.Chal = 2 ^ b)
    (c1 : F.z.counters = 2 ^ 32) (c2 : F.z.num = 2 ^ (b - 64) / d) (c3 : F.z.den = 2 ^ 64) (E : Env G RG) B (q n : ℕ) (hB : B.Fits q n) :
    (F.system U).slack (rom E Pt.law) B ≤ n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256 ∧
      ∀ u z, ((F.system U).guess u z).length ≤ 1 :=
  have k := leanHidesAt F St W K U x a r b d h ex gr co t sa hD hC b1 b2 d1 d2 ch c1 c2 c3
  ⟨k.1 G RG E B q n hB, k.2⟩
/-- Theorem 3 with free parameters, in both forms. -/
theorem directSpelled (M : ℝ) (m : 0 < M) (E : Env G RG) (q n : ℕ) :
    (∀ (F : LeanForm) (U : Outer (S := F.S) F.R St W K) x a B, U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
      Apart F.sa F.co (2 ^ card F.Head) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ → B.Fits q n → (F.system U).slack (rom E Pt.law) B ≤
        shared F.co n F.t + n * F.faker.stuck + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M) ∧
    ∀ (F : Whole) (U : Outer (S := F.S) F.R St W K) x a B, U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
      Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ → B.Fits q n →
      (F.system U).slack (rom E Pt.law) B ≤
        F.t * q / card F.Seed + shared F.co n F.t + n * F.faker.stuck + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M :=
  ⟨fun F U x a B h1 h2 h3 h4 h5 h6 h7 h8 => leanHidesDirect F St W K U x a M h1 h2 h3 h4 h5 m h6 h7 h8 G RG E B q n,
    fun F U x a B h1 h2 h3 h4 h5 h6 h7 h8 => wholeHidesDirect F St W K U x a M h1 h2 h3 h4 h5 m h6 h7 h8 G RG E B q n⟩
end Vrf.Vole.Witness
