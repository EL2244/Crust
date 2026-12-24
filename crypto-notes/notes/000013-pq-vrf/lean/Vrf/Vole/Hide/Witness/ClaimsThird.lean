import Vrf.Vole.Hide.Main
/-! # Pins: Theorem 3 for messages in the statement, and the terms that it names, written out -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Nizk Fintype

/-- Theorem 3 for the slim proof, on one tree, and with a short hashed salt, for each adversary with q queries and n requests. -/
theorem leakSpelled {G : Type} {RG : G → Type} (E : Env G RG) (M : ℝ) (m : 0 < M) (q n : ℕ) :
    (∀ (F : LeanForm) B, F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
      Apart F.sa F.co (2 ^ card F.Head) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ → B.Fits q n →
      (F.system (Outer.leak (S := F.S) F.R).hiding).slack (rom E Pt.law) B ≤
        shared F.co n F.t + n * F.faker.stuck + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M) ∧
    (∀ (F : Whole) B, F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
      Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ → B.Fits q n →
      (F.system (Outer.leak (S := F.S) F.R).hiding).slack (rom E Pt.law) B ≤
        F.t * q / card F.Seed + shared F.co n F.t + n * F.faker.stuck + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M) ∧
    ∀ (F : Whole) r B, F.G.Exact → F.R.Graded (F.dm + 1) → F.co = .derived r → F.sa = .hashed → F.z.binds → 0 < F.t →
      M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ → B.Fits q n →
      (F.system (Outer.leak (S := F.S) F.R).hiding).slack (rom E Pt.law) B ≤
        3 * F.t * (q + 2 * n * nv F.S F.R : ℝ) / min (2 ^ card F.Tail) (card F.Seed : ℝ) +
          (q + n).choose (F.t + 1) / card F.z.Salt ^ F.t + n * F.faker.stuck + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M :=
  ⟨fun F B h1 h2 h3 h4 h5 h6 h7 => leanHides F M h1 h2 h3 h4 m h5 h6 h7 G RG E B q n,
    fun F B h1 h2 h3 h4 h5 h6 h7 => wholeHides F M h1 h2 h3 h4 m h5 h6 h7 G RG E B q n,
    fun F r B h1 h2 h3 h4 h5 h6 h7 h8 => wholeHidesShort F M r h1 h2 h3 h4 h5 h6 m h7 h8 G RG E B q n⟩
/-- Fresh and derived coins have no key, what keeps proofs apart in each case, and the term for shared salts. -/
theorem apartSpelled {St Key Sent Salt : Type} [Fintype Sent] [Fintype Salt] (sa : Salting St Sent Salt) (L M : ℝ) (n t : ℕ) r e e' :
    (Coins.fresh : Coins Key Sent).Unkeyed ∧ (Coins.derived r : Coins Key Sent).Unkeyed ∧
    (Apart sa (Coins.derived r : Coins Key Sent) L M ↔ sa.Room M) ∧
    (Apart (.bare e : Salting St Sent Salt) (Coins.fresh : Coins Key Sent) L M ↔ M ≤ card Sent * L) ∧
    (Apart (.direct e' : Salting St Sent Salt) (Coins.fresh : Coins Key Sent) L M ↔ M ≤ card Sent * L) ∧
    (Apart (.hashed : Salting St Sent Salt) (Coins.fresh : Coins Key Sent) L M ↔ M ≤ card Salt ∧ M ≤ card Sent * L) ∧
    shared (Coins.fresh : Coins Key Sent) n t = n.choose (t + 1) / card Sent ^ t ∧ shared (Coins.derived r : Coins Key Sent) n t = 0 :=
  ⟨trivial, trivial, by cases sa <;> rfl, .rfl, and_iff_right trivial, .rfl, rfl, rfl⟩
end Vrf.Vole.Witness
