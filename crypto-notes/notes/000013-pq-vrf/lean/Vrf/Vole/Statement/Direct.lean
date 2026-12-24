import Vrf.Vole.Statement.Claims
/-! # Theorem 3 for relations whose further messages follow from the statement -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}

/-- The statement gives the further messages a. The witness gives the string x, which meets the constraints, and a right guess
at the cut string is a right guess at the secret. The bound says as much as the secret is hard to guess. -/
structure Outer.Direct {St W K : Type} (U : Outer R St W K) (x : St → W → Bits S.Wit) (a : St → R.Say) : Prop where
  wit : ∀ s w, U.rel s w → U.wit s w = pure (x s w, a s)
  fake : ∀ s, U.fake s = pure (a s)
  holds : ∀ s w, U.rel s w → R.Holds (U.st s, a s) (x s w)
  cut : ∀ s w, U.rel s w → Nonempty S.E → S.cut (x s w) ≠ 0
  proj : ∀ s w, U.rel s w → U.proj (S.cut (x s w)) = some (U.secret w)
/-- The bound of LeanHides. Outer.leak and Outer.fixed are cases. -/
def LeanHidesDirect : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ), U.Direct x a →
  F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (2 ^ card F.Head) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.system U).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R; shared F.co n F.t + n * F.faker.stuck + 4 * N ^ 2 / M
/-- The bound of WholeHides. -/
def WholeHidesDirect : Prop := ∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ), U.Direct x a →
  F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.system U).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R; F.t * q / card F.Seed + shared F.co n F.t + n * F.faker.stuck + 4 * N ^ 2 / M
/-- **Theorem 3** with the page's numbers: derived coins, one guess a query, digests of 256 bits, a salt that names the statement,
and the counters of lean.py. For the page's case take Outer.fixed, where a guess is at the offset. -/
def LeanHidesAt : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a r (b d : ℕ), U.Direct x a →
  F.G.Exact → F.R.Graded (F.dm + 1) → F.co = .derived r → F.t = 1 → F.sa.Room (2 ^ 256) → card F.z.D = 2 ^ 256 →
  2 ^ 256 ≤ card F.Com ^ F.G.τ → 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 → card F.G.Chal = 2 ^ b →
  F.z.counters = 2 ^ 32 → F.z.num = 2 ^ (b - 64) / d → F.z.den = 2 ^ 64 →
  (F.system U).Hides Pt.law (fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256) ∧
    ∀ u z, ((F.system U).guess u z).length ≤ 1
/-- Both forms of message are direct. -/
def DirectCases : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad),
  (Outer.leak R).hiding.Direct (fun _ w => w) Prod.snd ∧ ∀ a, (Outer.fixed R a).hiding.Direct (fun _ w => w) fun _ => a
end Vrf.Vole
