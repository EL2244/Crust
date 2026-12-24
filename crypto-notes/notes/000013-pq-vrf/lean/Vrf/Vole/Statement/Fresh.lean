import Vrf.Vole.Padded.Statement
import Vrf.Vole.Statement.Claims
/-! # Zero knowledge outright, from a fresh string

If the cut string is drawn afresh for each proof, no guess at it is likely, and Theorem 3 gives zero knowledge. A guess names
the statement of its proof, and one statement may come many times, so the requests are numbered. -/
noncomputable section
namespace Vrf.Vole
open Classical Common
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {St W K : Type}

/-- The form that is handed the messages, with a number on each statement that no hash reads. -/
def Outer.numbered (R : Rel S.K S.Wit S.Pad) : Outer R (ℕ × R.St × R.Say) (Bits S.Wit) (Bits S.Label) :=
  ⟨(·.2.1), fun x => R.Holds x.2, fun x w => pure (w, x.2.2), fun x => pure x.2.2, S.cut, some, fun _ _ _ _ _ w => some w, fun _ _ => True⟩
/-- The two labels of a product differ. -/
def Outer.Offset (U : Outer R St W K) : Prop := ∀ s w, U.rel s w → ∀ y ∈ (U.wit s w).support, Nonempty S.E → S.cut y.1 ≠ 0
/-- Given the messages, the cut string takes each value with chance η at most. -/
def Outer.Spread (U : Outer R St W K) (η : ℝ) : Prop := ∀ s w, U.rel s w → ∀ a k,
  (U.wit s w).toOuterMeasure {y | y.2 = a ∧ S.cut y.1 = k} ≤ .ofReal η * (U.wit s w).toOuterMeasure {y | y.2 = a}
/-- The adversary for the numbered form: it draws the string and the messages, and counts the requests. -/
def Outer.numberHost {G P Z : Type} {RG : G → Type} {V : Z → Type} (U : Outer R St W K) : (c : Nizk.Ask G Z St W) → ℕ →
    Nizk.Asker RG V (ℕ × R.St × R.Say) (Bits S.Wit) P (c.Reply RG V P × ℕ)
  | .other g, k => (·, k) <$> call (Nizk.Ask.other g)
  | .hash z, k => (·, k) <$> call (Nizk.Ask.hash z)
  | .prove s w, k => if U.rel s w then do
      let y ← sample (U.wit s w); (·, k + 1) <$> call (Nizk.Ask.prove (k, U.st s, y.2) y.1) else pure (none, k)
def Outer.numbering {G P α Z : Type} {RG : G → Type} {V : Z → Type} (U : Outer R St W K) (B : Nizk.Asker RG V St W P α) :
    Nizk.Asker RG V (ℕ × R.St × R.Say) (Bits S.Wit) P α := Prod.fst <$> B.serve U.numberHost 0
/-- **Where a statement may come again, as with fresh coins, a fresh string gives zero knowledge,** in any environment. The adversary keeps its counts. -/
def FreshZk : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) (F : Faker O)
  (St W K : Type) (U : Outer R St W K) (once : Prop) (t : ℕ) (η : ℝ), ¬ once → U.Honest → U.Padded → U.Offset → 0 ≤ η → U.Spread η →
  let Γ := O.system F U once t; let Γ₀ := O.system F (Outer.numbered R).hiding once t
  ∀ (G : Type) (RG : G → Type) (B : Nizk.Asker RG V St W (Proof O) Prop) q n, B.Fits q n → (U.numbering B).Fits q n ∧
    (∀ E, Γ.zk E B ≤ max (Γ₀.slack E (U.numbering B)) (Γ₀.slack E (U.numbering (Not <$> B))) + t * q * η) ∧
    ∀ ν ε E, Γ₀.Hides ν ε → Γ.zk (Nizk.rom E ν) B ≤ ε q n + t * q * η

instance {H : Type} [Nonempty H] : Nonempty {δ : Bits H // δ ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
/-- The slim proof with a fresh nonzero head before the witness x, for constraints that hold under every head. -/
def LeanForm.headed (F : LeanForm) [Nonempty F.Head] (st : St → F.R.St) (rel : St → W → Prop) (x : St → W → Bits F.Tail) (a : St → F.R.Say) :
    Outer (S := F.S) F.R St W Unit where
  st := st
  rel s w := rel s w ∧ ∀ δ, F.R.Holds (st s, a s) (Sum.elim δ (x s w))
  wit s w := (unif {δ : Bits F.Head // δ ≠ 0}).map fun δ => (Sum.elim δ.1 (x s w), a s)
  fake s := pure (a s)
  secret _ := ()
  proj _ := none
  read _ _ _ _ _ _ := none
/-- With 128 fresh bits first, a guess is right with chance 1/(2^128 - 1). -/
def FreshHead : Prop := ∀ (F : LeanForm) [Nonempty F.Head] (St W : Type) st rel x a ε, Fintype.card F.Head = 128 → F.co = .fresh →
  (F.system (Outer.numbered (S := F.S) F.R).hiding).Hides Pt.law ε →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) B q n, B.Fits q n →
    (F.system (F.headed (St := St) (W := W) st rel x a)).zk (Nizk.rom E Pt.law) B ≤ ε q n + F.t * q / (2 ^ 128 - 1)
/-- With Theorem 3 put in, the slim proof with a fresh head is zero knowledge. -/
def FreshHeadAt : Prop := ∀ (F : LeanForm) [Nonempty F.Head] (St W : Type) st rel x a (M : ℝ), Fintype.card F.Head = 128 → F.co = .fresh →
  F.G.Exact → F.R.Graded (F.dm + 1) → 0 < F.t → 0 < M → Apart F.sa F.co (2 ^ Fintype.card F.Head) M → M ≤ Fintype.card F.z.D →
  M ≤ Fintype.card F.Com ^ F.G.τ → ∀ (G : Type) (RG : G → Type) (E : Env G RG) B (q n : ℕ), B.Fits q n →
    (F.system (F.headed (St := St) (W := W) st rel x a)).zk (Nizk.rom E Pt.law) B ≤
      shared F.co n F.t + n * F.faker.stuck + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M + F.t * q / (2 ^ 128 - 1)
end Vrf.Vole
