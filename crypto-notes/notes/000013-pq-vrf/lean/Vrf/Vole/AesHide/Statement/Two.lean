import Vrf.Vole.Statement.CipherHide
import Vrf.Vole.Statement.CipherTwo
/-! # The AES trees hide at degree 2, with no third hash -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
variable {P : Params} {G : Type} {RG : G → Type}

/-- The same strings, as a proof of the form with a third hash. -/
def withThird (π : Proof (opsTwo P)) : Proof (ops P) := ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩
/-- The same simulator, which now programs the counters under the second digest. -/
def twoFaker (F : Faker (ops P)) : Faker (opsTwo P) :=
  ⟨F.Plan, F.Note, F.plan, F.found, F.install, F.opening, F.blank, fun σ π => F.note σ (withThird π),
    fun σ π => F.guess σ (withThird π), F.seed⟩
def systemTwo (F : Faker (ops P)) (t : ℕ) := (opsTwo P).system (twoFaker F) (Outer.fixed P.R ((), fun _ _ => ())) True t
abbrev AdvTwo (P : Params) (RG : G → Type) := Asker RG (V P) P.St (Bits P.S.Wit) (Proof (opsTwo P))
/-- As waryHost, with the verifier of this form. -/
def waryTwoHost : (c : Ask G (Z P) P.St (Bits P.S.Wit)) → List P.St × List P.St × Prop →
    AdvTwo P RG (c.Reply RG (V P) (Proof (opsTwo P)) × List P.St × List P.St × Prop)
  | .other g, u => (·, u) <$> call (Ask.other g)
  | .hash z, u => (·, salted z ++ u.1, u.2) <$> call (Ask.hash z)
  | .prove s w, u => do
    let some π ← call (R := Ask.Reply RG (V P) (Proof (opsTwo P))) (Ask.prove s w) | pure (none, u)
    let _ ← ((opsTwo P).verify s π).via fun z => call (Ask.hash z)
    pure (some π, u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1)
def waryTwo (B : AdvTwo P RG Prop) : AdvTwo P RG Prop := (fun r => r.1 ∨ r.2.2.2) <$> B.serve waryTwoHost ([], [], False)
/-- **Theorem C at degree 2**, with the errors of Hides and Hides₂. -/
def HidesTwo : Prop := ∀ (P : Params) (ν : ℕ), P.dm = 0 → P.nh = 0 → Finite P.St → Finite P.Y → Finite P.Lane → P.Ok →
  P.G.Exact → P.R.Graded 1 → 0 < ν →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : AdvTwo P RG Prop) (q n : ℕ), B.Fits q n →
    (systemTwo (faker P) (2 * ν)).slack (Core.beside E (ideal P)) (waryTwo B) ≤ hideErr P ν q n ∧
    (systemTwo (padded P) (2 * ν)).slack (Core.beside E (ideal P)) (waryTwo B) ≤ hideErr₂ P ν q n
end Vrf.Vole.Cipher
