import Vrf.Qrom.Statement.Keyed
/-! # Keyed calls, for rare events (the root form)

The game of Statement/Keyed.lean, where a test may also read one entry of the family at a point that the secret fixes, such
as a check of a value that was not requested. The real chance of an event is bounded through the root of its ideal chance. -/
noncomputable section
namespace Vrf.Qrom.Keyed
open Classical Common Quantum Vrf.Core
variable {K Sec T G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type}

/-- The test x reads the entry at `look s x`. It is not made if the log mutes it. -/
structure Probes (M : K → Type) (Sec : Type) (U : T → Type) where
  (look : Sec → T → Sigma M) (mute : Log M Sec → T → Prop) (test : Option (Sec × Sigma M) → (x : T) → U x)
def entry (P : ∀ k, Equiv.Perm (M k)) (a : Sigma M) : Sigma M := ⟨a.1, P a.1 a.2⟩
variable (B : Probes M Sec U)
def Probes.at (P : ∀ k, Equiv.Perm (M k)) (l : Log M Sec) (o : Option Sec) (x : T) : U x :=
  B.test (o.bind fun s => if B.mute l x then none else some (s, entry P (B.look s x))) x
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (ν : PMF Sec)
/-- The game also gives the family. -/
def Probes.game (real : Bool) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) :
    Prog G RG ((α × Sec × Log M Sec) × ∀ k, Equiv.Perm (M k)) := do
  let s ← sample ν
  let P ← sample (unif (∀ k, Equiv.Perm (M k)))
  let r ← p.serve (fun x l => host (B.at P l) real P s x l) []
  pure ((r.1, s, r.2), P)
def Probes.chance (E : Env G RG) (real : Bool) (p : Prog (Call M Sec T G) (Call.Reply U RG) α)
    (V : (α × Sec × Log M Sec) × (∀ k, Equiv.Perm (M k)) → Prop) : ℝ := Core.mass (E.law (B.game ν real p)) {r | V r}
/-- At some time, a test that is not muted passes, or reads the input or the output of a keyed call, for a share above η. -/
def Probes.Spoilt (η : ℝ) (P : ∀ k, Equiv.Perm (M k)) (l : Log M Sec) : Prop := ∃ l' x, l' <+: l ∧ ¬ B.mute l' x ∧
  η < Core.mass ν {s | B.at P l' (some s) x ≠ B.test none x ∨ (∃ v v', B.test (some (s, v)) x ≠ B.test (some (s, v')) x) ∧
    ∃ r ∈ l', (⟨r.1.key, r.1.z s⟩ : Sigma M) = B.look s x ∨ (⟨r.1.key, (r.1.turn s).symm (r.2 - r.1.lam s)⟩ : Sigma M) = entry P (B.look s x)}
/-- **The root form.** A slot makes j counted calls in a row. Here μ is the larger share plus the ideal chance of `Spoilt`. -/
def Search : Prop :=
  ∀ (K Sec T G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
    [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (B : Probes M Sec U) (E : Env G RG) (a : G → Bool)
    (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (j q d h b Q : ℕ) (ε η : ℝ) (V : α × Sec × Log M Sec → Prop),
    Tabled E a → 0 ≤ ε → Counted (Call.oracle a) Call.counted j q d h p → Law.Calls Call.batch p b →
    let μ := max (2 * ε) η + B.chance ν E false p fun r => B.Spoilt ν η r.2 r.1.2.2
    B.chance ν E true p (V ·.1) ≤
      (√(B.chance ν E false p (fun r => V r.1 ∨ Bad ν Q ε r.1.2.1 r.1.2.2) + μ * h + 2 * Q * ε) + 2 * √(μ * (j * q) * d) + √(8 * ε * (j * q) * b)) ^ 2
end Vrf.Qrom.Keyed
