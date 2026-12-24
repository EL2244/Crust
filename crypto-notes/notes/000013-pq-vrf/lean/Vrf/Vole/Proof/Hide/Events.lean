import Vrf.Vole.Proof.Hide.Defs
/-! # The rare events of the simulated game

Each is read from the last state of the simulated game. The simulator makes at most ns calls, so N = q + n ns bounds the log. -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} (A : Setup R X ζ)

/-- The requests served and the last state. -/
abbrev End := List (A.St × A.W) × A.Γ.State
/-- The mean of f at the end of the simulated game is at most ε q n. -/
def Rare (f : ℕ → A.End → ℝ≥0∞) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (G α : Type) (RG : G → Type) (E : Env G RG) (B : Nizk.Asker RG Pt.Ans A.St A.W (Proof A.O) α) q n, B.Fits q n →
    mean ((Nizk.rom E Pt.law).law (A.Γ.ideal true (A.Γ.forget B))) (fun r => f n (r.1.2, r.2)) ≤ ε q n
def Short (ns : ℕ) : Prop := ∀ s u, Law.Calls (fun _ => true) (A.Γ.simulate s u) ns
variable {A}
def End.sim (r : A.End) : A.Sim := r.2.sim
def End.jobs (r : A.End) : List A.Job := Setup.jobs (firsts r.1) r.sim
def stuck (r : A.End) : Prop := ∃ y ∈ r.sim, y.2 = none
def collide (r : A.End) : Prop := A.sa = .hashed ∧ ∃ s a s' a' σ, (s, a) ≠ (s', a') ∧ ⟨.salt s a, σ⟩ ∈ r.2.log ∧ ⟨.salt s' a', σ⟩ ∈ r.2.log
def crowd (r : A.End) : Prop := ∃ a, A.t < r.sim.countP fun y => ∃ m ∈ y.2, m.π.sent = a
def clash (r : A.End) : Prop := (∃ j ∈ r.jobs, ∃ z ∈ r.2.log, j.ground z.1) ∨ ¬ r.jobs.Pairwise fun j j' => j.m.h ≠ j'.m.h
/-- The simulator has called a hidden point, or two proofs share one. -/
def meet {n : ℕ} (r : A.End) (ω : A.Ω n) : Prop :=
  (∃ j ∈ r.jobs, ∃ z ∈ r.2.log, (∀ y ∈ r.2.asked, y.1 ≠ z.1) ∧ j.hid (ω.at j.k).1 z.1) ∨
    ¬ r.jobs.Pairwise fun j j' => ∀ z, ¬ (j.hid (ω.at j.k).1 z ∧ j'.hid (ω.at j'.k).1 z)
variable (A)
/-- The largest chance of one salt for a fresh proof, where no two salts collide. -/
def saltShare : ℝ≥0∞ := (card X.Sent : ℝ≥0∞)⁻¹ + match A.sa with | .hashed => (card X.Salt : ℝ≥0∞)⁻¹ | _ => 0

def Stuck : Prop := A.U.Direct A.x A.a → A.Rare (fun _ r => ind (stuck r)) fun _ n => n * .ofReal A.F.stuck
def Collide : Prop := ∀ ns, A.Short ns → A.Rare (fun _ r => ind (collide r)) fun q n => (q + n * ns) ^ 2 / card X.Salt
def Crowd : Prop := A.U.Direct A.x A.a → A.co = .fresh →
  A.Rare (fun _ r => ind (crowd r)) fun _ n => n.choose (A.t + 1) / card X.Sent ^ A.t
def Clash : Prop := ∀ ns ε, A.U.Direct A.x A.a → A.Short ns → (card X.D : ℝ≥0∞)⁻¹ ≤ ε → ((card S.Com : ℝ≥0∞) ^ S.τ)⁻¹ ≤ ε →
  A.Rare (fun _ r => ind (clash r)) fun q n => n * ((R.more + 4) * (q + n * ns) + n) * ε
def Meet : Prop := ∀ ns ε, A.U.Direct A.x A.a → A.Short ns → A.co = .fresh → A.Y.Spread ε →
  A.Rare (fun n r => mean (unif (A.Ω n)) fun ω => ind (meet r ω ∧ ¬ collide r))
    fun q n => n * (q + n * ns + n * nv S R) * A.saltShare * ε
end Vrf.Vole.Setup
