import Vrf.Transparency.Statement.Correct
import Vrf.Transparency.Statement.AesSystem
/-! # The proofs of an honest run verify

Statement/Correct.lean shows that the server's proofs are those of the prover. Here the verifier accepts them. -/
noncomputable section
namespace Vrf.Transparency
open Common Vrf.Nizk Vrf.Vole Vrf.Math Nets
section
variable {S W Z P K : Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
/-- On all tables, each proof that the prover returns for a true statement is accepted. -/
def Accepting : Prop := ∀ z s w π, rel s w → some π ∈ (fixed z (Γ.prove s w)).support → fixed z (Γ.verify s π) = .pure true
/-- The proofs that were made, as a server hands them to an auditor. -/
def made (l : List (S × Option P)) : List (S × P) := l.filterMap fun x => x.2.map (x.1, ·)
/-- Each of them is accepted on the tables `z`, and their statements are those that correctness counts as shown. -/
def Verified (z : (x : Z) → V x) (l : List (S × Option P)) : Prop :=
  (∀ x ∈ made l, fixed z (Γ.verify x.1 x.2) = .pure true) ∧ (made l).map (·.1) = statements l
end
/-- The directory's system accepts its proofs, whatever the hashes are. -/
def Accepts : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) (C : Keys F.G.K Key Pub U Y) (e : C.Exact (F.dm + 1))
  (rel : S → Key × Key → Prop) (J : I → Job C rel), Lists.Sized F → Accepting (directory F e J)

/-- **The rotatable directories** at ref.py's parameters: in the runs of `Agreement.Correct`, all proofs are accepted. -/
def Agreement.Verdicts : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] (N : ℕ) [NeZero N] (c t ν D : ℕ) o b,
  (∀ long e (cut : List (F320 × F320) → List (List (F320 × F320))),
    let Γ := directory (padded 8 9 106 c t) e ((asconRotation _ S long).jobs (ν := ν) o D)
    ∀ g (A : Attacker _ X F320 F320 _ _ _ _ N), (∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) →
    ∀ r ∈ (fixed g ((Alternating.labelling (E (long := long))).real Γ (record (emits cut b A) []))).support,
      Verified Γ (fun x => g (.inr x)) (Backlog.proofs r.2)) ∧
  ∀ (P : Block.Padding X Block) e (cut : List (Block × Block) → List (List (Block × Block))),
    let Γ := directory (padded 14 10 109 c t) e ((aesRotate _ S P).jobs (ν := ν) o D)
    ∀ g (A : Attacker _ X Block Block _ _ _ _ N), (∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) →
    ∀ r ∈ (fixed g ((Block.labelling aesPerm P).real Γ (record (emits cut b A) []))).support,
      Verified Γ (fun x => g (.inr x)) (Backlog.proofs r.2)
/-- **The anchored directory** at ref.py's parameters: in the runs of `Anchored.Correct`, all proofs are accepted. -/
def Anchored.Verdicts : Prop := ∀ (X S C Sd : Type) [Fintype S] [Nonempty S] [Inhabited C] long (N : ℕ) [NeZero N]
    (c t ν ν' D first : ℕ) o o' e (H : Hash X S F320 C Sd) (le : F320 → F320 → Bool) cutA cut (hidden : X → Prop) (b : Bool),
  let Γ := directory (padded 8 9 106 c t) e (anchoredJobs _ S long (ν := ν) (ν' := ν') o o' D)
  ∀ γ z (A : Attacker X _ S F320 _ C _ Sd _ N), (∀ x y z, le x y → le y z → le x z) → (∀ x y, le x y || le y x) →
  (∀ l a, a ∈ l ↔ ∃ s ∈ cutA l, a ∈ s) → (∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) →
  ∀ r ∈ (fixed (tables H γ z) ((labelling (cipher long).E).real Γ (record (sealed (cipher long)
    (emits (cipher long) H.digest le cutA cut first hidden b A)) []))).support, Verified Γ z (Backlog.proofs r.2)
end Vrf.Transparency
