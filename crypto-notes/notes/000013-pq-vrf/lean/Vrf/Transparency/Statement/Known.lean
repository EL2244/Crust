import Vrf.Transparency.Statement.Rooted
/-! # Theorem 3 with both keys extracted before the challenge

The challenge hashes a proof of knowledge of each key, and the auditors verify the two. The extractor reads them before the
challenge is drawn, so no bound on the number of keys that open a public key is needed. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core
section Early
variable {G X Y S W Z P K α Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
/-- Each point of the challenge hash that was asked, with the answers to the checks of its proofs and the challenge. -/
abbrev Asked (X W Y : Type) := List (X × List (Bool × Option W) × Y)
/-- Pass all calls on, but check the proofs `pok x` before the first call of the challenge hash at `x`. -/
def early (pok : X → List (S × P)) : (c : (G ⊕ X) ⊕ Z) → Asked X W Y →
    Trier (Two RG fun _ : X => Y) V S W P K (Two (Two RG fun _ => Y) V c × Asked X W Y)
  | .inl (.inl g), N => (·, N) <$> call (Try.other (Sum.inl g))
  | .inl (.inr x), N => do
    let ρ ← (N.find? (·.1 = x)).elim (checks (pok x)) fun e => pure e.2.1
    let γ : Y ← call (Try.other (Sum.inr x))
    pure (γ, (x, ρ, γ) :: N)
  | .inr z, N => (·, N) <$> call (Try.hash z)
variable (Γ : System rel V P K) (pok : X → List (S × P)) (B : World (Two RG fun _ : X => Y) V α) (l : α → List (S × P))
def earlyExtractor : Trier (Two RG fun _ : X => Y) V S W P K ((α × Asked X W Y) × List (Bool × Option W)) :=
  B.serve (early pok) [] >>= fun a => (a, ·) <$> checks (l a.1)
/-- The finder tries all witnesses, the early ones among them. -/
def earlyFinder (suspects : α → List W → List Br) (holds : Br → Prop) : World (Two RG fun _ : X => Y) V (Option Br) :=
  (fun r => (suspects r.1.1.1 ((r.1.2 ++ r.1.1.2.flatMap (·.2.1)).filterMap (·.2))).find? holds) <$>
    Γ.ideal true (earlyExtractor pok B l)
end Early

namespace Anchored
variable {X Key S F Sh C Sd A P K Z G O Br : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
  (c : Cipher Key F Sh) (H : Hash X S F C Sd) (know : A → P × P)
/-- The two proofs of knowledge in what the challenge hashes: direct proofs for no input. -/
def pok (x : Closing S F C A) : List (Says S F Sh × P) :=
  [(.direct (H.pub x.1) [], (know x.2.2.2.2).1), (.direct (H.pub x.2.1) [], (know x.2.2.2.2).2)]
/-- They are among the proofs that are verified. -/
def Fork.Knows (o : Fork X Key S F Sh C A P n) : Prop := ∀ i, pok H know (o.closing i) ⊆ o.proofs
/-- The bound and the counts for a server whose output `o` holds the fork `f o`. The extractor makes two more checks for each challenge. -/
def Bound [Fintype F] [Fintype Sd] [Nonempty Sd] (f : O → Fork X Key S F Sh C A P n)
    (win : O → List (Says S F Sh) → (Fin n → (Fin 4 → F) × Sd) → Prop) (suspects : O → List Key → List Br) (holds : Br → Prop) : Prop :=
  ∀ (K Z G : Type) (V : Z → Type) (R : G → Type) (Γ : System (c.rel (S := S)) V P K) (E : Env G R) (ν : (z : Z) → PMF (V z)) (εs : ℝ)
    (links q' : ℕ) (B : World (Others R S F C A Sd) V O), Law.Calls (· matches .inl (.inr _)) B q' →
  let W := rom (beside E (.random fun _ => unif _)) ν
  let X : Trier _ V _ _ P K _ := earlyExtractor (pok H know) (challenged f B) fun r => (f r.1).proofs
  let finder := earlyFinder Γ (pok H know) (challenged f B) (fun r => (f r.1).proofs) (fun r w => suspects r.1 (keys w)) holds
  ((∀ z, Γ.set Γ.start z = none) → (∀ s π, NoDraw (Γ.verify s π)) → 0 ≤ εs → c.Sums links εs →
    wins Γ W (challenged f B) (fun r => (f r.1).proofs) (fun r => (f r.1).Small links ∧ (f r.1).Knows H know ∧
      win r.1 ((f r.1).proofs.map (·.1)) r.2) ≤ Γ.simExt W X + (q' + n) * εs + W.Pr ((·.isSome) <$> finder)) ∧
  FinderCosts Γ B (fun o => (f o).proofs.length) (2 * (q' + n)) X finder n
/-- **Theorem 3** with the error on sums once for each challenge. -/
def Theorem3Known : Prop := ∀ (X Key S F Sh C Sd A P : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd]
    (c : Cipher Key F Sh) (H : Hash X S F C Sd) (know : A → P × P) (n : ℕ), Setting F Sh →
  Bound (n := n) c H know id (fun o shown γ => o.Passes c H shown γ ∧ ¬ o.Agrees c H) (·.suspects c H) (·.Holds c H)
/-- The same for clients that see only roots and paths. -/
def Rooted.Theorem3Known : Prop := ∀ (X Key S F Sh C Sd A P N : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd]
    (c : Cipher Key F Sh) (H : Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N) (know : A → P × P) (n : ℕ), Setting F Sh → T.Apart →
  Bound (n := n) c H know Rooted.toFork (fun o shown γ => o.Passes c H T shown γ ∧ ¬ o.Agrees c H) (·.suspects c H T)
    (Sum.elim (·.Holds c H) T.Holds)
end Anchored
end Vrf.Transparency
