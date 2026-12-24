import Vrf.Transparency.Statement.Joined
import Vrf.Transparency.Statement.Privacy
import Vrf.Transparency.Proof.Keyed
import Vrf.Vole.Statement.Complete
/-! # The directory's proof system: direct proofs and list proofs on one cipher -/
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
variable {K Key Pub U Y S I : Type}

/-- One shape of statement of `rel`, as a task. -/
structure Job (C : Keys K Key Pub U Y) (rel : S → Key × Key → Prop) : Type 1 where
  (κ N R W : Type) [finκ : Fintype κ] [neκ : Nonempty κ] [finN : Fintype N] [finW : Fintype W] (z : Size)
  (A : Task Pub U Y C.J κ N R W z) (π : Pairing κ Key) (claim : A.St → S) (turn : A.St → Key × Key ≃ Key × Key)
  iff : ∀ t w, π.join (π.split (turn t w)) = turn t w ∧ A.Means C t (π.split (turn t w)) ↔ rel (claim t) w
attribute [instance] Job.finκ Job.neκ Job.finN Job.finW
section
variable (F : Whole) {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1)) {rel : S → Key × Key → Prop}
/-- A public key is refused if an honest string for it could be zero, since the wrapper does not hide that string. For Ascon this is
one value of `H(seed)`. -/
def Job.live (j : Job C rel) := j.A.only fun t => ∀ i k, C.fill (j.A.pub t i) k ≠ 0
def Job.piece (j : Job C rel) : Piece rel :=
  ((j.live F).use ((j.live F).faithful e) j.π).part (j.claim ·.1) (j.turn ·.1) (j.iff ·.1)
/-- All jobs in one system, each with oracles of its own. -/
def directory (J : I → Job C rel) := joined fun i => (J i).piece F e
def directoryLaw (J : I → Job C rel) := joinedLaw fun i => (J i).piece F e
/-- The calls of a verifier or simulator with at most `r` rounds. -/
def calls (r : ℕ) : ℕ := 4 * ∑ i, 2 ^ (F.G.n i + 1) + 2 * card F.G.E + 2 * r + 16
/-- The errors of Hiding and of Theorem 1 for one shape. -/
def zkErr (r q n : ℕ) : ℝ := F.t * q / 2 ^ 128 + n.choose (F.t + 1) / (2 ^ 128) ^ F.t + n * F.faker.stuck +
  4 * (q + 2 * n * calls F r : ℝ) ^ 2 / 2 ^ 256
def extErr (r q n m : ℕ) : ℝ := let N : ℝ := q + (n + m) * calls F r; 3 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
end
/-- The system has fresh coins, its secret is the pair of keys, and it extracts. Errors are counted once for each shape. -/
def Serves : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y)
    (e : C.Exact (F.dm + 1)) (rel : S → Key × Key → Prop) (J : I → Job C rel) (r : ℕ), Sized F → (∀ i, (J i).z.steps.length ≤ r) →
  ¬ (directory F e J).once ∧ (directory F e J).secret = id ∧
  (directory F e J).Lawful F.t (calls F r + 2 * F.z.counters) (calls F r) (calls F r) ∧
  ∀ (G α : Type) (RG : G → Type) (E : Env G RG) q n m (X : Trier RG _ S _ _ _ α), X.Fits q n m → X.Quiet →
    (directory F e J).simExt (rom E (directoryLaw F e J)) X ≤ card I * extErr F r q n m
/-- It hides, up to a right guess at both keys. -/
def Conceals : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y)
    (e : C.Exact (F.dm + 1)) (rel : S → Key × Key → Prop) (J : I → Job C rel) (r : ℕ), Sized F → (∀ i, (J i).z.steps.length ≤ r) →
  128 ≤ card C.X → 0 < F.t → (directory F e J).Hides (directoryLaw F e J) fun q n => card I * zkErr F r q n
/-- On statements of the listed shapes an honest proof fails only if no counter passes. -/
def Completes : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) (e : C.Exact (F.dm + 1))
    (rel : S → Key × Key → Prop) (J : I → Job C rel) (G : Type) (RG : G → Type) (E : Env G RG) q (B : World RG _ (S × Key × Key)),
  Sized F → (∀ i, Nonempty ((J i).live F).St) → Nonempty (S × Key × Key) → Law.Calls Sum.isRight B q →
  Leaves (fun x => ∃ i, ∃ t : ((J i).live F).St, (J i).claim t.1 = x.1) B →
  (directory F e J).incomplete (rom E (directoryLaw F e J)) B ≤ card I * stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)) q

/-- The simulator gives up with the chance that all counters fail. -/
def Stuck : Prop := ∀ F : Whole, F.faker.stuck = (1 - valid F.G F.z (Fits F.G F.tree F.cap)) ^ F.z.counters

/-! ## The jobs of a rotatable permutation -/
variable {G : Type} {R : G → Type} (L : Labelling R U Y Key Pub) (C : Keys K Key Pub U Y)
/-- The constraints are those of the labelling. -/
structure Backs : Prop where
  (opens : ∀ p k, C.opens p k ↔ L.opens p k) (label : ∀ k p u, C.label k p u = L.label k p u)
variable {L C}
def Backs.direct (b : Backs L C) (n : ℕ) : Job C L.rel where
  κ := Unit
  N := Fin n
  R := Empty
  W := Empty
  z := _
  A := Transparency.direct Pub U Y C.J n
  π := .one
  claim s := .direct s.1 (List.ofFn s.2)
  turn _ := .refl _
  iff t w := by
    simp only [Task.Means, Transparency.direct, Pairing.one, Labelling.rel, List.forall_mem_ofFn_iff, Circuit.Accepts,
      Function.comp, b.opens, b.label, Equiv.refl_apply, Prod.ext_iff]
    simp [eq_comm, and_left_comm]
/-- A rotation circuit reads two keys and pairs of labels. It takes the new generation first if `flip` holds of the old key. -/
structure Rotation (b : Backs L C) where
  (ok : Pub × Pub → (Bool → Key) → Y × Y → Prop) (check : Check C.bits Bool (Pub × Pub) (Y × Y) ok) (flip : Pub → Bool)
  exact : ∀ p p' k k' y, (∃ j, L.fits j p ∧ L.fits (j + 1) p') → ((∃ u, L.label k p u = y.1 ∧ L.label k' p' u = y.2) ↔
    if flip p then ok (p', p) (cond · k k') y.swap else ok (p, p') (cond · k' k) y)
def Rotation.job {b : Backs L C} (c : Rotation b) {ν : ℕ} (o : (Fin ν → Bool) ≃ Fin (2 ^ ν)) : Job C L.rel where
  κ := Bool
  N := Empty
  R := c.check.R
  W := c.check.W
  z := _
  A := c.check.task U Y o (St := {x : (Pub × Pub) × (Fin (2 ^ ν) → Y × Y) // ∃ j, L.fits j x.1.1 ∧ L.fits (j + 1) x.1.2})
    (fun x => if c.flip x.1.1.1 then (cond · x.1.1.1 x.1.1.2) else (cond · x.1.1.2 x.1.1.1))
    (fun x => if c.flip x.1.1.1 then x.1.1.swap else x.1.1) fun x i => if c.flip x.1.1.1 then (x.1.2 i).swap else x.1.2 i
  π := .two
  claim x := .rotate x.1.1.1 x.1.1.2 (List.ofFn x.1.2)
  turn x := if c.flip x.1.1.1 then .prodComm _ _ else .refl _
  iff := fun ⟨⟨⟨p, p'⟩, l⟩, f⟩ w => by
    simp only [Task.Means, Check.task, Pairing.two, Labelling.rel, List.forall_mem_ofFn_iff,
      c.exact p p' _ _ _ f, f, Bool.forall_bool]
    cases c.flip p <;> simp [b.opens, and_left_comm, and_assoc, Prod.swap, ← c.check.spec]
/-- Lookups of at most `D` labels, and rotations in shards of exactly `2^ν` rows. -/
def Rotation.jobs {b : Backs L C} (c : Rotation b) {ν : ℕ} (o : (Fin ν → Bool) ≃ Fin (2 ^ ν)) (D : ℕ) :
    Option (Fin (D + 1)) → Job C L.rel | some n => b.direct n | none => c.job o
end Vrf.Transparency
