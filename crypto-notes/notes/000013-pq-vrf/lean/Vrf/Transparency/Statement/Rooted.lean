import Vrf.Transparency.Statement.Histories
import Vrf.Transparency.Statement.Merkle
/-! # Theorem 3 for clients that see only roots and paths -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd A P K Z G N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
  (c : Cipher Key F Sh) (H : Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N)

/-- The leaves of the tree at epoch `e`: each label with the digest of its entry. -/
def Gen.leaves (g : Gen S F Sh C A) (e : ℕ) : List (F × F) := (g.entries.filter (·.2.epoch ≤ e)).map fun a => (a.1, H.digest (g.pk, a))
/-- A fork with the root published at each epoch, and for each client the public key and the paths that the server sends. -/
structure Rooted (X Key S F Sh C A P N : Type) [Field F] (n : ℕ) extends Fork X Key S F Sh C A P n where
  (root : ℕ → N) (pk pk' : Pk S F) (paths paths' : List (Merkle.Path F F N))
namespace Rooted
variable (o : Rooted X Key S F Sh C A P N n)
/-- The audits pass, and the auditors find each root right. A client reads the root of its epoch and nothing else of the trees. -/
def Passes (shown : List (Says S F Sh)) (γ : Fin n → (Fin 4 → F) × Sd) : Prop :=
  H.Passes shown o.g γ o.top ∧ (∀ i e, During o.g i e → e ≤ o.top → o.root e = T.root (o.g i).pk ((o.g i).leaves H e)) ∧
  o.e ≤ o.e' ∧ o.e' ≤ o.top ∧ During o.g o.j o.e ∧ During o.g o.j' o.e' ∧
  Reads c H o.part shown o.pk (T.Shows (o.root o.e) o.pk o.paths) o.x o.a ∧
  Reads c H false shown o.pk' (T.Shows (o.root o.e') o.pk' o.paths') o.x o.a'
/-- As `Fork.Agrees`, under the keys that the clients were sent. -/
def Agrees : Prop :=
  let h := o.a.history c H o.x o.pk
  let h' := (o.a'.history c H o.x o.pk').filter (·.2.2.epoch ≤ o.e)
  if o.part then h <:+ h' else h = h'
/-- The breaks of Theorem 3, and each client's paths against the true paths in the audited tree. -/
def suspects (ks : List Key) : List (Break Key S F C ⊕ Merkle.Break (Pk S F) F F N) := (o.toFork.suspects c H ks).map .inl ++
  (T.against (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk o.paths ++
    T.against (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk' o.paths').map .inr
variable (Γ : System (c.rel (S := S)) V P K) (E : Env ((G ⊕ Closing S F C A) ⊕ Z) (Two (Others R S F C A Sd) V))
  (B : World (Others R S F C A Sd) V (Rooted X Key S F Sh C A P N n))
def forks (m : ℕ) : ℝ := wins Γ E (challenged toFork B) (·.1.proofs) fun r =>
  r.1.Small m ∧ r.1.Passes c H T (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees c H
def finder : World (Others R S F C A Sd) V (Option (Break Key S F C ⊕ Merkle.Break (Pk S F) F F N)) :=
  Transparency.finder Γ (challenged toFork B) (·.1.proofs) (fun r w => r.1.suspects c H T (keys w)) (Sum.elim (·.Holds c H) T.Holds)
/-- **Theorem 3 with paths,** given the extracted keys. -/
def Grows : Prop := ∀ (X Key S F Sh C Sd A P N : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (T : Merkle.Tree (Pk S F) F F N) (n : ℕ) (o : Rooted X Key S F Sh C A P N n) (w : Proved c S) (γ : Fin n → (Fin 4 → F) × Sd),
  Setting F Sh → T.Apart → o.Passes c H T w.shown γ → (∀ i, ¬ Cancels c H (o.closing i) (γ i).1) →
  (∀ b ∈ o.suspects c H T w.keys, ¬ Sum.elim (·.Holds c H) T.Holds b) → o.Agrees c H
/-- **Theorem 3 with paths.** The bound is that of `Anchored.Theorem3`, and the finder also looks for collisions in the tree. -/
def Theorem3 : Prop := ∀ (X Key S F Sh C Sd A P K Z G N : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd]
    (V : Z → Type) (R : G → Type) (c : Cipher Key F Sh) (H : Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N)
    (Γ : System (c.rel (S := S)) V P K) (E : Env G R) (ν : (z : Z) → PMF (V z)) (εs : ℝ) (n links m q' : ℕ)
    (B : World (Others R S F C A Sd) V (Rooted X Key S F Sh C A P N n)),
  let W := rom (beside E (.random fun _ => unif _)) ν
  let X : Trier _ V _ _ P K _ := extractor (challenged toFork B) (·.1.proofs)
  (Setting F Sh → T.Apart → (∀ z, Γ.set Γ.start z = none) → 0 ≤ εs → c.Sums links εs → c.Few m →
    Law.Calls (· matches .inl (.inr _)) B q' →
    forks c H T Γ W B links ≤ Γ.simExt W X + (q' + n) * m ^ 2 * εs + W.Pr ((·.isSome) <$> finder c H T Γ B)) ∧
  FinderCosts Γ B (·.proofs.length) 0 X (finder c H T Γ B) n
end Rooted
end Vrf.Transparency.Anchored
