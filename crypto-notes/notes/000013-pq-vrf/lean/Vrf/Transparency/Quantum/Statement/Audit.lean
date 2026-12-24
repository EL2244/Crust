import Vrf.Transparency.Quantum.Statement.Tested
import Vrf.Transparency.Statement.Agreement
import Vrf.Core.Statement.Laws
/-! # The audit of section 2 against quantum queries

The games are those of `Vrf.Transparency.Agreement`. Nothing is extracted. Each reduction runs the server once and reads its output,
so it keeps the server's counts. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Merkle Agreement
section
variable {G S W Z P α Br : Type} {RG : G → Type} {V : Z → Type}
/-- Against soundness: the first statement of the output that has no witness, with its proof, and `d` if there is none. -/
def liar (rel : S → W → Prop) (d : S × P) (l : α → List (S × P)) (B : World RG V α) : World RG V (S × P) :=
  (fun a => ((l a).find? fun x => ¬ ∃ w, rel x.1 w).getD d) <$> B
/-- Against a hash: the first break that holds among those listed from the output. -/
def collider (suspects : α → List Br) (holds : Br → Prop) (B : World RG V α) : World RG V (Option Br) :=
  (fun a => (suspects a).find? holds) <$> B
end
variable {G₀ G U Y Key Pub Pk D N Z P : Type} {R : G → Type} {V : Z → Type} (pub : Pk → Pub) (T : Tree Pk Y D N)
/-- The public key of the lookups, and the points of one path against those of the other. -/
def Twice.namer (B : World R V (Twice U Y Pub Pk D N P)) : World R V (List Pub) := (fun o => [pub o.a.1]) <$> B
def Twice.collider (B : World R V (Twice U Y Pub Pk D N P)) :=
  Post.collider (fun o : Twice U Y Pub Pk D N P => suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2)) T.Holds B
/-- The public keys of the audited epochs, and each client's path against the true one. -/
def Run.namer (B : World R V (Run U Y Pub Pk D N P)) : World R V (List Pub) :=
  (fun o => (List.range (o.e' + 1)).map (pub ∘ o.pk)) <$> B
def Run.collider (B : World R V (Run U Y Pub Pk D N P)) := Post.collider (fun o : Run U Y Pub Pk D N P =>
  T.against (o.pk o.e) (o.leaves o.e) o.a.1 [o.a.2] ++ T.against (o.pk o.e') (o.leaves o.e') o.a'.1 [o.a'.2]) T.Holds B

/-- **One root gives one answer, and entries stay,** on any oracles that act as tables. A server wins by a false statement, a public
key with two keys or a break of the tree's hash. With a system that is sound against quantum queries the first term is `ε`. -/
def Audit : Prop := ∀ (G₀ G U Y Key Pub Pk D N Z P K : Type) (R₀ : G₀ → Type) (R : G → Type) (V : Z → Type)
    (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (d₀ : Says U Y Pub × P),
  (∀ s π, NoDraw (Γ.verify s π)) →
  let twice W B := doubles L.opens W (Twice.namer pub B) + W.Pr ((·.isSome) <$> Twice.collider T B)
  let run W B := doubles L.opens W (Run.namer pub B) + W.Pr ((·.isSome) <$> Run.collider T B)
  (∀ W : Env (G ⊕ Z) (Two R V), Math.Steady W →
    (∀ B, Twice.forks L pub T Γ W B ≤ Γ.sound W (liar L.rel d₀ (·.proofs) B) + twice W B) ∧
    ((∀ k p, (L.label k p).Injective) → T.Apart →
      ∀ B, Run.forks L pub T Γ W B ≤ Γ.sound W (liar L.rel d₀ (·.proofs) B) + run W B)) ∧
  ∀ (E : Env G R) (E₀ : Env Z V) ε q d h, Whole E → Whole E₀ → Sound Γ E₀ ε →
    (∀ B, Counted Qrom.all Sum.isRight 1 q d h B → Twice.forks L pub T Γ (beside E E₀) B ≤ ε q d h + twice (beside E E₀) B) ∧
    ((∀ k p, (L.label k p).Injective) → T.Apart →
      ∀ B, Counted Qrom.all Sum.isRight 1 q d h B → Run.forks L pub T Γ (beside E E₀) B ≤ ε q d h + run (beside E E₀) B)
/-- A reduction that reads the output alone keeps the server's slots, layers and calls, for each mark. All reductions here and
in Theorem 3 are of these three kinds. -/
def OutputLifts : Prop := ∀ (G S W Z P α β Br : Type) (R : G → Type) (V : Z → Type) (rel : S → W → Prop) (d₀ : S × P) l (f : α → β)
    (suspects : α → List Br) holds (B : World R V α) a o j q d h, Counted a o j q d h B →
  Counted a o j q d h (liar rel d₀ l B) ∧ Counted a o j q d h (f <$> B) ∧ Counted a o j q d h (collider suspects holds B)

/-! ## A hash that is a random oracle -/
/-- The chance of naming two points with one hash, or a point that hashes to `zero`. The game asks the points. -/
def breaks {A G N : Type} {RG : G → Type} [Fintype N] [Nonempty N] (E : Env G RG) (zero : N)
    (B : Prog (A ⊕ G) (Two (fun _ => N) RG) (A × A)) : ℝ := (beside (.random fun _ => unif N) E).Pr do
  let x ← B; let u : N ← call (Sum.inl x.1); let v : N ← call (Sum.inl x.2)
  pure (x.1 ≠ x.2 ∧ u = v ∨ u = zero)
/-- **Collisions,** by `Select.Tuples`, beside any side world. For 256 bits the bound reaches 1/2 only past the work `2^127`. -/
def Collisions : Prop := ∀ (A G N : Type) (RG : G → Type) [Fintype N] [Nonempty N] (E : Env G RG) a (zero : N) B (q d h : ℕ),
  Quantum.Tabled E a → Counted (Sum.elim Qrom.all a) Sum.isLeft 1 q d h B → let W := work q d (h + 3)
  breaks (A := A) E zero B ≤ (W ^ 2 + W) / Fintype.card N ∧ (Fintype.card N = 2 ^ 256 → W ≤ 2 ^ 127 → breaks E zero B ≤ 1 / 2)
end Vrf.Transparency.Post
