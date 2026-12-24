import Vrf.Hash.Bias.Statement.Paths
import Vrf.Hash.Statement.Schemes
/-! # Bias of schemes with one output for each proof, and of the chain tree and the Merkle table -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Y : Type} [Fintype Y] [Nonempty Y] (S : Verifier X fun _ => Y) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out]

/-- The accepted outputs among k claims. `key` gives the key for an input, or refuses the input. -/
def accepted (key : S.In → Option S.PK) {k : ℕ} (l : Fin k → S.In × S.Proof) : Program X Y (List (S.In × S.Out)) :=
  (fun v => (List.ofFn v).filterMap id) <$> each k fun j =>
    (key (l j).1).elim (pure none) fun pk => Option.map ((l j).1, ·) <$> S.verify pk (l j).1 (l j).2
variable (v : ℕ) (c : ℝ)
/-- Core's game on lists. The owner makes any keys and hands in at most k claims. Those under one key show a wanted list. -/
def Lists (join := And) : Prop := ∀ (k : ℕ) (W : S.PK → List (S.In × S.Out) → Prop) (ε : ℝ), 0 ≤ ε →
  (∀ pk, ¬ W pk [] ∧ pr (unif (S.In → S.Out)) (Meets (W pk)) ≤ ε) →
  let P A := S.displays (.random fun _ => unif Y) (fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, (pk, z) ∈ L) fun _ => A
  Both (fun _ => true) (fun A q => Leaves (·.length ≤ k) A → let N : ℝ := q + k * v; P A ≤ N * ε + N ^ 2 * c)
    (fun A q => Leaves (·.length ≤ k) A → let N : ℝ := q + k * v; P A ≤ 10 * N ^ 2 * ε + 10 * N ^ 3 * c) join
/-- Accounts register keys, and then t beacons of 32 bytes are drawn. An input counts under the key of the account that it
names, if it names a drawn beacon. -/
def registered {Acc : Type} (account : S.In → Acc) (beacon : S.In → Node) (t k : ℕ)
    (W : (Acc → S.PK) × (Fin t → Node) → List (S.In × S.Out) → Prop) := steers (fun _ => unif (Fin t → Node))
  (fun f : (Acc → S.PK) × (Fin t → Node) =>
    accepted S (fun i => if ∃ j, beacon i = f.2 j then some (f.1 (account i)) else none) (k := k)) W
/-- Each beacon costs one term. -/
def Accounts (join := And) : Prop := ∀ (Acc : Type) [Fintype Acc] (account : S.In → Acc) (beacon : S.In → Node) (t k : ℕ) W (ε : ℝ),
  0 ≤ ε → (∀ keys, pr (unif ((Fin t → Node) × (S.In → S.Out))) (fun u => Meets (W (keys, u.1)) u.2) ≤ ε) →
  let P := registered S account beacon t k W
  Both Sum.isLeft (fun A q => let N : ℝ := q + k * v + Fintype.card Acc; P A ≤ ε + N ^ 2 * c + t * (N / 2 ^ 256))
    (fun A q => let N : ℝ := q + k * v + Fintype.card Acc; √(P A) ≤ √ε + √(10 * N ^ 3 * c) + t * (2 * N / 2 ^ 128)) join
/-- Core's game on late inputs, where the draw holds a given input with chance at most μ. -/
def Unbiased (join := And) : Prop := ∀ (m : ℕ) (N : Type) (χ : PMF (Fin m → S.In)) (want : S.Fixed m N → (Fin m → Option S.Out) → Prop)
  (μ : ℝ), (∀ i, pr χ (fun x => ∃ j, x j = i) ≤ μ) → 0 ≤ μ → let E := Env.random fun _ : X => unif Y
  let P (b : Bool) A (q : ℕ) := Within (q + m * v + m) c μ b (S.steers E χ want fun _ => A)
    (S.allowed E χ want (fun _ => A) (unif S.Out))
  Both Sum.isLeft (P false) (P true) join
def Bounds : Prop := Lists S v c ∧ Accounts S v c ∧ Unbiased S v c
end Vrf.Hash.Bias
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- A verifier whose outputs are answers of the oracle, and which is in the class with v calls. -/
def OfPaths : Prop := ∀ (X Y Key In Proof : Type) [Fintype Y] [Nonempty Y] [Fintype In]
  (verify : Key → In → Proof → Program X Y (Option Y)) (P : Paths X Y Key In) (v : ℕ) (γ : ℝ), P.Ok γ →
  (∀ pk i π, P.Checks v (fun _ : Unit => some (pk, i)) ((fun y => (y.map ((), ·)).toList) <$> verify pk i π)) →
  Bounds ⟨Key, In, Y, Proof, verify⟩ v (1 / Fintype.card Y + γ)
/-- Theorem 1, third item. A check takes at most L steps, h parents and the output. -/
def ChainTree : Prop := ∀ (X Msg : Type) [Fintype Msg] (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape),
  Bounds (ChainTree.scheme e s).toVerifier (s.L + s.h + 1) (3 / 2 ^ 256)
/-- The same for the Merkle table. A check takes the leaf, h parents and the output. -/
def Table : Prop := ∀ (X Msg : Type) [Fintype Msg] (e : Point Table.Key Half Msg ↪ X) (h : ℕ), h ≤ 32 →
  Bounds (Table.scheme e h).toVerifier (h + 2) (3 / 2 ^ 256)
def Claim : Prop := AnyKey ∧ Late ∧ OfPaths ∧ ChainTree ∧ Table
end Vrf.Hash.Bias
