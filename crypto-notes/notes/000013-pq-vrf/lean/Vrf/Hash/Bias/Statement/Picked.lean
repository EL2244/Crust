import Vrf.Hash.Bias.Statement.Schemes
/-! # Bias where accounts pick their names when they register -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Y : Type} [Fintype Y] [Nonempty Y] (S : Verifier X fun _ => Y) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out]

/-- The key of the first entry with the name n. -/
def keyOf {Name Key : Type} {a : ℕ} (r : Fin a → Name × Key) (n : Name) : Option Key :=
  ((List.ofFn r).find? fun z => z.1 = n).map (·.2)
/-- The owner registers a names with a key each, and then t beacons of 32 bytes are drawn. An input counts under the key of the
name that it holds, if that name is registered and the input names a drawn beacon. -/
def enrolled {Name : Type} (account : S.In → Name) (beacon : S.In → Node) (a t k : ℕ)
    (W : (Fin a → Name × S.PK) × (Fin t → Node) → List (S.In × S.Out) → Prop) := steers (fun _ => unif (Fin t → Node))
  (fun f : (Fin a → Name × S.PK) × (Fin t → Node) =>
    accepted S (fun i => if ∃ j, beacon i = f.2 j then keyOf f.1 (account i) else none) (k := k)) W
/-- The bounds of `Accounts`, where N counts the a registered names and not all possible ones. -/
def Picked (v : ℕ) (c : ℝ) : Prop := ∀ (Name : Type) (account : S.In → Name) (beacon : S.In → Node) (a t k : ℕ) W (ε : ℝ),
  0 ≤ ε → (∀ r, pr (unif ((Fin t → Node) × (S.In → S.Out))) (fun u => Meets (W (r, u.1)) u.2) ≤ ε) →
  let P := enrolled S account beacon a t k W
  Both Sum.isLeft (fun A q => let N : ℝ := q + k * v + a; P A ≤ ε + N ^ 2 * c + t * (N / 2 ^ 256))
    fun A q => let N : ℝ := q + k * v + a; √(P A) ≤ √ε + √(10 * N ^ 3 * c) + t * (2 * N / 2 ^ 128)
end Vrf.Hash.Bias
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- The class of schemes, the chain tree and the Merkle table. -/
def PickedClaim : Prop := (∀ (X Y Key In Proof : Type) [Fintype Y] [Nonempty Y] [Fintype In]
    (verify : Key → In → Proof → Program X Y (Option Y)) (P : Paths X Y Key In) (v : ℕ) (γ : ℝ), P.Ok γ →
    (∀ pk i π, P.Checks v (fun _ : Unit => some (pk, i)) ((fun y => (y.map ((), ·)).toList) <$> verify pk i π)) →
    Picked ⟨Key, In, Y, Proof, verify⟩ v (1 / Fintype.card Y + γ)) ∧
  (∀ (X Msg : Type) [Fintype Msg] (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape),
    Picked (ChainTree.scheme e s).toVerifier (s.L + s.h + 1) (3 / 2 ^ 256)) ∧
  ∀ (X Msg : Type) [Fintype Msg] (e : Point Table.Key Half Msg ↪ X) (h : ℕ), h ≤ 32 →
    Picked (Table.scheme e h).toVerifier (h + 2) (3 / 2 ^ 256)
end Vrf.Hash.Bias
