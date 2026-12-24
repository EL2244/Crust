import Vrf.Hash.Secrecy.Statement.Table
import Vrf.Hash.Secrecy.Statement.Forward
/-! # Pseudorandomness of the chain tree and the Merkle table (d-hash, Theorem 1, second item)

The ideal game is `Sim.game` of Vrf.Core: outputs are a random function of owner, position and message, and the simulator reads
it only at entries that are open. There are n owners. The bounds count the attacker's hash queries alone, and requests are free. -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
variable {X : Type} {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out]

/-- The system is close to the ideal game of M, if a point holds an unknown value with chance δ and values coincide with chance ε.
The attacker makes q quantum queries in d layers and h classical ones. -/
structure Secret (M : S.Sim) (δ ε : ℝ) : Prop where
  still : M.Still (fun _ => unif S.Out) 1
  ideal : ∀ A (q d h : ℕ), Plays Sum.isLeft q d h A → Ideal M A (2 * √(q * d * δ)) (h * δ + ε) ∧
    M.delta (rom X) (fun _ => unif S.Out) A ≤ 2 * √(q * d * δ) + h * δ + ε
  /-- Pseudorandomness, with any number of challenges. -/
  tested : ∀ (A : S.Tester) (q d h : ℕ), Plays Sum.isLeft q d h A →
    |S.pseudorandom (rom X) (fun _ => unif S.Out) A| ≤ 2 * (2 * √(q * d * δ) + h * δ + ε)
/-- The attacker whose yes counts only where the public data meet C. -/
def only {K Q : Type} {R : Q → Type} (C : K → Prop) (A : K → Prog Q R Prop) (k : K) : Prog Q R Prop := (C k ∧ ·) <$> A k
/-- The same claims for such attackers. -/
structure SecretOn (M : S.Sim) (C : S.Pub → Prop) (δ ε : ℝ) : Prop where
  still : M.Still (fun _ => unif S.Out) 1
  ideal : ∀ A (q d h : ℕ), Plays Sum.isLeft q d h A → Ideal M (only C A) (2 * √(q * d * δ)) (h * δ + ε) ∧
    M.delta (rom X) (fun _ => unif S.Out) (only C A) ≤ 2 * √(q * d * δ) + h * δ + ε
  tested : ∀ (A : S.Tester) (q d h : ℕ), Plays Sum.isLeft q d h A →
    |S.pseudorandom (rom X) (fun _ => unif S.Out) (only C A)| ≤ 2 * (2 * √(q * d * δ) + h * δ + ε)

/-- There are n 2^h L secrets, and n (2^h (L + 2) + 1) values. Corruption may be allowed. -/
def Chain : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) corrupt (δ : ℝ),
  n * 2 ^ s.h * s.L / 2 ^ 256 ≤ δ → Secret (chainLayout e s n corrupt).sim δ ((n * (2 ^ s.h * (s.L + 2) + 1)) ^ 2 / 2 ^ 257)
/-- The last term pays for two equal salts. -/
def Merkle : Prop := ∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) (h n : ℕ) corrupt, h ≤ 32 → n ≤ 2 ^ 128 →
  Secret (Table.layout e h n corrupt).sim (1 / 2 ^ 128) ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129)
/-- The honest salts differ. -/
def Apart {n : ℕ} (k : Fin n → Table.Key) : Prop := Function.Injective fun u => (k u).salt
/-- If a yes counts only where the honest salts differ, n² 2^h/2^257 takes the place of that term. -/
def Salted : Prop := ∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) (h n : ℕ) corrupt, h ≤ 32 → n ≤ 2 ^ 128 →
  SecretOn (Table.layout e h n corrupt false).sim Apart (1 / 2 ^ 128) (((n * (3 * 2 ^ h + 2)) ^ 2 + n ^ 2 * 2 ^ h) / 2 ^ 257)
/-- Forward security. -/
def Erases : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (δ : ℝ),
  n * 2 ^ s.h * (s.L + 1) / 2 ^ 256 ≤ δ → Secret (Forward.layout s e n).sim δ ((n * (2 ^ s.h * (s.L + 4))) ^ 2 / 2 ^ 257)
/-- The figures of the page, q/2^128 and 2q/2^64, where q counts all queries. -/
def Figures (M : S.Sim) (ε : ℝ) (C : S.Pub → Prop := fun _ => True) : Prop := M.Still (fun _ => unif S.Out) 1 ∧
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → M.delta (rom X) (fun _ => unif S.Out) (only C A) ≤ q / 2 ^ 128 + ε) ∧
  ∀ (A : Attacker S.Pub _ (Two (fun _ => Node) S.Reply) Prop) (q h : ℕ), A.Caps Sum.isLeft 1 q q h →
    M.delta (rom X) (fun _ => unif S.Out) (only C A.shadow) ≤ 2 * (q + h) / 2 ^ 64 + ε
/-- Up to 2^40 keys of up to 2^20 slots: chain trees of any shape, or tables. -/
def Page : Prop :=
  (∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) corrupt, 2 ^ s.h * s.L ≤ 2 ^ 20 → n ≤ 2 ^ 40 →
    Figures (chainLayout e s n corrupt).sim (1 / 2 ^ 133) ∧ Figures (Forward.layout s e n).sim (1 / 2 ^ 132)) ∧
  ∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) (h n : ℕ) corrupt, h ≤ 20 → n ≤ 2 ^ 40 →
    Figures (Table.layout e h n corrupt).sim (1 / 2 ^ 133 + n ^ 2 / 2 ^ 129) ∧
    Figures (Table.layout e h n corrupt false).sim (1 / 2 ^ 133) Apart
/-- An opening hands over the power to prove: under each hash g, an honest proof, walked down its chain, is accepted at each
earlier position on each message, with the true output. -/
def Hands : Prop := ∀ (Msg : Type),
  (∀ (g : Point Node Node Msg → Node) (s : ChainTree.Shape) seed (p p' : s.Pos) m, p'.1 = p.1 → p'.2 ≤ p.2 →
    let pk := ChainTree.key (M := Id) g s seed; let π := ChainTree.prove (M := Id) g s seed p
    ChainTree.verify (M := Id) g s pk p' m (ChainTree.down (M := Id) g (p.2 - p'.2) π.1, π.2) =
      some (ChainTree.eval (M := Id) g s seed pk p' m)) ∧
  ∀ (g : Point Table.Key Half Msg → Node) h seed c m, let pk := Hash.Table.key (M := Id) g h seed
    Table.verify (M := Id) g h pk c m (Table.prove (M := Id) g h seed pk c) = some (Table.eval (M := Id) g h seed pk c m)
/-- The same for the chain tree with a seed tree. After t erasures the owner proves just the chains from t on. -/
def Forward.Hands : Prop := ∀ (Msg : Type) (g : Point Node Node Msg → Node) (s : ChainTree.Shape) seed (t : ℕ) (p : s.Pos),
  let k := (Forward.tick (M := Id) g s)^[t] (Forward.keygen (M := Id) g s seed)
  k.pk = (Forward.keygen (M := Id) g s seed).pk ∧ (p.1 < t → Forward.prove (M := Id) g s k p = none) ∧
  (t ≤ p.1 → ∃ π, Forward.prove (M := Id) g s k p = some π ∧ ∀ (p' : s.Pos) m, p'.1 = p.1 → p'.2 ≤ p.2 →
    ChainTree.verify (M := Id) g s k.pk p' m (ChainTree.down (M := Id) g (p.2 - p'.2) π.1, π.2) =
      some (ChainTree.output (M := Id) g s k.pk p' (Forward.secret (M := Id) g s [(1, seed)] p'.1 (p'.2 + 1)) m))
def Claim : Prop := Chain ∧ Merkle ∧ Salted ∧ Erases ∧ Page ∧ Hands ∧ Forward.Hands
end Vrf.Hash.Secrecy
