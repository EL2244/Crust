import Vrf.Hash.Secrecy.Statement
/-! # Guesses at unexposed outputs (d-hash, the comparison with AES-128)

The game is `System.predicts` of Vrf.Core: one of the attacker's first g guesses is the output of an entry that is not open and
was not asked for. The bounds count the attacker's hash queries alone, and requests are free. -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
variable {X : Type} (S : System X fun _ => Node)

/-- Prediction that counts only where the public data meet C. -/
def predictsOn (C : S.Pub → Prop) (g : ℕ) : S.Goal (List (S.Entry × S.Out)) := fun l s => (C s.1 ∧ ·) <$> S.predicts g l s
/-- With q quantum queries in d layers and h classical ones, g guesses at 256-bit outputs win with at most this chance. A point
holds an unknown value with chance δ, and values coincide with chance ε. -/
def Unguessed (win : ℕ → S.Goal (List (S.Entry × S.Out))) (δ ε : ℝ) : Prop := ∀ A (g q d h : ℕ), Plays Sum.isLeft q d h A →
  S.chance (rom X) (win g) A ≤ (2 * √(q * d * δ) + √(h * δ + g / 2 ^ 256)) ^ 2 + ε
/-- The four systems of `Claim`, with the same δ and ε. -/
def Guessed : Prop :=
  (∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (δ : ℝ),
    (∀ corrupt, n * 2 ^ s.h * s.L / 2 ^ 256 ≤ δ → let S := chainSystem e s n corrupt
      Unguessed S S.predicts δ ((n * (2 ^ s.h * (s.L + 2) + 1)) ^ 2 / 2 ^ 257)) ∧
    (n * 2 ^ s.h * (s.L + 1) / 2 ^ 256 ≤ δ → let S := Forward.system s e n
      Unguessed S S.predicts δ ((n * (2 ^ s.h * (s.L + 4))) ^ 2 / 2 ^ 257))) ∧
  ∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) (h n : ℕ) corrupt, h ≤ 32 → n ≤ 2 ^ 128 → let S := Table.system e h n corrupt
    Unguessed S S.predicts (1 / 2 ^ 128) ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129) ∧
    Unguessed S (predictsOn S Apart) (1 / 2 ^ 128) (((n * (3 * 2 ^ h + 2)) ^ 2 + n ^ 2 * 2 ^ h) / 2 ^ 257)
/-- The figures of the page for one guess, where q, or q + h, counts all queries. -/
def OneGuess (win : S.Goal (List (S.Entry × S.Out))) (ε : ℝ) : Prop :=
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → S.chance (rom X) win A ≤ q / 2 ^ 128 + 1 / 2 ^ 256 + ε) ∧
  ∀ (A : Attacker S.Pub _ (Two (fun _ => Node) S.Reply) _) (q h : ℕ), A.Caps Sum.isLeft 1 q q h →
    S.chance (rom X) win A.shadow ≤ (2 * (q + h) / 2 ^ 64 + 1 / 2 ^ 128) ^ 2 + ε
/-- Up to 2^40 keys of up to 2^20 slots. Where no term for equal salts enters, the quantum figure is below 4.1 Q²/2^128 for
Q ≥ 1 queries. -/
def GuessPage : Prop :=
  (∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) corrupt, 2 ^ s.h * s.L ≤ 2 ^ 20 → n ≤ 2 ^ 40 →
    OneGuess _ ((chainSystem e s n corrupt).predicts 1) (1 / 2 ^ 133) ∧ OneGuess _ ((Forward.system s e n).predicts 1) (1 / 2 ^ 132)) ∧
  (∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) (h n : ℕ) corrupt, h ≤ 20 → n ≤ 2 ^ 40 → let S := Table.system e h n corrupt
    OneGuess S (S.predicts 1) (1 / 2 ^ 133 + n ^ 2 / 2 ^ 129) ∧ OneGuess S (predictsOn S Apart 1) (1 / 2 ^ 133)) ∧
  ∀ Q : ℝ, 1 ≤ Q → (2 * Q / 2 ^ 64 + 1 / 2 ^ 128) ^ 2 + 1 / 2 ^ 132 ≤ 4.1 * Q ^ 2 / 2 ^ 128
end Vrf.Hash.Secrecy
