import Vrf.Hash.OneInput.Statement
import Vrf.Qrom.Statement.Normal
/-! # Messages by an outer hash

Ten-bit inputs name a slot within a window of 1,024 and carry no message. The output on a message m is H′(pk, window, input, m, y),
where y is the one-input VRF's output and H′ is a second random oracle. The proof is unchanged, and it opens its input on all
messages. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Quantum.Textbook Vrf.Core Vrf.Qrom.Normal
variable {Msg X : Type} (s : Shape Msg) (e : s.Pt ↪ X) {n : ℕ} (χ : PMF (Fin n → Half)) (corrupt : Bool) (D : Type)
/-- The name of an entry: the key, the slot, the input and the message. -/
def label (k : Fin n → Key) (a : (Fin n × s.Slot × Msg) × D) : Key × (s.Slot × Msg) × D := (k a.1.1, a.1.2, a.2)
abbrev onMessages := hashed (system s e χ corrupt) Node Prod.fst (label s D)
/-- The simulator for an outer hash (`Vrf.Qrom.Normal.simulator`), made from `sim`. The calls of both oracles count. The outer hash
adds a guess of a 256-bit value, and two equal keys. -/
def Messages : Prop := Owners fun {_ X} _ _ s e n χ corrupt => ∀ D : Type,
  let M := simulator (Y := Node) Prod.fst (label s D) (sim s e χ corrupt) fun _ => unif Node
  M.Still (fun _ => unif Node) 3 ∧ ∀ N, Counted Sum.isLeft fun (A : (onMessages s e χ corrupt D).Player Prop) q d c =>
    Sends Sum.isLeft A N → M.delta (world (rom X) _ (unif Node)) (fun _ => unif Node) A ≤
      2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N + √(work q d c / 2 ^ 256) + pr χ (¬ Function.Injective ·)
/-- For ten-bit inputs at 2^10 windows and up to 2^40 owners, that is (c + 1)/2^128, or (Q + 1)/2^100 for Q calls in all, beside
twice the chance of equal salts. -/
def SlotLevel : Prop := ∀ (n N q d c : ℕ) (χ : PMF (Fin n → Half)), n ≤ 2 ^ 40 → d ≤ q → let s := ten 10
  2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N + √(work q d c / 2 ^ 256) ≤
    (if q = 0 then (c + 1 : ℝ) / 2 ^ 128 else (q + c + 1 : ℝ) / 2 ^ 100) + pr χ (¬ Function.Injective ·)
/-- The verifier of values, at an input with a message that it does not read. -/
@[reducible] def unread : Verifier X (Nodes X) :=
  { (scheme s e).toVerifier with In := (s.Slot × Msg) × D, verify pk x π := verify s (oracle e) pk x.1.1 x.1.2 π }
/-- Under each pair of hashes, an honest proof gives the owner's output on each message. Under any key, two outputs for one input and
message give a collision to the finder, around a layer that holds H′. An accepted output lies in a set of share ρ with chance
at most W ρ, for the work W. -/
def MessagesBind : Prop := ∀ (Msg X D : Type) (s : Shape Msg) (e : s.Pt ↪ X), let V := (unread s e D).hashed Node; let μ := unif Node
  (∀ g n χ corrupt (seed : Fin n → Node) (salt : Fin n → Half) u (c : s.Slot) i m π, let H := fun p => g (.inl (e p))
    let pk u := key s (M := Id) H (seed u) (salt u); prove s (M := Id) H (seed u) (pk u) c i = some π →
    ∃ y, eval s (M := Id) H (seed u) (pk u) c i = some y ∧ let z := PMF.pure (some (g (.inr ((pk u, (c, i), m), y))))
      fixed g (V.verify (pk u) ((c, i), m) π) = z ∧
      fixed g ((onMessages s e χ corrupt D).output pk ((u, c, i), m) fun u => (seed u, seed u)) = z) ∧
  (∀ E A, Quantum.Tabled E All → V.forks (world E _ μ) A ≤ Common.collision E (oracle e) ((finder s e).run
    ((holding (S := unread s e D) μ fun x => ((x.1.1, x.1.2.1.1, x.1.2.2), x.2)).run A) ())) ∧
  ∀ (T : Key → (s.Slot × Msg) × D → Set Node) (ρ : ℝ), 0 ≤ ρ → (∀ k x, Core.mass μ (T k x) ≤ ρ) →
    Counted All fun A q d c => V.hits (world (rom X) _ μ) T A ≤ work q d (c + 1) * ρ
end Vrf.Hash.OneInput
