import Vrf.Hash.OneInput.Statement.Ideal
import Vrf.Hash.Statement.Finder
import Vrf.Hash.Bias.Statement.Schemes
/-! # The one-input VRF: claims

An attacker makes c classical calls of the oracle, q quantum ones in d layers, and N requests. Nothing here counts time. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {Msg X I Q α : Type} {R : Q → Type} (s : Shape Msg)

/-- A claim for programs with c calls, which is the case q = d = 0, and for quantum attackers. -/
def Counted (o : Q → Bool) (P : (I → Prog Q R α) → (q d c : ℕ) → Prop) : Prop :=
  (∀ A c, (∀ i, Law.Calls o (A i) c) → P A 0 0 c) ∧ ∀ (A : Attacker I Q R α) q d c, A.Caps o 1 q d c → P A.shadow q d c
/-- A claim on each good shape over a finite oracle. -/
def Each (P : ∀ {Msg X : Type} [Fintype Msg] [Fintype X] (s : Shape Msg), (s.Pt ↪ X) → Prop) : Prop :=
  ∀ (Msg X : Type) [Fintype Msg] [Fintype X] (s : Shape Msg) (e : s.Pt ↪ X), s.Ok → P s e

/-! ## Correctness and sizes -/
/-- The share of the digests with valid digits. -/
def share : ℝ := (Finset.univ.filter fun z => s.Valid (s.read z)).card / 2 ^ 128
/-- The chance that the search gives up. -/
def miss : ℝ := if ∀ m, s.given m ≠ none then 0 else (1 - share s) ^ s.tries
/-- Under each hash, there is a proof if and only if there is an output. The proof has h siblings and gives the output. -/
def Sound : Prop := ∀ (Msg : Type) (s : Shape Msg) (g : s.Pt → Node) seed salt (c : s.Slot) m,
  let pk := key s (M := Id) g seed salt; let y := eval s (M := Id) g seed pk c m; let π := prove s (M := Id) g seed pk c m
  (π = none ↔ y = none) ∧ ∀ p, π = some p → p.2.2.length = s.h ∧ verify s (M := Id) g pk c m p = y
/-- A fixed input has no proof with the chance `miss`. -/
def Gap : Prop := Each fun {_ X} _ _ s e => ∀ x, (scheme s e).gapAt (rom X) x () = miss s
/-- An attacker names an input with no output. It may corrupt the owners. -/
def Gaps : Prop := Each fun {_ X} _ _ s e => ∀ n (χ : PMF (Fin n → Half)) corrupt N, let S := system s e χ corrupt
  Counted Sum.isLeft fun (A : S.Player S.Entry) q d c => Sends Sum.isLeft A N →
    S.chance (rom X) (fun a t => (· = none) <$> S.output t.1 a t.2.1) A ≤ work q d (c + N + 1) * miss s
/-- The mean number of digests that a search hashes. -/
def trials (m : Msg) : ℝ := (mean (unif (Fin s.tries → Node)) fun row => (choose s (noted row) m).2.length).toReal
def Numbers : Prop := ∀ (Msg : Type) [Nonempty Msg] h, let s := page Msg h
  (h ≤ 27 → s.Ok ∧ (ten h).Ok) ∧ share s * 2 ^ 128 = 454918678781617793203528879683071744 ∧
  (∀ m, 748 < trials s m ∧ trials s m < 748.01) ∧ 1.02 / 2 ^ 253 < miss s ∧ miss s < 1.03 / 2 ^ 253 ∧ miss (ten h) = 0 ∧
  (∀ π, π.2.2.length = h → s.size π = 528 + 32 * h) ∧ (∀ π, π.2.2.length = 20 → (page Msg 20).size π = 1168) ∧
  ∀ π, π.2.2.length = 10 → (ten 10).size π = 384
/-- No point's string in `ref.py` begins another's, on messages below 2^64 bytes. -/
def Encoded : Prop := ∀ (v n : ℕ) (p p' : Point v n Bytes), let ok : Point v n Bytes → Prop := fun
    | .digest _ _ _ m _ | .output _ _ _ _ _ m => m.length < 2 ^ 64
    | _ => True
  ok p → ok p' → p.bytes <+: p'.bytes → p = p'

/-! ## Uniqueness and bias, under any key -/
/-- A verifier makes at most this many calls. -/
def calls : ℕ := s.tries + s.v * s.top + s.h + 2
/-- The points that a verifier hashes, with their hashes. -/
def trace {M : Type → Type _} [Monad M] (H : s.Pt → M Node) (pk : Key) (c : ℕ) (m : Msg) (π : s.Proof) : M (List (s.Pt × Node)) :=
  Prod.snd <$> verify s (M := StateT (List (s.Pt × Node)) M) (fun p l => (fun y => (y, l ++ [(p, y)])) <$> H p) pk c m π []
/-- The first pair of different points with one hash in two traces. -/
def clash (T T' : List (s.Pt × Node)) : Option (s.Pt × s.Pt) :=
  ((T ×ˢ T').find? fun u => u.1.1 ≠ u.2.1 ∧ u.1.2 = u.2.2).map fun u => (u.1.1, u.2.1)
/-- Two different accepted proofs for one key and input name a collision. -/
def Extract : Prop := ∀ (Msg : Type) (s : Shape Msg) (g : s.Pt → Node) pk c m π π', π ≠ π' →
  verify s (M := Id) g pk c m π ≠ none → verify s (M := Id) g pk c m π' ≠ none →
  ∃ u ∈ clash s (trace s (M := Id) g pk c m π) (trace s (M := Id) g pk c m π'), Collides g u
variable (e : s.Pt ↪ X)
abbrev Pair := (scheme s e).Claim × s.Proof
/-- Two different proofs are accepted. -/
def twice (V : Verifier Q R) (E : Env Q R) (A : Unit → Prog Q R (V.Claim × V.Proof)) : ℝ := E.Pr do
  let (c, p) ← A (); let v ← V.verify c.1 c.2.1 c.2.2; let w ← V.verify c.1 c.2.1 p
  pure (v ≠ none ∧ w ≠ none ∧ c.2.2 ≠ p)
/-- **The reduction** runs the owner and both verifications. -/
def finder : Code Unit (Nodes X) (Pair s e) Unit (Nodes X) (s.Pt × s.Pt) := finally' fun (c, p) => do
  let T ← trace s (oracle e) c.1 c.2.1.1 c.2.1.2 c.2.2; let T' ← trace s (oracle e) c.1 c.2.1.1 c.2.1.2 p
  pure ((clash s T T').getD (.rand 0, .rand 0))
/-- For each hash that tables fix, SHA-256 among them, with the reduction's calls and its quantum form. Then the bounds for
a random oracle. -/
def Unique : Prop := ∀ (Msg X : Type) (s : Shape Msg) (e : s.Pt ↪ X), let V := (scheme s e).toVerifier
  (∀ E A, Tabled E All → V.forks E A ≤ twice V E A ∧
    twice V E A ≤ Common.collision E (oracle e) ((finder s e).run A ())) ∧
  Adds (finder s e) All All (2 * calls s) ∧ Rare (twice V (rom X)) All (2 * calls s + 2)
/-- The bounds of Theorem 1, where 3/2^256 becomes (1 + v)/2^256: 17 for the page's 16 chains. -/
def Unbiased : Prop := ∀ (Msg X : Type) [Fintype Msg] (s : Shape Msg) (e : s.Pt ↪ X), s.h ≤ 32 →
  Bias.Bounds (scheme s e).toVerifier (calls s) ((1 + max s.v 2 : ℕ) / 2 ^ 256)

/-! ## Secrecy, for n owners with salts from χ -/
/-- The chance that a point holds an unexposed secret or a marked digest. -/
def δ (n : ℕ) : ℝ := max ((if s.tries = 0 then 0 else 1 / 2 ^ 128) + 1 / 2 ^ 256) (n * 2 ^ s.h / 2 ^ 256)
/-- Two salts or two seeds coincide, or a request meets a search that gives up. -/
def rest {n : ℕ} (χ : PMF (Fin n → Half)) (q d c N : ℕ) : ℝ :=
  pr χ (¬ Function.Injective ·) + (n * 2 ^ s.h) ^ 2 / 2 ^ 256 + work q d (c + N) * miss s
def Owners (P : ∀ {Msg X : Type} [Fintype Msg] [Fintype X] (s : Shape Msg) (_ : s.Pt ↪ X) (n : ℕ), PMF (Fin n → Half) → Bool → Prop) :
    Prop := Each fun s e => s.counter → ∀ n χ corrupt, P s e n χ corrupt
/-- The real game is close to the ideal game of `sim`, which answers an oracle call from one value. -/
def Secret : Prop := Owners fun {_ X} _ _ s e n χ corrupt => (sim s e χ corrupt).Still (fun _ => unif Node) 1 ∧
  ∀ N, Counted Sum.isLeft fun A q d c => Sends Sum.isLeft A N →
    (sim s e χ corrupt).delta (rom X) (fun _ => unif Node) A ≤ 2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N
/-- Any number of challenges. The advantage over a guess is half of this gap. -/
def Pseudorandom : Prop := Owners fun {_ X} _ _ s e n χ corrupt => ∀ N, Counted Sum.isLeft fun A q d c => Sends Sum.isLeft A N →
  |(system s e χ corrupt).pseudorandom (rom X) (fun _ => unif Node) A| ≤ 2 * (2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N)
/-- k guesses. -/
def Unpredictable : Prop := Owners fun {_ X} _ _ s e n χ corrupt => ∀ N k : ℕ, let S := system s e χ corrupt
  Counted Sum.isLeft fun A q d c => Sends Sum.isLeft A N →
    S.chance (rom X) (S.predicts k) A ≤ (√(c * δ s n + k / 2 ^ 256) + 2 * √(d * q * δ s n)) ^ 2 + rest s χ q d c N
/-- At 2^20 slots, up to 2^40 owners and 2^64 requests: (c + 1)/2^128, or (2 Q + 1)/2^64 for Q calls in all, beside the chance
of equal salts. That is at most n²/2^129 for uniform salts. Ten-bit inputs at 2^10 slots have δ ≤ 2^-206. -/
def Level : Prop := ∀ (Msg : Type) (n N : ℕ) (χ : PMF (Fin n → Half)), n ≤ 2 ^ 40 → N ≤ 2 ^ 64 →
  let s := page Msg 20; let equal := pr χ (¬ Function.Injective ·)
  δ s n = 1 / 2 ^ 128 + 1 / 2 ^ 256 ∧ (δ (ten 10) n ≤ 1 / 2 ^ 206 ∧ ∀ q d c, rest (ten 10) χ q d c N ≤ 1 / 2 ^ 156 + equal) ∧
     (χ = unif _ → equal ≤ n ^ 2 / 2 ^ 129) ∧
  (∀ c : ℕ, c ≤ 2 ^ 120 → c * δ s n + rest s χ 0 0 c N ≤ (c + 1) / 2 ^ 128 + equal) ∧
  ∀ q d c : ℕ, d ≤ q → q + c ≤ 2 ^ 64 →
    2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N ≤ (2 * (q + c) + 1) / 2 ^ 64 + equal
/-- With uniform salts, the owners' keys are those of the scheme's key generation, and the games have the same values. -/
def Drawn : Prop := ∀ (Msg X : Type) [Fintype X] (s : Shape Msg) (e : s.Pt ↪ X) n corrupt,
  let S := system s e (unif (Fin n → Half)) corrupt
  let T : System X _ := { (scheme s e).system ((scheme s e).lasting n corrupt) with opens := S.opens }
  (∀ g, fixed g S.start = fixed g T.start) ∧ (∀ (α : Type) (win : S.Goal α) A, S.chance (rom X) win A = T.chance (rom X) win A) ∧
    (∀ A, S.real (rom X) A = T.real (rom X) A) ∧ ∀ μ A, S.pseudorandom (rom X) μ A = T.pseudorandom (rom X) μ A

/-! ## What the counter is for -/
/-- One proof, one call and one guess: the output of m₁, from the values that prove m₀. -/
def reuse (χ : PMF (Fin 1 → Half)) (c : s.Slot) (m₀ m₁ : Msg) : (system s e χ false).Player (List ((Fin 1 × s.Slot × Msg) × Node)) :=
  fun pk => .ask (.inr (.act (.prove 0 (c, m₀) ()))) fun π => π.1.elim (.ret []) fun π =>
    .ask (.inl (e (.output (pk 0) (ix c) (ix 0) π.1 π.2.1 m₁))) fun y => .ret [((0, c, m₁), y)]
/-- Without the counter in the output, this wins with a chance above 748/2^128. With it, no attacker with one call, one request
and one guess reaches 2/2^128. -/
def NeedsCounter : Prop := ∀ (Msg X : Type) [Fintype Msg] [Fintype X] (χ : PMF (Fin 1 → Half)),
  (∀ (e : (page Msg 20 false).Pt ↪ X) c m₀ m₁, m₀ ≠ m₁ → let S := system (page Msg 20 false) e χ false; let A := reuse _ e χ c m₀ m₁
    748 / 2 ^ 128 < S.chance (rom X) (S.predicts 1) A ∧ (∀ pk, Law.Calls Sum.isLeft (A pk) 1) ∧ Sends Sum.isLeft A 1) ∧
  ∀ (e : (page Msg 20).Pt ↪ X), let S := system (page Msg 20) e χ false
    ∀ A, (∀ pk, Law.Calls Sum.isLeft (A pk) 1) → Sends Sum.isLeft A 1 → S.chance (rom X) (S.predicts 1) A < 2 / 2 ^ 128
end Vrf.Hash.OneInput
