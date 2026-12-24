import Vrf.Hash.Lms.Statement
import Vrf.Hash.Secrecy.Witness.Controls
/-! # The VRF inside LMS: pins, witnesses and controls -/
noncomputable section
namespace Vrf.Hash.Lms.Witness
open Classical Common Vrf.Core Vrf.Hash.Delay
open Vrf.Hash.Secrecy.Witness (Loses)
variable {Sg Msg X : Type} (s : Shape) (e : Point s.p Sg Msg ↪ X)
/-- A claim on each shape and each place of the points, where there are messages. -/
def Each (P : ∀ {Sg Msg X : Type} (s : Shape), (Point s.p Sg Msg ↪ X) → Prop) : Prop :=
  ∀ (Sg Msg X : Type) [Nonempty Sg] [Nontrivial Msg] (s : Shape) (e : Point s.p Sg Msg ↪ X), P s e

/-! ## Pins -/
/-- An entry is open just if its owner was corrupted, or signed in its slot. Refused acts open nothing. -/
def Opens : Prop := ∀ (Sg Msg X : Type) (s : Shape) (e : Point s.p Sg Msg ↪ X) n corrupt l (y : Fin n × Fin (2 ^ s.h) × Msg),
  System.Opened (S := system s e n corrupt) l y ↔ (.corrupt y.1, true) ∈ l ∨ ∃ m a, (.prove y.1 (y.2.1, m) a, true) ∈ l
/-- One string of each kind, with the tags 0x8080 to 0x8383 of RFC 8554 and 0x8484 for the output. -/
def Tags : Prop := let P := Point 2 Bytes Bytes; let all {n} (b : Fin 256) : Str n := fun _ => b; let r := List.replicate (α := Fin 256)
  (.step (all 1) 258 772 255 (all 5) : P).bytes = r 16 1 ++ [0, 0, 1, 2, 3, 4, 0xff] ++ r 32 5 ∧
  (.pub (all 1) 2 ![all 3, all 4] : P).bytes = r 16 1 ++ [0, 0, 0, 2, 0x80, 0x80] ++ r 32 3 ++ r 32 4 ∧
  (.digest (all 1) 2 (all 3) [4, 5] : P).bytes = r 16 1 ++ [0, 0, 0, 2, 0x81, 0x81] ++ r 32 3 ++ [4, 5] ∧
  (.leaf (all 1) 2 (all 3) : P).bytes = r 16 1 ++ [0, 0, 0, 2, 0x82, 0x82] ++ r 32 3 ∧
  (.inner (all 1) 2 (all 3) (all 4) : P).bytes = r 16 1 ++ [0, 0, 0, 2, 0x83, 0x83] ++ r 32 3 ++ r 32 4 ∧
  (.output (Fin.append (all 1 : Half) (all 3 : Node)) 2 (all 4) [5, 6] : P).bytes =
    r 16 1 ++ [0, 0, 0, 2, 0x84, 0x84] ++ r 32 3 ++ r 32 4 ++ [0, 0, 0, 0, 0, 0, 0, 2, 5, 6]
/-- The digits of `stock.py` on two digests, both kinds of secret, and inhabitants. -/
def Pins : Prop := let s := stock 20 (by decide)
  (s.digits 0 31 = 0 ∧ s.digits 0 32 = 31 ∧ s.digits 0 33 = 224) ∧ (s.digits (fun _ => 255) 0 = 255 ∧ s.digits (fun _ => 255) 33 = 0) ∧
    (∀ k x, keep s k x = .inl k) ∧ (∀ k x, keep (stock 20 (by decide) false) k x = .inr x) ∧
    Nonempty Shape ∧ ∀ (Sg Msg : Type) (s : Shape), Nonempty (Point s.p Sg Msg) ∧ Nonempty (Name s Sg) ∧ Nonempty (Private s)

/-! ## Witnesses -/
/-- The strings below a length. -/
abbrev Short (L : ℕ) := {m : Bytes // m.length < L}
def plain {p L : ℕ} : Point p (Short L) (Short L) → Point p Bytes Bytes
  | .step a q i j x => .step a q i j x | .pub a q y => .pub a q y | .leaf a q K => .leaf a q K | .inner a q l r => .inner a q l r
  | .digest a q C m => .digest a q C m | .output pk q K m => .output pk q K m
/-- The claims cover the byte strings, on messages below a length. -/
def Strings : Prop := ∀ p L : ℕ, L ≤ 2 ^ 64 → Finite (Short L) ∧
  ∃ e : Point p (Short L) (Short L) ↪ Bytes, ∀ a, e a = (plain a).bytes
/-- A signature that the owner gives is accepted with the output, and no attacker finds a gap. -/
def Honest : Prop := Each fun {_ _ X} s e => ∀ n b, let S := system s e n b
  (∀ u x a, S.chance (rom X) (fun π z => do
      let v ← Option.elim π (pure none) ((scheme s e).verify (z.1 u) x); let y ← S.output z.1 (u, x) z.2.1; pure (v ≠ none ∧ v = y))
    (fun _ => .ask (.inr (.act (.prove u x a))) fun π => .ret π.1) = 1) ∧
  ∀ due A, S.chance (rom X) (Scheme.gaps _ due) A = 0
/-- The calls that make a key. -/
def made : ℕ := 2 ^ s.h * (s.p * (s.top + 1) + 3)
/-- The bounds at 2^20 slots: for forks and bias at 2^100 classical calls or 2^64 quantum ones, for secrecy with 2^20 owners at
2^128 or 2^64 calls, and for the controls below. -/
def Level : Prop := ∀ b, let s := stock 20 (by decide) b; let v := calls s
  v = 8694 ∧ birthday (2 ^ 100 + (2 * v + 2 : ℕ)) < 1 / 2 ^ 56 ∧ cubic (2 ^ 64) (2 ^ 64) (0 + (2 * v + 2 : ℕ)) < 1 / 2 ^ 60 ∧
  ((2 ^ 100 + v) ^ 2 * (3 / 2 ^ 256) : ℝ) < 1 / 2 ^ 54 ∧ (10 * (2 ^ 64 + v) ^ 3 * (3 / 2 ^ 256) : ℝ) < 1 / 2 ^ 59 ∧
  (∀ (Sg Msg X : Type) [Fintype Sg] (s : Shape) (e : Point s.p Sg Msg ↪ X) n corrupt A, n ≤ 2 ^ 20 →
    let gap := (layout s e n corrupt).sim.delta (rom X) (fun _ => unif Node) A
    (Plays Sum.isLeft 0 0 (2 ^ 128) A → gap < 1 / 2 ^ 88) ∧ (Plays Sum.isLeft (2 ^ 64) (2 ^ 64) (2 ^ 64) A → gap < 1 / 2 ^ 62)) ∧
  made s < 2 ^ 34 ∧ birthday (3 * made s + 2 : ℕ) < 1 / 2 ^ 186 ∧ birthday (4 * v + 2 : ℕ) < 1 / 2 ^ 226

/-! ## Controls on secrecy -/
/-- A signature gives the slot's output on other messages, and a theft gives all outputs. So less cannot count as open. -/
def Exposed : Prop := Each fun s e => Loses ((scheme s e).system ((scheme s e).lasting 1)) (s.p * s.top + 3) ∧
  Loses ((scheme s e).system { n := 1, shows := fun x y => y.1 = x.1, corrupt := true, theft := fun _ => ∅ }) (s.p * (s.top + 1) + 2)
/-- One owner, whose outputs hash another value in the place of K. -/
@[reducible] def other (K : Private s → Half → ℕ → Prog X (Nodes X) Node) : System X (Nodes X) :=
  Scheme.system { scheme s e with eval := fun pk k x => do some <$> oracle e (.output pk (ix x.1) (← K k pk.salt x.1) x.2) }
    { n := 1, shows := fun x y => y.1 = x.1, corrupt := false }
/-- Without K the output is public. With the leaf in its place, a signature in the next slot shows it. -/
def NeedsK : Prop := Each fun s e => Loses (other s e fun _ _ _ => pure 0) 1 ∧ (0 < s.h → Loses (other s e (leaf s (oracle e))) 1)

/-! ## Controls on uniqueness -/
/-- A verifier that does not check the path. -/
@[reducible] def rootless : Verifier X (Nodes X) := { (scheme s e).toVerifier with
  verify := fun pk x π => do some <$> oracle e (.output pk (ix x.1) (← extract s (oracle e) pk.salt x.1 π) x.2) }
/-- It gives two outputs on two strings that take no call to write. -/
def NeedsRoot : Prop := Each fun {_ _ X} s e => ∀ pk x msg, 1 - birthday (4 * calls s + 2 : ℕ) ≤
  (rootless s e).forks (rom X) fun _ => pure ((pk, x, msg, 0, fun _ => 0, []), msg, 0, fun _ => 1, [])
/-- Two levels, as in HSS: leaf q of the upper tree signs the key of a lower tree, and K comes from leaf q' of the lower tree. -/
def lower {M : Type → Type _} [Monad M] (H : Point s.p Key Msg → M Node) (pk : Key) (q q' : ℕ) (m : Msg) (π π' : Proof s Key) :
    M (Option Node) := do
  let a ← verify s H pk q m π; let b ← verify s H π.1 q' m π'; let K ← extract s H π.1.salt q' π'
  if a ≠ none ∧ b ≠ none then some <$> H (.output pk (ix (2 ^ s.h * q + q')) K m) else pure none
variable (e : Point s.p Key Msg ↪ X)
@[reducible] def levels : Verifier X (Nodes X) := ⟨Key, (Fin (2 ^ s.h) × Fin (2 ^ s.h)) × Msg, Node, Proof s Key × Proof s Key,
  fun pk x π => lower s (oracle e) pk x.1.1 x.1.2 x.2 π.1 π.2⟩
/-- The owner makes two lower keys, under the identifiers a and b, and signs both with one upper leaf. -/
def resigns (k : Private s) (id a b : Half) (x : (levels s e).In) (_ : Unit) :
    Prog X (Nodes X) ((levels s e).Claim × (levels s e).Proof) := do
  let H := oracle e; let pk ← key s H k id
  let π (a : Half) : Prog X (Nodes X) (levels s e).Proof := do
    let low ← key s H k a; pure (← sign s H k pk x.1.1 low 0, ← sign s H k low x.1.2 0 0)
  pure ((pk, x, ← π a), ← π b)
/-- The VRF forks, with the work of seven keys. This does not matter for signatures, which need not be unique. -/
def TwoLevels : Prop := ∀ (Msg X : Type) (s : Shape) (e : Point s.p Key Msg ↪ X) k id a b x, a ≠ b →
  Law.Calls All (resigns s e k id a b x ()) (7 * made s) ∧
    1 - birthday (3 * made s + 2 : ℕ) ≤ (levels s e).forks (rom X) (resigns s e k id a b x)
def Claim : Prop := Opens ∧ Tags ∧ Pins ∧ Strings ∧ Honest ∧ Level ∧ Exposed ∧ NeedsK ∧ NeedsRoot ∧ TwoLevels
end Vrf.Hash.Lms.Witness
