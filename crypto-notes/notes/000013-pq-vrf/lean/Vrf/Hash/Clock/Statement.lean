import Quantum.Lift.Statement.Gains
import Vrf.Hash.Clock.Statement.Game
/-! # Theorem 7: clocked keys are forward secure

Messages are of any finite type, such as the strings below a fixed length. The oracle has any domain X, and e places the
points of one owner in X, so the bounds hold for each salt. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum

/-- The most hashes that a verifier makes: digest, chains, clock, leaf and path. -/
def Shape.checks (s : Shape) : ℕ := 1 + (s.c.v * s.c.top - s.c.sum) + (s.w - 1) + 1 + s.g
/-- A bound on the chance that two seeds of runs, or two seeds of keys, coincide. -/
def Shape.clash (s : Shape) : ℝ := ((2 ^ (s.h - s.a)) ^ 2 + (2 ^ s.h) ^ 2) / 2 ^ 256
/-- A second preimage, then repeated digits or an unexposed value, from what the thief gains on hidden points. -/
def Shape.bound (s : Shape) (v : Gains) : ℝ :=
  let μ : ℝ := 1 / 2 ^ 128; let x := v.hideX 1 0 μ; let y := v.hideE 1 0 μ
  s.clash + (√(s.checks * μ + y) + x) ^ 2 + (√((√(μ + y) + x) ^ 2 + μ + y) + x) ^ 2
/-- A claim on each thief against the roots in the public key. -/
def Listed (P : ∀ {I Q α : Type} {R : Q → Type}, Shape → (Q → Bool) → ((I → Prog Q R α) → ℝ) → Prop) : Prop :=
  ∀ (s : Shape) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point s (Pk × Msg) ↪ X) (other : Calls X Aux) pk,
    Off e other → P s Sum.isLeft ((clocked (oracle e) (.listed other pk)).forges (rom X))
/-- **The theorem,** from the rule on hiding. -/
def FromRule : Prop := Listed fun s o forges => FromGains o fun A v => forges A ≤ s.bound v
/-- For q classical queries. With the verifier's hashes counted as queries, as on the page, this is below 4 q / 2^128. -/
def Counted : Prop := Listed fun s o forges => ∀ A (q : ℕ), (∀ i, Law.Calls o (A i) q) →
  forges A ≤ (3 * q + s.checks + 2) / 2 ^ 128 + s.clash ∧ forges A ≤ 4 * (q + s.checks) / 2 ^ 128
/-- For q quantum queries in d rounds and c classical ones. With all hashes counted alike, as on the page, this is below
24 q² / 2^128. -/
def Superposed : Prop := Listed fun {I Q α R} s o forges => ∀ (A : Attacker I Q R α) (q d c : ℕ), A.Caps o 1 q d c →
  forges A.shadow ≤ ((√(s.checks + c) + 2 * √(d * q)) ^ 2 + (2 * √(1 + c) + 4 * √(d * q)) ^ 2) / 2 ^ 128 + s.clash ∧
  (d ≤ q → forges A.shadow ≤ 20 * (q + c + s.checks) ^ 2 / 2 ^ 128 + s.clash ∧
    forges A.shadow ≤ 24 * (q + c + s.checks) ^ 2 / 2 ^ 128)
/-- **Under a VRF's tree,** add a collision among the thief's queries, the upper tree and one path in it. -/
def Hung : Prop := ∀ (s : Shape) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point s (Pk × Msg) ↪ X) (t : Top ↪ X) other pk,
  Disjoint (Set.range e) (Set.range t) → Off e other → Off t other → let n := 2 * 2 ^ (s.h - s.g) + (s.h - s.g)
  let P A v := (clocked (oracle e) (.hung (Aux := Aux) t other pk)).forges (rom X) A ≤ s.bound v + v.collide 1 n (1 / 2 ^ 256)
  FromGains Sum.isLeft P ∧ ForClassical Sum.isLeft P ∧ ForQuantum Sum.isLeft P
/-- The collision fits within the page's figures, so they hold under a VRF's tree too. -/
def HungFigures : Prop := ∀ (s : Shape) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point s (Pk × Msg) ↪ X) (t : Top ↪ X)
  other pk, Disjoint (Set.range e) (Set.range t) → Off e other → Off t other →
  let S := clocked (oracle e) (.hung (Aux := Aux) t other pk)
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → S.forges (rom X) A ≤ 4 * (q + s.checks) / 2 ^ 128) ∧
  ∀ (A : Attacker _ _ (Two _ S.Reply) _) (q d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q →
    S.forges (rom X) A.shadow ≤ 24 * (q + c + s.checks) ^ 2 / 2 ^ 128
/-- The game answers an oracle call by that call and keeps its state, so a shadow plays the quantum game. -/
def Pointwise : Prop := ∀ (Q Msg : Type) (R : Q → Type) (S : Evolving Q R Msg) win,
  Law.Pointwise Sum.isLeft (fun _ => true) 1 (S.game win).host

/-! ## Honest runs -/
/-- The owner's state after requests, where none lets a slot pass. -/
def after {s : Shape} {Msg : Type} (g : Point s Msg → Node) (u : State s) (l : List (Option Msg)) : State s :=
  l.foldl (fun u c => c.elim (tick (M := Id) g u) fun m => (sign (M := Id) g u m).2) u
/-- Under each hash, a signature that the owner releases in slot t implies the root of its tree, and moves the owner to t + 1. -/
def Correct : Prop := ∀ (s : Shape) (Msg : Type) (g : Point s Msg → Node) (x : Node) l m σ,
  let k := keygen (M := Id) g x; let u := after g k.2 l; u.now < s.N → (sign (M := Id) g u m).1 = some σ →
    root (M := Id) g u.now m σ = some (k.1 (s.tree (σ.key u.now))) ∧ (sign (M := Id) g u m).2.now = u.now + 1
/-- One slot. A request asks for a signature, and the slot passes whether one is released or not. -/
def slot {s : Shape} {Msg : Type} (g : Point s Msg → Node) (u : State s) (c : Option Msg) : State s :=
  c.elim (tick (M := Id) g u) fun m => let r := sign (M := Id) g u m; if r.1.isSome then r.2 else tick (M := Id) g r.2
/-- Over the slots l, the numbers of signatures released and of keys erased because no counter fits. -/
def served {s : Shape} {Msg : Type} (g : Point s Msg → Node) (u : State s) : List (Option Msg) → ℕ × ℕ
  | [] => 0
  | c :: l => served g (slot g u c) l + c.elim 0 fun m => ((sign (M := Id) g u m).1.toList.length,
      (u.keys.takeWhile fun e => least (M := Id) g e.1 e.2.2 u.now m = none).length)
/-- **The owner signs.** After any k runs, each request in the next run is served while keys are left. A run has m keys, less
those for which no counter fits. -/
def Serves : Prop := ∀ (s : Shape) (Msg : Type) (g : Point s Msg → Node) (x : Node) (k : ℕ) (l l' : List (Option Msg)),
  k < 2 ^ (s.h - s.a) → l.length = k * s.w → l'.length ≤ s.w →
  let r := served g (l.foldl (slot g) (keygen (M := Id) g x).2) l'; r.1 = min (l'.countP (·.isSome)) (s.m - r.2)
/-- The verifier makes at most `checks` hashes. -/
def Checks : Prop := ∀ (s : Shape) (X Msg : Type) (e : Point s Msg ↪ X) t m σ,
  (root (oracle e) t m σ).Calls (fun _ => true) s.checks
/-- With 16 chains of 256 values, no counter fits with chance about 2^-15.8 for 13 bits, and below 2^-126 for 16 bits. -/
def Fails : Prop := ∀ (s : Shape) (X Msg : Type) (e : Point s Msg ↪ X) k r t m, s.c = .bytes →
  let p := (rom X).Pr ((· = none) <$> least (oracle e) k r t m)
  (s.a = 3 → 2 ^ (-15.85 : ℝ) < p ∧ p < 2 ^ (-15.8 : ℝ)) ∧ (s.a = 0 → p < 2 ^ (-126 : ℝ))

/-! ## The page's numbers -/
/-- Eight keys for each 1,024 of 2^20 slots, in trees of height g. -/
def eights (g : Fin 14) : Shape := ⟨.bytes, 1024, 3, g, 13, by decide, by decide, by omega, by decide⟩
/-- A key for each of 2^20 slots: runs of one slot, a clock of one value and a counter of 16 bits. -/
def singles (g : Fin 21) : Shape := ⟨.bytes, 1, 0, g, 20, by decide, by decide, by omega, by decide⟩
def Numbers : Prop :=
  (∀ g, (eights g).N = 2 ^ 20 ∧ (eights g).tries = 2 ^ 13 ∧ (eights g).clash < 1 / 2 ^ 229) ∧ (eights 13).checks = 3078 ∧
  (∀ g, (singles g).N = 2 ^ 20 ∧ (singles g).tries = 2 ^ 16 ∧ (singles g).clash = 1 / 2 ^ 215) ∧ (singles 20).checks = 2062
/-- A signature without its path: clock, counter and chain values. -/
def Chains.size (c : Chains) : ℕ := 16 + c.b + 16 * c.v
/-- A signature with its path, after an opening of b bytes and the path of the upper tree. -/
def Shape.hungSize (s : Shape) (b : ℕ) : ℕ := b + 32 * (s.h - s.g) + (s.c.size + 16 * s.g)
def Sizes : Prop :=
  (∀ (s : Shape) (σ : Sig s), σ.path.length = s.g → σ.bytes.length = s.c.size + 16 * s.g) ∧ Chains.bytes.size = 274 ∧
  (∀ (s : Shape) (σ σ' : Sig s), σ.bytes = σ'.bytes → σ = σ') ∧
  (eights 13).hungSize 0 = 482 ∧ (eights 13).hungSize 32 = 514 ∧ (singles 20).hungSize 0 = 594 ∧
  (eights 4).hungSize 32 = 658 ∧ (eights 3).hungSize 32 = 674 ∧ (singles 10).hungSize 32 = 786 ∧ (singles 0).hungSize 16 = 930
/-- The share of wins that m keys do not serve in a run of w slots, each won with chance p. S is the set of wins. By `Serves`
this is the owner's loss in runs where each key that is tried has a counter. -/
def forfeit (w m : ℕ) (p : ℝ) : ℝ :=
  (∑ S : Finset (Fin w), p ^ S.card * (1 - p) ^ (w - S.card) * (S.card - min S.card m : ℕ)) / (w * p)
def Forfeits : Prop := 2 ^ (-19.5 : ℝ) < forfeit 1024 8 (1 / 1000) ∧ forfeit 1024 8 (1 / 1000) < 2 ^ (-19 : ℝ)
/-- The inputs of ref.py differ for different points, so they give the maps e and t. -/
def Encodes : Prop := ∀ (s : Shape) (n : ℕ) (ρ : Half), let short : Point s (Str n × Bytes) → Prop
    | .digest _ _ _ m _ => m.2.length + 4 < 2 ^ 64 | _ => True
  Set.InjOn (Point.bytes ρ) {p | short p} ∧ Function.Injective Top.bytes ∧ ∀ (p : Point s (Str n × Bytes)) x, p.bytes ρ ≠ Top.bytes x
end Vrf.Hash.Clock
