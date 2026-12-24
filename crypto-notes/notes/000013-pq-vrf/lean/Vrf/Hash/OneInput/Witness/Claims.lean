import Vrf.Hash.OneInput.Statement.Messages
import Vrf.Core.Statement.Laws
/-! # The one-input VRF: witnesses and controls -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {Msg X : Type} (s : Shape Msg) (e : s.Pt ↪ X) {n : ℕ} (χ : PMF (Fin n → Half))

/-- The strings below a length. -/
abbrev Short (L : ℕ) := {m : Bytes // m.length < L}
def plain {v n L : ℕ} : Point v n (Short L) → Point v n Bytes
  | .slot s c => .slot s c | .rand k => .rand k | .start k i => .start k i | .step t a j x => .step t a j x
  | .leaf t c r y => .leaf t c r y | .parent l r => .parent l r | .digest pk c r m t => .digest pk c r m t
  | .output pk c t r y m => .output pk c t r y m
/-- The claims cover the strings of `ref.py`, in an oracle on all strings below some length. -/
def Strings : Prop := ∀ v n L : ℕ, L ≤ 2 ^ 64 → Finite (Short L) ∧
  ∃ (B : ℕ) (e : Point v n (Short L) ↪ Short B), ∀ p, (e p).1 = (plain p).bytes
/-- The strings of one point of each kind, where a field of equal bytes is written as its length and its byte. A chain step names
32 times the slot plus the chain, and the position that it leaves. A parent has its left child first. -/
def Spelled : Prop := let f (k : ℕ) (x : Fin 256) := List.replicate k x; let a (c : Char) : Fin 256 := .ofNat _ c.toNat
  let b (p : Point 2 16 Bytes) := p.bytes; let y : Fin 2 → Node := ![fun _ => 5, fun _ => 6]
  b (.slot (fun _ => 1) 258) = a 's' :: f 32 1 ++ [0, 0, 1, 2] ∧ b (.rand fun _ => 1) = a 'r' :: f 32 1 ∧
  b (.start (fun _ => 1) 2) = a 'k' :: f 32 1 ++ [0, 0, 0, 2] ∧
  b (.step (fun _ => 1) 2 259 fun _ => 4) = a 'W' :: f 16 1 ++ [0, 0, 0, 2, 1, 3] ++ f 32 4 ∧
  b (.leaf (fun _ => 1) 2 (fun _ => 4) y) = a 'o' :: f 16 1 ++ [0, 0, 0, 2] ++ f 16 4 ++ f 32 5 ++ f 32 6 ∧
  b (.parent (fun _ => 1) fun _ => 2) = a 't' :: f 32 1 ++ f 32 2 ∧
  b (.digest (fun _ => 1) 2 (fun _ => 4) [7, 8] 3) = a 'd' :: f 48 1 ++ [0, 0, 0, 2] ++ f 16 4 ++ f 7 0 ++ [2, 7, 8, 0, 0, 0, 3] ∧
  b (.output (fun _ => 1) 2 3 (fun _ => 4) y [7, 8]) =
    a 'Y' :: f 48 1 ++ [0, 0, 0, 2, 0, 0, 0, 3] ++ f 16 4 ++ f 32 5 ++ f 32 6 ++ f 7 0 ++ [2, 7, 8] ∧
  ∀ (g : (page Bytes 1).Pt → Node) t x z, run _ (M := Id) g t 1 2 3 5 x = g (.step t 34 4 (g (.step t 34 3 x))) ∧
    climb (par _ (M := Id) g) 0 1 x [z] = g (.parent z x)
/-- One proof opens its input alone, also if it is asked for again. A refusal opens nothing. Two proofs open their slot
alone, and corruption opens all of its owner's slots. Under the outer hash a proof opens its input on each message. -/
def Pins : Prop := ∀ (Msg X : Type) (s : Shape Msg) (e : s.Pt ↪ X) (χ : PMF (Fin 2 → Half)) b (c c' : s.Slot) (m m' m'' : Msg),
  m ≠ m' → c ≠ c' → let O := (system s e χ b).opens; let p m : (scheme s e).Act 2 := .prove 0 (c, m) ()
  O [(p m, true)] (0, c, m) ∧ ¬ O [(p m, true), (p m, true)] (0, c, m') ∧ ¬ O [(p m, true), (p m', false)] (0, c, m') ∧
    O [(p m, true), (p m', true)] (0, c, m'') ∧ ¬ O [(p m, true), (p m', true)] (0, c', m) ∧
    ¬ O [(p m, true), (p m', true)] (1, c, m) ∧ O [(.corrupt 0, true)] (0, c, m) ∧ ¬ O [(.corrupt 0, false)] (0, c, m) ∧
    ¬ O [(.corrupt 1, true)] (0, c, m) ∧
    ∀ (D : Type) (x : D), let O' := (onMessages s e χ b D).opens; O' [(p m, true)] ((0, c, m), x) ∧ ¬ O' [(p m, true)] ((0, c, m'), x)
/-- The scheme, the owners and the hash of messages run the algorithms. Claims on each shape, or for owners, cover both forms of the
page. -/
def Wraps : Prop := (∀ (Msg X D : Type) (s : Shape Msg) (e : s.Pt ↪ X) n χ b pk k x π, let S := system (n := n) s e χ b
    (scheme s e).verify pk x π = verify s (oracle e) pk x.1 x.2 π ∧ (scheme s e).eval pk k x = eval s (oracle e) k pk x.1 x.2 ∧
    (scheme s e).prove pk k x () = (fun π => ((π, ()), k)) <$> prove s (oracle e) k pk x.1 x.2 ∧ ∀ pks σ u (m : D),
      S.output pks (u, x) σ = eval s (oracle e) (σ u).1 (pks u) x.1 x.2 ∧
      S.act pks (.corrupt u) σ = pure (if b then some (σ u).2 else none, σ) ∧
      (onMessages s e χ b D).output pks ((u, x), m) σ = outer Node (pure (pks u, x, m)) (S.output pks (u, x) σ) ∧
      ((unread s e D).hashed Node).verify pk (x, m) π = outer Node (pure (pk, x, m)) ((scheme s e).verify pk x π)) ∧
  ∀ (Msg X : Type) [Fintype Msg] [Nonempty Msg] [Fintype X] (e : (page Msg 20).Pt ↪ X) (e' : (ten 10).Pt ↪ X),
    (∀ P, Each P → P (page Msg 20) e ∧ P (ten 10) e') ∧ ∀ P, Owners P → ∀ n χ b, P (page Msg 20) e n χ b ∧ P (ten 10) e' n χ b

abbrev Play (b : Bool) := Prog (X ⊕ (system s e χ b).Ask) (Two (fun _ => Node) (system s e χ b).Reply)
def hash (b : Bool) (p : s.Pt) : Play s e χ b Node := .ask (.inl (e p)) .ret
/-- Asks for a proof and the output, and verifies. -/
def checks (b : Bool) (a : Fin n × s.Slot × Msg) : (system s e χ b).Player Prop := fun pk =>
  .ask (.inr (.act (.prove a.1 a.2 ()))) fun π => .ask (.inr (.output a)) fun y => π.1.elim (pure False) fun π =>
    (fun v => v ≠ none ∧ v = y) <$> verify s (hash s e χ b) (pk a.1) a.2.1 a.2.2 π
/-- An honest run is accepted unless the search gives up, and naming a fixed input meets the bound on gaps. -/
def Honest : Prop := Each fun {_ X} _ _ s e => ∀ n (χ : PMF (Fin n → Half)) b a, let S := system s e χ b
  S.real (rom X) (checks s e χ b a) = 1 - miss s ∧
    S.chance (rom X) (fun a t => (· = none) <$> S.output t.1 a t.2.1) (fun _ => pure a) = work 0 0 (0 + 0 + 1) * miss s

/-- Proves the inputs 0 and 1,023, and computes the output of m. -/
def between {h : ℕ} (e : (ten h).Pt ↪ X) (χ : PMF (Fin 1 → Half)) (c : (ten h).Slot) (m : Fin 1024) :
    (system (ten h) e χ false).Player (List ((Fin 1 × (ten h).Slot × Fin 1024) × Node)) := fun pk =>
  .ask (.inr (.act (.prove 0 (c, 0) ()))) fun π => .ask (.inr (.act (.prove 0 (c, 1023) ()))) fun π' =>
    (π.1.bind fun π => π'.1.map (π, ·)).elim (pure []) fun (π, π') => do
      let H := hash (ten h) e χ false
      let x ← run _ H (pk 0).salt c 0 0 m (π.2.1 0); let x' ← run _ H (pk 0).salt c 1 0 m.rev (π'.2.1 1)
      pure [((0, c, m), ← output _ H (pk 0) c 0 π.1 ![x, x'] m)]
/-- A second proof voids the slot: in the game where it does not, this predicts with certainty. -/
def SecondProof : Prop := ∀ (X : Type) [Fintype X] h (e : (ten h).Pt ↪ X) χ c m, m ≠ 0 → m ≠ 1023 →
  let S := system (ten h) e χ false; let S' : System X _ := { S with opens l a := Proved l (a.1, a.2.1) a.2.2 }
  S'.chance (rom X) (S'.predicts 1) (between e χ c m) = 1 ∧ S.chance (rom X) (S.predicts 1) (between e χ c m) = 0
/-- Without the counter in the output, two calls tell outputs from random ones, and no simulator comes close. -/
def NoSimulator : Prop := ∀ (Msg X : Type) [Fintype Msg] [Fintype X] (e : (page Msg 20 false).Pt ↪ X) χ c m₀ m₁, m₀ ≠ m₁ →
  let S := system (page Msg 20 false) e χ false; let μ := fun _ => unif Node; let A := (S.checks 1).run (reuse _ e χ c m₀ m₁)
  747 / 2 ^ 128 < S.pseudorandom (rom X) μ A ∧ (∀ pk, Law.Calls Sum.isLeft (A pk) 2) ∧
    ∀ M : S.Sim, 747 / 2 ^ 128 < M.delta (rom X) μ ((S.answers μ true).run A) + M.delta (rom X) μ ((S.answers μ false).run A)
/-- One slot, whose answer is a value of V. -/
abbrev slot (V : Type) [Fintype V] [AddCommGroup V] : Regs := { X := Unit, V := V, W := Unit, K := 1 }
/-- A basis state. -/
def unit {S : Regs} (z : S.Basis) : S.Basis → ℂ := fun u => if u = z then 1 else 0
section
variable {I Q V α : Type} {R : Q → Type} [Fintype V] [AddCommGroup V]
/-- One query, whose answer is measured. -/
def query (f : Prog Q R V) (k : V → α) : Tree (slot V) Q R α := .layer .univ (fun _ => f) (.act _ (measure _) fun o =>
  .ret (k (if h : ∃ z : (slot V).Basis, (Fintype.equivFin _ z).castSucc = o then h.choose.2.1 0 else 0)))
/-- A request x, and then such a query, if the answer gives one. -/
def thenQuery (x : Q) (f : I → R x → Option (Prog Q R V × (V → α))) (d : α) : Attacker I Q R α :=
  ⟨slot V, unit (fun _ => (), 0, ()), fun i => .ask x fun r => (f i r).elim (.ret d) fun u => query u.1 u.2⟩
end
/-- `reuse`, with its call made as a query. -/
def measured (χ : PMF (Fin 1 → Half)) (c : s.Slot) (m₀ m₁ : Msg) : Attacker (system s e χ false).Pub (X ⊕ (system s e χ false).Ask)
    (Two (fun _ => Node) (system s e χ false).Reply) (List ((Fin 1 × s.Slot × Msg) × Node)) :=
  thenQuery (.inr (.act (.prove 0 (c, m₀) ()))) (fun pk π => π.1.map fun π =>
    (hash s e χ false (.output (pk 0) (ix c) (ix 0) π.1 π.2.1 m₁), fun y => [((0, c, m₁), y)])) []
/-- It has one query in one layer, no classical call and one request, and it wins as `reuse` does. -/
def Superposed : Prop := ∀ (Msg X : Type) [Fintype X] (s : Shape Msg) (e : s.Pt ↪ X) χ c m₀ m₁,
  let S := system s e χ false; let A := measured s e χ c m₀ m₁
  A.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft A.shadow 1 ∧ (∀ k, ¬ A.Caps Sum.isLeft 1 0 1 k ∧ ¬ A.Caps Sum.isLeft 1 1 0 k) ∧
    S.chance (rom X) (S.predicts 1) A.shadow = S.chance (rom X) (S.predicts 1) (reuse s e χ c m₀ m₁)
/-- A counted claim holds for these two attackers, at each budget that covers their calls. -/
def Budgets : Prop := ∀ (Msg X : Type) (s : Shape Msg) (e : s.Pt ↪ X) χ c m₀ m₁ P, Counted Sum.isLeft P → ∀ q d k,
  P (measured s e χ c m₀ m₁).shadow (q + 1) (d + 1) k ∧ P (reuse s e χ c m₀ m₁) 0 0 (k + 1)

/-- The leaf omits the randomiser. -/
def drop : s.Pt → s.Pt | .leaf t c _ y => .leaf t c 0 y | p => p
@[reducible] def unbound : Verifier X (Nodes X) :=
  { (scheme s e).toVerifier with verify pk x π := verify s (oracle e ∘ drop s) pk x.1 x.2 π }
/-- The hash with another randomiser. -/
def bump {M : Type → Type _} [Monad M] (H : s.Pt → M Node) : s.Pt → M Node | .rand k => (· + 1) <$> H (.rand k) | p => H p
/-- Proves under two randomisers. -/
def chooses (x : s.Slot × Msg) (_ : Unit) : Prog X (Nodes X) ((unbound s e).Claim × s.Proof) := do
  let H := oracle e ∘ drop s; let pk ← key s H 0 0
  pure ((pk, x, (← prove s H 0 pk x.1 x.2).getD default), (← prove s (bump s H) 0 pk x.1 x.2).getD default)
/-- If the leaf does not bind the randomiser, the owner shows two proofs. -/
def Unbound : Prop := Each fun {_ X} _ _ s e => 0 < s.n → ∀ x, 1 - 2 * miss s ≤ twice (unbound s e) (rom X) (chooses s e x)
/-- The verifier's calls, and the bounds on forks and bias at 2^100 classical calls or 2^64 quantum ones. -/
def Sizes : Prop := ∀ Msg, let v := calls (page Msg 20)
  v = 135174 ∧ birthday (2 ^ 100 + (2 * v + 2 : ℕ)) < 1 / 2 ^ 56 ∧ cubic (2 ^ 64) (2 ^ 64) (0 + (2 * v + 2 : ℕ)) < 1 / 2 ^ 60 ∧
    ((2 ^ 100 + v) ^ 2 * ((1 + max 16 2 : ℕ) / 2 ^ 256) : ℝ) < 1 / 2 ^ 51 ∧
        (10 * (2 ^ 64 + v) ^ 3 * ((1 + max 16 2 : ℕ) / 2 ^ 256) : ℝ) < 1 / 2 ^ 56
def Lives : Prop := ∀ (Msg X : Type) (s : Shape Msg) (n : ℕ),
  Nonempty (Shape Msg) ∧ Nonempty s.Pt ∧ Nonempty (Part s) ∧ Nonempty (Draw s X n) ∧ Nonempty s.Proof ∧ (Finite Msg → Finite s.Pt)
def Claim : Prop := Strings ∧ Spelled ∧ Pins ∧ Wraps ∧ Honest ∧ SecondProof ∧ NoSimulator ∧ Superposed ∧ Budgets ∧ Unbound ∧ Sizes ∧ Lives
end Vrf.Hash.OneInput.Witness
