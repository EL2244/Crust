import Vrf.Hash.Bias.Statement.Schemes
/-! # Witnesses and controls for the bounds on bias -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
abbrev Pt (Msg : Type) := Point Table.Key Half Msg
/-- The Merkle table with the key left out of the output hash. -/
@[reducible] def keyless (Msg : Type) (h : ℕ) : Verifier (Pt Msg) fun _ => Node := { (Table.scheme (.refl _) h).toVerifier with
  verify := fun pk x π => do
    if ← Table.opens call h pk x.1 π then some <$> Table.output call h default x.1 π.1 x.2 else pure none }
/-- The Merkle table with a verifier that does not check the opening. -/
@[reducible] def unchecked (Msg : Type) (h : ℕ) : Verifier (Pt Msg) fun _ => Node := { (Table.scheme (.refl _) h).toVerifier with
  verify := fun pk x π => some <$> Table.output call h pk x.1 π.1 x.2 }
/-- One half of a bound: the quantum one if b holds. -/
def half (b : Bool) (classical quantum : Prop) : Prop := if b then quantum else classical
/-- Without the key in the hash, an owner grinds each of four leaves alone and beats the bound for any key. Without the check,
an owner grinds after the draw and beats both bounds on late inputs. Each half of each bound fails. -/
def Broken : Prop := ∀ b, ¬ Lists (keyless Unit 2) 4 (3 / 2 ^ 256) (half b) ∧
  ¬ Accounts (unchecked Node 0) 2 (3 / 2 ^ 256) (half b) ∧ ¬ Unbiased (unchecked Node 0) 2 (3 / 2 ^ 256) (half b)
/-- Both halves bind each classical program. The quantum half also binds one query in superposition, which finds a marked
value among four with chance above 1/2, as one classical query cannot. -/
def Halves : Prop := (∀ (Q α : Type) (R : Q → Type) o (c p : Prog Q R α → ℕ → Prop), Both o c p →
    ∀ A q, Law.Calls o A q → c A q ∧ p A q) ∧
  let small (A : Program (Fin 4) (Fin 4) (Fin 4)) (q : ℕ) := q = 1 → search (fun _ => {0}) A ≤ 1 / 2
  Both (fun _ => true) small small (half false) ∧ ¬ Both (fun _ => true) small small (half true)
/-- An honest owner of a chain tree shows an output at each position, before or after a draw. -/
def Honest : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (x : s.Pos × Msg) (seed : Node),
  let S := (ChainTree.scheme e s).toVerifier
  S.displays (rom X) (∃ pk y, · = [(pk, x, y)]) (fun _ => do
    pure [(← ChainTree.key (oracle e) s seed, x, ← ChainTree.prove (oracle e) s seed x.1)]) = 1 ∧
  S.steers (m := 1) (N := Unit) (rom X) (.pure fun _ => x) (fun _ y => y 0 ≠ none) (fun _ => do
    let pk ← left (ChainTree.key (oracle e) s seed)
    let x ← call (R := S.Fixes 1 Unit) (.inr (fun _ => pk, ()))
    (fun π _ => some π) <$> left (ChainTree.prove (oracle e) s seed (x 0).1)) = 1
/-- So does an owner of a Merkle table. An owner of two accounts shows an output on each of two beacons. -/
def Shown : Prop := (∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) h (x : Fin (2 ^ h) × Msg) (seed : Node),
    (Table.scheme e h).displays (rom X) (∃ pk y, · = [(pk, x, y)]) (fun _ => do
      let pk ← Table.key (oracle e) h seed; pure [(pk, x, ← Table.prove (oracle e) h seed pk x.1)]) = 1) ∧
  ∀ (X : Type) (e : Point Node Node (Fin 2 × Node) ↪ X) (s : ChainTree.Shape) (p : s.Pos) (seed : Fin 2 → Node),
    registered (ChainTree.scheme e s).toVerifier (·.2.1) (·.2.2) 2 2
      (fun f w => ∃ y z, w = [((p, 0, f.2 0), y), ((p, 1, f.2 1), z)]) (do
        let keys ← left (each 2 fun j => ChainTree.key (oracle e) s (seed j))
        let u ← call (R := Two (fun _ => Node) fun _ => Fin 2 → Node) (.inr keys)
        left (each 2 fun j => ((p, j, u j), ·) <$> ChainTree.prove (oracle e) s (seed j) p)) = 1
/-- A verifier that returns the key. -/
@[reducible] def echo : Verifier Unit fun _ => Bool := ⟨Fin 2, Fin 2 × Node, Fin 2, Unit, fun pk _ _ => pure (some pk)⟩
/-- An input counts under the key of its account, and not at all if it names no drawn beacon. -/
def Named : Prop := registered echo (·.1) (·.2) 2 2 (fun f w => w = [((0, f.2 0), 1), ((1, f.2 1), 0)])
    (.ask (.inr Fin.rev) fun u => .ret fun j => ((j, u j), ())) = 1 ∧
  registered echo (·.1) (·.2) 2 1 (fun _ w => w ≠ [])
    (.ask (.inr id) fun u => .ret fun _ => ((0, fun i => u (if i = 0 then 0 else 1) i + 1), ())) = 0
/-- Messages of at most n bytes. -/
abbrev Short (n : ℕ) := {m : Bytes // m.length ≤ n}
instance (n : ℕ) : Fintype (Short n) := (List.finite_length_le _ n).fintype
def widen {Pk S : Type} {n : ℕ} : Point Pk S (Short n) → Point Pk S Bytes
  | .salt s => .salt s | .secret s c => .secret s c | .step x => .step x | .leaf t c x => .leaf t c x
  | .parent l r => .parent l r | .output pk c j x m => .output pk c j x m
/-- The bounds hold at the byte map of the Rust crate, for messages of bounded length. -/
def AtBytes : Prop := ∀ n, (∃ e : Point Node Node (Short n) ↪ Bytes, (∀ p, e p = (widen p).bytes) ∧
    ∀ s, Bounds (ChainTree.scheme e s).toVerifier (s.L + s.h + 1) (3 / 2 ^ 256)) ∧
  ∃ e : Point Table.Key Half (Short n) ↪ Bytes, (∀ p, e p = (widen p).bytes) ∧
    ∀ h ≤ 32, Bounds (Table.scheme e h).toVerifier (h + 2) (3 / 2 ^ 256)
/-- The empty list is shown with no call, an owner who does not register loses, a second message gets the first draw, and
the ideal game reads a uniform function. -/
def Pins : Prop := shows (X := Unit) (Y := Bool) (fun _ : Unit => pure ([] : List ((Unit × Unit) × Bool)))
    (fun _ w => w = []) (pure ()) = 1 ∧
  (∀ (β : Unit → PMF Bool) last, late (X := Unit) (Y := Bool) β last (pure ()) = 0) ∧
  late (X := Unit) (Y := Bool) (fun k : Bool => .pure k) (fun f b => pure (f = (true, true) ∧ b = true))
    (.ask (.inr true) fun _ => .ask (.inr false) .ret) = 1 ∧
  allowed (X := Unit) (Y := Bool) (fun _ : Unit => .pure ()) (fun _ w => w = [((), true)]) (.ask (.inr ()) .ret) = 1 / 2
/-- With 2^100 classical calls or 2^60 quantum calls in all, a list of chance 2^-128 is shown with chance below 2^-27 or
2^-4. After a beacon the gain is below 2^-54, or 2^-35 in the root. -/
def Sizes : Prop := (2 ^ 100 * (1 / 2 ^ 128) + (2 ^ 100) ^ 2 * (3 / 2 ^ 256) : ℝ) < 1 / 2 ^ 27 ∧
  (10 * (2 ^ 60) ^ 2 * (1 / 2 ^ 128) + 10 * (2 ^ 60) ^ 3 * (3 / 2 ^ 256) : ℝ) < 1 / 2 ^ 4 ∧
  ((2 ^ 100) ^ 2 * (3 / 2 ^ 256) + 2 ^ 100 / 2 ^ 256 : ℝ) < 1 / 2 ^ 54 ∧
  √(10 * (2 ^ 60) ^ 3 * (3 / 2 ^ 256)) + 2 * 2 ^ 60 / 2 ^ 128 < (1 / 2 ^ 35 : ℝ)
/-- The class has members that meet the premises, and the quantified types are not empty. -/
def Lives : Prop := (∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape), ∃ S : Paths X Node Node (s.Pos × Msg),
    S.Ok (2 / 2 ^ 256) ∧ ∀ pk i π, S.Checks (s.L + s.h + 1) (fun _ : Unit => some (pk, i))
      ((fun y => (y.map ((), ·)).toList) <$> (ChainTree.scheme e s).verify pk i π)) ∧
  Nonempty ChainTree.Shape ∧ (∀ X Y K B, Nonempty (Owner X Y K B Unit)) ∧
  ∀ (Q : Type) (R : Q → Type) o, ∃ A : Attacker Unit Q R Unit, A.Caps o 1 0 0 0
def Claim : Prop := Broken ∧ Halves ∧ Honest ∧ Shown ∧ Named ∧ AtBytes ∧ Pins ∧ Sizes ∧ Lives
end Vrf.Hash.Bias.Witness
