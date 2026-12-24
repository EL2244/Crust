import Vrf.Hash.Secrecy.Statement
import Vrf.Hash.Statement.Finder
import Vrf.Hash.Bias.Statement.Schemes
import Vrf.Hash.Clock.Statement
/-! # The chain tree above the signing keys

This is the other side of `Hung`. A leaf joins the head of a chain with the root of a tree of signing keys. Each owner has its
own roots. They are any fixed values, so the attacker may hold all signing keys. -/
noncomputable section
namespace Vrf.Hash.Clock.Joined
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {M : Type → Type _} [Monad M] {X Msg : Type}
abbrev Spot (Msg : Type) := Hash.Point Node Node Msg ⊕ Top
/-- The chain value, the root under its leaf and the path. -/
abbrev Proof := Node × Half × List Node
section
variable (H : Spot Msg → M Node) (s : ChainTree.Shape) (sub : ℕ → Half)
def wide (_ _ : ℕ) (x y : Node) : M Node := H (.inr (.wide x y))
def leaf (seed : Node) (c : ℕ) : M Node := do H (.inr (.join (← ChainTree.secret (H ∘ .inl) s seed c 0) (sub c)))
def key (seed : Node) : M Node := node (wide H) (leaf H s sub seed) s.h 0
def prove (seed : Node) (p : s.Pos) : M Proof := do
  pure (← ChainTree.secret (H ∘ .inl) s seed p.1 (p.2 + 1), sub p.1, ← siblings (wide H) (leaf H s sub seed) s.h p.1)
def root (p : s.Pos) (π : Proof) : M Node := do
  climb (wide H) 0 p.1 (← H (.inr (.join (← ChainTree.down (H ∘ .inl) (p.2 + 1) π.1) π.2.1))) π.2.2
def verify (pk : Node) (p : s.Pos) (m : Msg) (π : Proof) : M (Option Node) := do
  if π.2.2.length = s.h ∧ (← root H s p π) = pk then some <$> ChainTree.output (H ∘ .inl) s pk p π.1 m else pure none
end
variable (e : Spot Msg ↪ X) (s : ChainTree.Shape)
/-- The owner keeps its seed and the roots. -/
@[reducible] def scheme (sub : ℕ → Half) : Scheme X fun _ => Node where
  PK := Node
  SK := Node × (ℕ → Half)
  In := s.Pos × Msg
  Out := Node
  Proof := Proof
  Aux := Unit
  Leak := Unit
  keygen := do let seed ← sample (unif Node); let pk ← key (oracle e) s sub seed; pure (pk, seed, sub)
  eval pk k x := some <$> ChainTree.eval (oracle e ∘ .inl) s k.1 pk x.1 x.2
  prove _ k x _ := (fun π => ((some π, ()), k)) <$> prove (oracle e) s k.2 k.1 x.1
  verify pk x π := verify (oracle e) s pk x.1 x.2 π
variable {n : ℕ} (sub : Fin n → ℕ → Half)
/-- The owner u has the roots sub u. A proof shows its position and the earlier ones of its chain, on all messages. -/
@[reducible] def system (corrupt : Bool) : System X fun _ => Node :=
  { (scheme e s 0).system { n, shows := fun x y => y.1.1 = x.1.1 ∧ y.1.2 ≤ x.1.2, corrupt } with
    start := (fun k : Fin n → Node × Node × (ℕ → Half) => (fun u => (k u).1, fun u => ((k u).2, (k u).2))) <$>
      each n fun u => (scheme e s (sub u)).keygen }

/-! ## The simulator -/
inductive Name | seed | link (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1)) | leaf (c : Fin (2 ^ s.h)) | inner (k : Fin (2 ^ s.h))
def Name.of : Option (Fin (2 ^ s.h) × Fin (s.L + 1) ⊕ Fin (2 ^ s.h) ⊕ Fin (2 ^ s.h)) → Name s :=
  (·.elim .seed (Sum.elim (fun y => .link y.1 y.2) (Sum.elim .leaf .inner)))
theorem Name.onto : Function.Surjective (Name.of s)
  | .seed => ⟨none, rfl⟩ | .link c j => ⟨some (.inl (c, j)), rfl⟩ | .leaf c => ⟨some (.inr (.inl c)), rfl⟩
  | .inner k => ⟨some (.inr (.inr k)), rfl⟩
instance : Fintype (Name s) := .ofSurjective _ (Name.onto s)
def tree (k : ℕ) : Name s := if h : k < 2 ^ s.h then .inner ⟨k, h⟩ else .leaf (Fin.ofNat _ (k - 2 ^ s.h))
/-- The point of a value, with the names inside it. -/
def source (sub : ℕ → Half) (v : Name s → Node) : Name s → Spot Msg × Set (Name s)
  | .seed => (.inl (.salt 0), ∅)
  | .link c j => if h : j.1 < s.L then (.inl (.step (v (.link c ⟨j + 1, by omega⟩))), {.link c ⟨j + 1, by omega⟩})
      else (.inl (.secret (v .seed) (ix c)), {.seed})
  | .leaf c => (.inr (.join (v (.link c 0)) (sub c)), {.link c 0})
  | .inner k => (.inr (.wide (v (tree s (2 * k))) (v (tree s (2 * k + 1)))), {tree s (2 * k), tree s (2 * k + 1)})
def family : Family X (Fin n × Name s) (Secrecy.Entry s n Msg) Node where
  hashed | (_, .seed) => False | (_, .inner k) => k.1 ≠ 0 | _ => True
  rank | (_, .seed) => 0 | (_, .link _ j) => 1 + (s.L - j) | (_, .leaf _) => s.L + 2 | (_, .inner k) => s.L + 3 + (2 ^ s.h - k)
  ins | .inl (u, a) => {i | i.1 = u ∧ i.2 ∈ (source (Msg := Msg) s (sub u) (fun _ => 0) a).2}
      | .inr (u, p, _) => {(u, tree s 1), (u, .link p.1 p.2.succ)}
  point | .inl (u, a), v => e (source s (sub u) (fun b => v (u, b)) a).1
        | .inr (u, p, m), v => e (.inl (.output (v (u, tree s 1)) (ix p.1) (ix (p.2 + 1)) (v (u, .link p.1 p.2.succ)) m))
  pub := {i | (∃ k, i.2 = .inner k) ∨ (∃ c, i.2 = .leaf c) ∨ ∃ c, i.2 = .link c 0}
  good := Function.Injective
def layout (corrupt : Bool) : Layout (system e s sub corrupt) (Fin n × Name s) where
  F := family e s sub
  out := Equiv.refl _
  pub v u := v (u, tree s 1)
  state v _ u := ((v (u, .seed), sub u), v (u, .seed), sub u)
  shown l := {i | (∃ x : s.Pos × Msg, (.prove i.1 x (), true) ∈ l ∧ i.2 = .link x.1.1 x.1.2.succ) ∨
    ((.corrupt i.1, true) ∈ l ∧ i.2 = .seed)}
  defined _ _ := true
  agrees _ | .prove .. => true | .corrupt _ => corrupt
  ans _ | .prove u x _, v => (some (v (u, .link x.1.1 x.1.2.succ), sub u x.1.1,
            (List.range s.h).map fun l => v (u, tree s (2 ^ (s.h - l) + ((x.1.1 / 2 ^ l) ^^^ 1)))), ())
        | .corrupt u, v => if corrupt then some (v (u, .seed), sub u) else none
  keeps _ | .prove .., _ => rfl | .corrupt _, _ => by cases corrupt <;> rfl
  blind := inferInstanceAs (IsEmpty Empty)

/-- **Secrecy** keeps the bound of the plain chain tree, with one more value for each chain. Corruption may be allowed. -/
def Hides : Prop := ∀ (X Msg : Type) (e : Spot Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (sub : Fin n → ℕ → Half) corrupt (δ : ℝ),
  n * 2 ^ s.h * s.L / 2 ^ 256 ≤ δ → Secret (layout e s sub corrupt).sim δ ((n * (2 ^ s.h * (s.L + 3) + 1)) ^ 2 / 2 ^ 257)
/-- **Uniqueness.** Under any key, two accepted proofs with different outputs name a collision: the last points that differ. -/
def Binds : Prop := ∀ (Msg : Type) (g : Spot Msg → Node) (s : ChainTree.Shape) pk p m π π' y y',
  verify (M := Id) g s pk p m π = some y → verify (M := Id) g s pk p m π' = some y' → y ≠ y' →
    ∃ w, lastDiff (root (noted g) s p π).2 (root (noted g) s p π').2 = some w ∧ Collides g w
/-- The reduction to collisions. It cuts paths to h nodes, since longer ones are refused. -/
def finder := finally' fun ((c, π) : (scheme e s 0).Claim × Proof) =>
  let check (π : Proof) := root (logged e) s c.2.1.1 (π.1, π.2.1, π.2.2.take s.h)
  compare (check c.2.2) (check π) (.inl (.step π.1))
/-- A fork gives a collision, with two more calls than in the plain chain tree. The verifier does not depend on the roots. -/
def Unique : Prop := ∀ (X Msg : Type) (e : Spot Msg ↪ X) s,
  (∀ E A, Tabled E All → (scheme e s 0).forks E A ≤ collision E (oracle e) ((finder e s).run A ())) ∧
  Adds (finder e s) All All (2 * (s.L + 1 + s.h)) ∧ Rare ((scheme e s 0).forks (rom X)) All (2 * (s.L + 1 + s.h) + 2)
/-- **Bias** keeps the bounds of the plain chain tree, with one more hash in a check. -/
def Fair : Prop := ∀ (X Msg : Type) [Fintype Msg] (e : Spot Msg ↪ X) (s : ChainTree.Shape),
  Bias.Bounds (scheme e s 0).toVerifier (s.L + s.h + 2) (3 / 2 ^ 256)
/-- Honest proofs are accepted, here and by the check of `Mount.hung`. -/
def Opens : Prop :=
  (∀ (Msg : Type) (g : Spot Msg → Node) (s : ChainTree.Shape) sub seed p m, let pk := key (M := Id) g s sub seed
    verify (M := Id) g s pk p m (prove (M := Id) g s sub seed p) = some (ChainTree.eval (M := Id) (g ∘ .inl) s seed pk p m)) ∧
  ∀ (s : Shape) (X Msg Pk Aux : Type) (t : Top ↪ X) (v : Aux × (ℕ → Node)) (pk : Node → Pk) (g : X → Node) (r : s.Roots)
    (c : Fin (2 ^ (s.h - s.g))),
    let T : Mount s X Msg _ := .hung t (pure v) pk
    fixed g (do
      let p ← T.publish r
      let path ← siblings (fun _ _ x y => oracle t (.wide x y)) (fun c => oracle t (.join (v.2 c) (r (.ofNat _ c)))) (s.h - s.g) c
      T.check p c (v.2 c, path) (r c)) = .pure true
end Vrf.Hash.Clock.Joined
