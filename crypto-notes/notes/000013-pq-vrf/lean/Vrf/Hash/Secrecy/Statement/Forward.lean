import Vrf.Hash.Secrecy.Statement.Chain
/-! # The chain tree with a seed tree, erasure and theft

Seeds form a tree of height h, numbered from the root 1, and the leaf seed 2^h + c serves chain c alone. A child is the hash
of its parent and a bit, under the label of the secrets. At time t the owner has
erased the chains below t. It keeps, at each depth, the first seed that leads to no erased chain, and all paths, which
are public. A thief gets all that. The game itself keeps the first seed, and so gives outputs of erased chains too. -/
noncomputable section
namespace Vrf.Hash.Secrecy.Forward
open Classical Common Vrf.Core Vrf.Hash.Delay
variable {X Msg : Type} {M : Type → Type _} [Monad M] (H : Point Node Node Msg → M Node) (s : ChainTree.Shape)

/-- Seeds with their numbers. -/
abbrev Kept := List (ℕ × Node)
/-- The seed with the number k at depth l, from the nearest one above it that is kept. -/
def seed (K : Kept) : (l k : ℕ) → M Node
  | 0, k => pure ((K.lookup k).getD 0)
  | l + 1, k => (K.lookup k).elim (seed K l (k / 2) >>= fun x => H (.secret x (ix (k % 2)))) pure
/-- The number of the first seed at depth l whose chains are all from t on. -/
def first (t l : ℕ) : ℕ := (2 ^ s.h + t + 2 ^ (s.h - l) - 1) / 2 ^ (s.h - l)
/-- The depths that still have such a seed. -/
def depths (t : ℕ) : List ℕ := (List.range (s.h + 1)).filter fun l => first s t l < 2 ^ (l + 1)
def keep (K : Kept) (t : ℕ) : M Kept := (depths s t).mapM fun l => (first s t l, ·) <$> seed H K l (first s t l)
/-- x(c, j) -/
def secret (K : Kept) (c j : ℕ) : M Node := do ChainTree.secret H s (← seed H K s.h (2 ^ s.h + c)) c j
structure Owner where (time : ℕ) (kept : Kept) (pk : Node) (paths : Fin (2 ^ s.h) → List Node)
def keygen (x : Node) : M (Owner s) := do
  let head := (secret H s [(1, x)] · 0)
  pure ⟨0, ← keep H s [(1, x)] 0, ← node (ChainTree.par H) head s.h 0, ← each _ fun c => siblings (ChainTree.par H) head s.h c⟩
def prove (k : Owner s) (p : s.Pos) : M (Option ChainTree.Proof) :=
  if k.time ≤ p.1 then (fun x => some (x, k.paths p.1)) <$> secret H s k.kept p.1 (p.2 + 1) else pure none
/-- Erases one more chain. -/
def tick (k : Owner s) : M (Owner s) := (fun K => { k with time := k.time + 1, kept := K }) <$> keep H s k.kept (k.time + 1)

variable (e : Point Node Node Msg ↪ X) (n : ℕ)
inductive Act | prove (u : Fin n) (p : s.Pos) | tick (u : Fin n) | steal (u : Fin n)
abbrev Ans : Act s n → Type | .prove .. => Option ChainTree.Proof | .tick _ => Unit | .steal _ => Owner s
/-- The time of the owner u after a history. -/
def time {s n} (u : Fin n) (l : List (Act s n × Bool)) : ℕ := l.count (.tick u, true)
/-- A proof opens its position and the earlier ones of its chain. A theft opens the chains that are not erased. -/
@[reducible] def system : System X fun _ => Node where
  Pub := Fin n → Node
  σ := Fin n → Node × Owner s
  Entry := Entry s n Msg
  Out := Node
  Act := Act s n
  Ans := Ans s n
  start := (fun k => (fun u => (k u).2.pk, k)) <$> each n fun _ => do
    let x ← sample (unif Node); (x, ·) <$> keygen (oracle e) s x
  output pk y k := do
    some <$> ChainTree.output (oracle e) s (pk y.1) y.2.1 (← secret (oracle e) s [(1, (k y.1).1)] y.2.1.1 (y.2.1.2 + 1)) y.2.2
  act | _, .prove u p, k => (·, k) <$> prove (oracle e) s (k u).2 p
      | _, .tick u, k => (fun o => ((), Function.update k u ((k u).1, o))) <$> tick (oracle e) s (k u).2
      | _, .steal u, k => pure ((k u).2, k)
  done | .prove .., r => r.isSome | .tick _, _ => true | .steal _, _ => true
  opens | (.prove u p, true) :: _, y => y.1 = u ∧ y.2.1.1 = p.1 ∧ y.2.1.2 ≤ p.2
        | (.steal u, true) :: l, y => y.1 = u ∧ time u l ≤ y.2.1.1
        | _, _ => False

/-- The seed tree. The number 0 names a value that nothing uses. -/
def seeds : Seeds s (Fin (2 ^ (s.h + 1))) where
  up k := if 2 ≤ k.1 then some (Fin.ofNat _ (k / 2), ix (k % 2)) else none
  top c := (Fin.ofNat _ (2 ^ s.h + c), ix c)
  rank k := k
variable {s n} in
def owner (v : Values s n (Fin (2 ^ (s.h + 1)))) (u : Fin n) (t : ℕ) : Owner s :=
  ⟨t, (depths s t).map fun l => (first s t l, v (u, .seed (Fin.ofNat _ (first s t l)))), v (u, tree s 1), fun c => path v u c⟩
/-- A proof shows one chain value, and a theft the seeds that were not erased. -/
def layout : Layout (system s e n) (Fin n × Name s (Fin (2 ^ (s.h + 1)))) where
  F := (seeds s).family e n
  out := Equiv.refl _
  pub v u := v (u, tree s 1)
  state v l u := (v (u, .seed (Fin.ofNat _ 1)), owner v u (time u l))
  shown l := {i | (∃ p, (.prove i.1 p, true) ∈ l ∧ i.2 = .link p.1 p.2.succ) ∨ ∃ l', (.steal i.1, true) :: l' <:+ l ∧
    ∃ d ∈ depths s (time i.1 l'), i.2 = .seed (Fin.ofNat _ (first s (time i.1 l') d))}
  defined _ _ := true
  agrees l | .prove u p => time u l ≤ p.1 | _ => true
  ans l | .prove u p, v => if time u l ≤ p.1 then some (proof v u p) else none
        | .tick _, _ => ()
        | .steal u, v => owner v u (time u l)
  keeps l | .prove u p, _ => by by_cases h : time u l ≤ p.1 <;> simp [h] | .tick _, _ => rfl | .steal _, _ => rfl
  blind := inferInstanceAs (IsEmpty Empty)
end Vrf.Hash.Secrecy.Forward
