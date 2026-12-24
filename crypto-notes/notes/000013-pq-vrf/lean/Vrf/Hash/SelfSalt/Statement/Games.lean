import Vrf.Hash.SelfSalt.Statement.Scheme
import Vrf.Hash.Statement.Schemes
/-! # Games on the self-salting chain

The oracle has the domain X and 32-byte answers, and e places the points in X. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Core
variable {X Msg K P V : Type} {w : ℕ}
abbrev Code (X α : Type) := Prog X (fun _ => Node) α
/-- The number of slots that the runs skip. -/
def skips (runs : List (List (Move V))) : ℕ := (runs.flatten.map Move.skips).sum

/-! ## Any key -/
/-- The owner presents a key and runs of proofs. It wins if a follower accepts each run and the histories are bad. -/
def presents (check : K → P → Code X (Option (List V))) (fits : List P → Prop) (bad : Set (List V) → Prop)
    (A : Code X (K × List P)) : ℝ := (rom X).Pr do
  let c ← A; let hs ← c.2.mapM (check c.1); pure (fits c.2 ∧ none ∉ hs ∧ bad {h | some h ∈ hs})
variable [Fact (w ≤ 32)] (e : Point w Msg ↪ X)
/-- **Theorem 4 fails:** the runs skip at most s slots in all, and their histories are not sound. -/
def forks (s : ℕ) : Code X (Key w × List (List (Move (Str w)))) → ℝ :=
  presents (check (oracle e)) (skips · ≤ s) (¬ Sound ·)
/-- A pair (a, b) at step j, with its b′ and c. -/
structure Pair (w : ℕ) where (ρ : Half) (j : ℕ) (a b b' c : Str w)
/-- **The pair is both forked and confirmed.** -/
def both (A : Code X (Pair w)) : ℝ := (rom X).Pr do
  let p ← A; let F := step (oracle e) p.ρ
  let u ← F p.j p.a p.b; let u' ← F p.j p.a p.b'; let a ← F (p.j + 1) p.b p.c
  pure (p.b ≠ p.b' ∧ u = u' ∧ a = p.a)

/-! ## Honest keys -/
/-- A key with its chain x(−1), …, x(N + 1). -/
def keygen (N : ℕ) : Code X (Key w × List (Str w)) := do
  let ρ ← sample (unif Half); let y ← sample (unif (Str w)); let z ← sample (unif (Str w))
  let c ← chain (oracle e) N ρ y z; pure (⟨ρ, c.getD 0 0, c.getD 1 0⟩, c)
/-- The attacker gets n honest keys with all their values. It wins if a follower accepts a run within the N slots of one key
that skips at most s slots and gives some slot another value than the owner's. -/
def intrudes (check : Key w → List (Move (Str w)) → Code X (Option (List (Str w)))) (n N s : ℕ)
    (A : (Fin n → Key w × List (Str w)) → Code X (Fin n × List (Move (Str w)))) : ℝ := (rom X).Pr do
  let k ← each n fun _ => keygen e N; let c ← A k; let r ← check (k c.1).1 c.2
  pure (skips [c.2] ≤ s ∧ ∃ h ∈ r, h.length ≤ N ∧ ¬ h <+: (k c.1).2.drop 2)
/-- **An outsider's value** passes the follower of the scheme. -/
def outsider := intrudes e (check (oracle e))

/-! ## Bias on late inputs, for classical owners
The owner registers m keys and keeps a state. A 256-bit beacon β follows. For key i, the message on the datum d is
inp i β d. The owner then shows outputs, each by a run of proofs that ends at its slot, among the first L. -/
structure Owner (X : Type) (w m : ℕ) (D : Type) where
  (σ : Type) (first : Code X ((Fin m → Key w) × σ)) (rest : σ → Node → Code X (List (Fin m × List (Move (Str w)) × D)))
section Late
variable {m : ℕ} {D : Type} (L : ℕ) (inp : Fin m → Node → D → Msg)
/-- A shown output: the key, the slot less one, the datum and the output. -/
abbrev Shown (m L : ℕ) (D : Type) := Fin m × Fin L × D × Node
variable (want : (Fin m → Key w) → Node → List (Shown m L D) → Prop)
/-- The verdict on one run. -/
def shown (k : Fin m → Key w) (β : Node) (c : Fin m × List (Move (Str w)) × D) : Code X (Option (Shown m L D)) := do
  let some h ← check (oracle e) (k c.1) c.2.1 | pure none
  if l : 0 < h.length ∧ h.length ≤ L then
    let y ← output (oracle e) (k c.1) h.length (h.getD (h.length - 1) 0) (inp c.1 β c.2.2)
    pure (some (c.1, ⟨h.length - 1, by omega⟩, c.2.2, y))
  else pure none
/-- **Bias:** all runs are accepted, they skip at most s slots in all, and the outputs are wanted. -/
def steers (s : ℕ) (A : Owner X w m D) : ℝ := (rom X).Pr do
  let k ← A.first; let β ← sample (unif Node); let l ← A.rest k.2 β; let r ← l.mapM (shown e L inp k.1 β)
  pure (skips (l.map (·.2.1)) ≤ s ∧ none ∉ r ∧ want k.1 β r.reduceOption)
omit [Fact (w ≤ 32)] in
/-- **The ideal.** Each key has a sound set of histories, fixed before a random function R of key, slot, value and datum.
A wanted list can be made from the outputs of these candidates with chance at most ε. -/
def Allowed [Fintype D] (ε : ℝ) : Prop := ∀ k β (C : Fin m → Set (List (Str w))), (∀ i, Sound (C i)) →
  mass (unif (Fin m × Fin L × Str w × D → Node)) {R | ∃ l : List (Fin m × Fin L × Str w × D),
    (∀ c ∈ l, c.2.2.1 ∈ values (C c.1) c.2.1) ∧ want k β (l.map fun c => (c.1, c.2.1, c.2.2.2, R c))} ≤ ε
end Late
end Vrf.Hash.SelfSalt
