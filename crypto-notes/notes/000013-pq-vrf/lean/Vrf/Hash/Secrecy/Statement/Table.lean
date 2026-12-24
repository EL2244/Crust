import Vrf.Hash.Delay.Statement.System
import Vrf.Hash.Statement.Schemes
/-! # The values of Merkle tables, and the simulator

Nodes are numbered as in `Chain`. A salt or a secret is the first half of a value. -/
noncomputable section
namespace Vrf.Hash.Secrecy.Table
open Classical Common Vrf.Core Vrf.Hash.Delay
variable {X Msg : Type} (e : Point Table.Key Half Msg ↪ X) (h n : ℕ)

inductive Name | seed | salt | secret (c : Fin (2 ^ h)) | leaf (c : Fin (2 ^ h)) | inner (k : Fin (2 ^ h))
instance : Fintype (Name h) := Fintype.ofSurjective
  (fun x : Bool ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) => x.elim (cond · .seed .salt) (Sum.elim .secret (Sum.elim .leaf .inner)))
  fun | .seed => ⟨.inl true, rfl⟩ | .salt => ⟨.inl false, rfl⟩ | .secret c => ⟨.inr (.inl c), rfl⟩
      | .leaf c => ⟨.inr (.inr (.inl c)), rfl⟩ | .inner k => ⟨.inr (.inr (.inr k)), rfl⟩
def tree (k : ℕ) : Name h := if a : k < 2 ^ h then .inner ⟨k, a⟩ else .leaf (Fin.ofNat _ (k - 2 ^ h))
abbrev Values := Fin n × Name h → Node
variable {h n}
def key (v : Values h n) (u : Fin n) : Table.Key := Fin.append (cut 16 (v (u, .salt))) (v (u, tree h 1))
def proof (v : Values h n) (u : Fin n) (c : Fin (2 ^ h)) : Table.Proof :=
  (cut 16 (v (u, .secret c)), (List.range h).map fun l => v (u, tree h (2 ^ (h - l) + ((c / 2 ^ l) ^^^ 1))))
variable (h n)
/-- Salts, leaves and nodes count as known from the start. All values differ. So do the salts if `strict` holds, and else the
pairs of salt and secret at each slot. -/
def family (strict : Bool) : Family X (Fin n × Name h) (Fin n × Fin (2 ^ h) × Msg) Node where
  hashed | (_, .seed) => False | (_, .inner k) => k.1 ≠ 0 | _ => True
  rank | (_, .seed) => 0 | (_, .salt) | (_, .secret _) => 1 | (_, .leaf _) => 2 | (_, .inner k) => 3 + (2 ^ h - k)
  ins | .inl (_, .seed) => ∅
      | .inl (u, .salt) | .inl (u, .secret _) => {(u, .seed)}
      | .inl (u, .leaf c) => {(u, .salt), (u, .secret c)}
      | .inl (u, .inner k) => {(u, tree h (2 * k)), (u, tree h (2 * k + 1))}
      | .inr (u, c, _) => {(u, .salt), (u, tree h 1), (u, .secret c)}
  point | .inl (_, .seed), _ => e (.salt 0)
        | .inl (u, .salt), v => e (.salt (v (u, .seed)))
        | .inl (u, .secret c), v => e (.secret (v (u, .seed)) (ix c))
        | .inl (u, .leaf c), v => e (.leaf (cut 16 (v (u, .salt))) (ix c) (cut 16 (v (u, .secret c))))
        | .inl (u, .inner k), v => e (.parent (v (u, tree h (2 * k))) (v (u, tree h (2 * k + 1))))
        | .inr (u, c, m), v => e (.output (key v u) (ix c) (ix 1) (cut 16 (v (u, .secret c))) m)
  pub := {i | i.2 = .salt ∨ (∃ c, i.2 = .leaf c) ∨ ∃ k, i.2 = .inner k}
  good v := Function.Injective v ∧ if strict then Function.Injective fun u => cut 16 (v (u, .salt))
    else ∀ c, Function.Injective fun u => (cut 16 (v (u, .salt)), cut 16 (v (u, .secret c)))
abbrev system (corrupt : Bool) := (Table.scheme e h).system (Table.users e h n corrupt)
/-- A proof shows one secret, and a corruption the seed. -/
def layout (corrupt : Bool) (strict := true) : Layout (system e h n corrupt) (Fin n × Name h) where
  F := family e h n strict
  out := Equiv.refl _
  pub := key
  state v _ u := (v (u, .seed), v (u, .seed))
  shown l := {i | (∃ x : Fin (2 ^ h) × Msg, (.prove i.1 x (), true) ∈ l ∧ i.2 = .secret x.1) ∨
    ((.corrupt i.1, true) ∈ l ∧ i.2 = .seed)}
  defined _ _ := true
  agrees _ | .prove .. => true | .corrupt _ => corrupt
  ans _ | .prove u x _, v => (some (proof v u x.1), ())
        | .corrupt u, v => if corrupt then some (v (u, .seed)) else none
  keeps _ | .prove .., _ => rfl | .corrupt _, _ => by cases corrupt <;> rfl
  blind := inferInstanceAs (IsEmpty Empty)
end Vrf.Hash.Secrecy.Table
