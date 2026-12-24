import Vrf.Transparency.Quantum.Proof.AuditHashed
import Vrf.Transparency.Quantum.Witness.Audit
noncomputable section
namespace Vrf.Transparency.Post.Small
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Toy Merkle Agreement Agreement.Small
instance {Pk Y D N : Type} [Fintype Pk] [Fintype Y] [Fintype D] [Fintype N] : Fintype (Point Pk Y D N) :=
  .ofSurjective (fun x : D ⊕ Y × N ⊕ N × N ⊕ Pk × N => match x with
    | .inl d => .wrap d | .inr (.inl a) => .leaf a.1 a.2 | .inr (.inr (.inl a)) => .node a.1 a.2 | .inr (.inr (.inr a)) => .root a.1 a.2) fun
    | .wrap d => ⟨.inl d, rfl⟩ | .leaf a b => ⟨.inr (.inl (a, b)), rfl⟩ | .node a b => ⟨.inr (.inr (.inl (a, b))), rfl⟩
    | .root a b => ⟨.inr (.inr (.inr (a, b))), rfl⟩
/-- Witness: on the small directory with proofs that send the keys, only the bound on collisions is left, for each server with
quantum queries to the tree's hash. -/
theorem hashed {N : Type} [Fintype N] [Nonempty N] (zero : N) (q d h m : ℕ) :
    let W := beside (Env.closed) (Env.random (R := fun _ : Empty => Unit) nofun); let t := F8.bits.length
    let hits (k : ℕ) := (work q d (h + k + 3) ^ 2 + work q d (h + k + 3)) / Fintype.card N
    (∀ B, Counted all Sum.isLeft 1 q d h B → Counted all (Sum.elim (fun _ => false) Sum.isRight) 1 q d h B →
      overHashes (fun g => Twice.forks (D := Bool) L pub ⟨g, zero, F8.bits⟩ (sent _) W (Select.given g B)) ≤ hits (2 * (t + 3))) ∧
    ∀ B, Counted all Sum.isLeft 1 q d h B → Counted all (Sum.elim (fun _ => false) Sum.isRight) 1 q d h B →
      Leaves (fun o => (o.leaves o.e).length ≤ m ∧ (o.leaves o.e').length ≤ m) B →
      overHashes (fun g => Run.forks (D := Bool) L pub ⟨g, zero, F8.bits⟩ (sent _) W (Select.given g B)) ≤ hits (2 * (2 * (t + 3) + (t + 2) * m)) := by
  obtain ⟨s, nd, w⟩ := premises L.rel
  obtain ⟨x, y⟩ := auditHashed _ _ _ _ _ _ _ Bool N _ _ _ _ _ _ L pub zero F8.bits (sent _) .closed _ _ q d h q d h m
    ⟨.direct (pub (true, 0)) [], 0, 0⟩ ⟨.wrap true⟩ nd (Core.Proof.whole_fixed _) w s
  exact ⟨fun B a b => (x B b a).trans_eq (by simp only [no_double, overHashes, zero_div, Finset.sum_const_zero, zero_add]),
    fun B a b l => (y B (one_to_one.1 _ _ _ _) (fun _ => free_apart (Pk := Unit) (D := Unit)) b a l).trans_eq (by
      simp only [no_double, overHashes, zero_div, Finset.sum_const_zero, zero_add])⟩
end Vrf.Transparency.Post.Small
