import DenseCNF.Lifting.Blocks
/-!
# Gadgets (Section 11.2)

A partial assignment is represented by its domain `T` and any total assignment `z` that extends it.
-/
namespace DenseCNF.Blocks
open ProofSystems Finset Function
variable {Block Bit : Type} {Value : Block → Type} [DecidableEq Block] [DecidableEq Bit]

/-- **Definition 11.3.** Whichever bit is marked, the others can be drawn in a balanced way that forces any wanted
value. -/
def Stifling {Value : Type} (κ : ℝ) (g : (Bit → Bool) → Value) : Prop :=
  ∀ z marked, ∃ ν, Balanced κ marked ν ∧ ∀ x ∈ ν.support, ∀ b, g (update x marked b) = z

/-- An `L`-extendible family of partial assignments: `H T z` says that the restriction of `z` to `T` is a member. -/
structure Extendible (L : ℕ) (H : Finset Block → (∀ i, Value i) → Prop) : Prop where
  empty : ∀ z, H ∅ z
  restrict : ∀ T T' z z', H T z → T' ⊆ T → (∀ i ∈ T', z' i = z i) → H T' z'
  extend : ∀ T z i, H T z → #T < L → i ∉ T → ∃ a, H (insert i T) (update z i a)

variable {L : ℕ} {κ : ℝ} {H : Finset Block → (∀ i, Value i) → Prop} {g : ∀ i, (Bit → Bool) → Value i}
  {Φ : CNF (Block × Bit)}

theorem Extendible.extend_union (family : Extendible L H) {T N : Finset Block} {z : ∀ i, Value i} (member : H T z)
    (disjoint : Disjoint T N) (room : #(T ∪ N) ≤ L) : ∃ z', H (T ∪ N) z' ∧ ∀ i ∈ T, z' i = z i := by
  induction N using Finset.induction_on with
  | empty => exact ⟨z, by simpa, by simp⟩
  | insert i N hi ih =>
    rw [disjoint_insert_right] at disjoint
    have new : i ∉ T ∪ N := by simp [hi, disjoint.1]
    rw [union_insert] at room ⊢
    rw [card_insert_of_notMem new] at room
    obtain ⟨z', member', same⟩ := ih disjoint.2 (by omega)
    obtain ⟨a, extended⟩ := family.extend _ _ i member' room new
    exact ⟨_, extended, fun k hk => by rw [update_of_ne (ne_of_mem_of_not_mem hk disjoint.1), same k hk]⟩

/-- The block assignments that encode members of the family form a strategy: first extend the encoded assignment, and
then draw each new block so that it forces its value. -/
theorem Extendible.strategy (family : Extendible L H) (gadget : ∀ i, Stifling κ (g i))
    (safe : ∀ T x, H T (fun i => g i fun j => x (i, j)) → ∀ C ∈ Φ, (∀ l ∈ C, l.1.1 ∈ T) → C.Holds x) :
    Strategy Φ L κ fun T x => H T fun i => g i (x i) where
  empty _ := family.empty _
  restrict _ _ _ member fewer := family.restrict _ _ _ _ member fewer fun _ _ => rfl
  safe := safe
  extend T N x marked member disjoint room := by
    obtain ⟨z, extended, same⟩ := family.extend_union member disjoint room
    have forcing : CanDraw κ marked (fun y => ∀ i ∈ N, ∀ b, g i (update (y i) (marked i) b) = z i) N x := by
      refine canDraw_of_invariant (fun D y => ∀ i ∈ D, ∀ b, g i (update (y i) (marked i) b) = z i) (by simp)
        fun D _ i _ new y earlier => ?_
      obtain ⟨ν, balanced, forces⟩ := gadget i (z i) (marked i)
      refine ⟨ν, balanced, fun s hs b => (forall_mem_insert _ _ _).2 ⟨fun b' => ?_, fun k hk => ?_⟩⟩
      · simpa using forces s hs b'
      · simpa only [update_of_ne (ne_of_mem_of_not_mem hk new)] using earlier k hk
    refine forcing.mono fun drawn forces y old new => family.restrict _ _ _ _ extended subset_rfl fun i hi => ?_
    obtain hi | hi := mem_union.1 hi
    · rw [old i hi, same i hi]
    · rw [← forces i hi (y i (marked i)), ← eq_update_iff.2 ⟨rfl, new i hi⟩]

/-- **Theorem 11.5.** If no block assignment that encodes a member of an `L`-extendible family, through stifling
gadgets on `b` bits, falsifies a clause of `Φ`, then `Φ` needs size `2 ^ Ω((L κ / b²) ^ (1/10))`. -/
theorem Extendible.needsSize [Fintype Block] [Fintype Bit] [Nonempty Bit]
    (family : Extendible L H) (gadget : ∀ i, Stifling κ (g i)) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2)
    (safe : ∀ T x, H T (fun i => g i fun j => x (i, j)) → ∀ C ∈ Φ, (∀ l ∈ C, l.1.1 ∈ T) → C.Holds x) :
    NeedsSize Φ.toLinear (2 ^ ((L * κ / Fintype.card Bit ^ 2) ^ (1 / 10 : ℝ) / 5)) :=
  (family.strategy gadget safe).needsSize hκ hκ2

end DenseCNF.Blocks
