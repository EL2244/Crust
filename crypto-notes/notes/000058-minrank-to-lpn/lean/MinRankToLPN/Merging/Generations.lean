import MinRankToLPN.Merging.Encrypting

/-!
# The generations of cross terms (Section 11.4)

Each node has been traded for a sum of products, indexed by `Idx`. The products of nodes with the same height (the paper's `h`-value)
form a class, and each class is merged separately. The cross terms are the nodes of the next generation. The heights serve only to
keep shared ancestors from stopping the fluctuation of the branching process.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset

/-- The nodes of one generation, sorted into classes by their heights. -/
structure Generation where
  Node : Type
  [fintype : Fintype Node]
  height : Node → ℕ

attribute [instance] Generation.fintype

namespace Generation
variable (g : ℕ) [NeZero g] (Idx : Type) [Fintype Idx] (Γ : Generation)

open Classical in
/-- A cross term takes its factors from products of one class, not all the same. Its height rises if the first is the least. -/
def next : Generation where
  Node := {w : Fin g → Γ.Node × Idx // ¬Constant w ∧ ∀ u v, Γ.height (w u).1 = Γ.height (w v).1}
  height w := Γ.height (w.1 0).1 + if ∀ u, Fintype.equivFin _ (w.1 0) ≤ Fintype.equivFin _ (w.1 u) then 1 else 0

variable {g Idx Γ}

/-- The product from which a cross term takes its `u`-th factor. -/
def parent (w : (Γ.next g Idx).Node) (u : Fin g) : Γ.Node × Idx := w.1 u

theorem height_parent (w : (Γ.next g Idx).Node) (u v : Fin g) : Γ.height (parent w u).1 = Γ.height (parent w v).1 := w.2.2 u v

theorem height_of_least {w : (Γ.next g Idx).Node} (least : ∀ u, Fintype.equivFin _ (parent w 0) ≤ Fintype.equivFin _ (parent w u)) :
    (Γ.next g Idx).height w = Γ.height (parent w 0).1 + 1 := congrArg (Γ.height (parent w 0).1 + ·) (ite_eq_left least)

theorem height_of_greatest {w : (Γ.next g Idx).Node}
    (greatest : ∀ u, Fintype.equivFin _ (parent w u) ≤ Fintype.equivFin _ (parent w 0)) :
    (Γ.next g Idx).height w = Γ.height (parent w 0).1 :=
  congrArg (Γ.height (parent w 0).1 + ·) <| ite_eq_right fun least =>
    w.2.1 ⟨parent w 0, fun u => (Fintype.equivFin _).injective (le_antisymm (greatest u) (least u))⟩

theorem height_next_le (w : (Γ.next g Idx).Node) : (Γ.next g Idx).height w ≤ Γ.height (parent w 0).1 + 1 :=
  Nat.add_le_add_left (by split_ifs <;> omega) _

theorem card_next_le : Fintype.card (Γ.next g Idx).Node ≤ (Fintype.card Γ.Node * Fintype.card Idx) ^ g := by
  simpa using Fintype.card_le_of_injective (parent (g := g) (Idx := Idx) (Γ := Γ)) Subtype.val_injective

/-- Follow one bit of the position. If the nodes `readers` read it and each product deals it to the factor `colour β`, then these are
the cross terms that read it. -/
def heirs (colour : Γ.Node × Idx → Fin g) (readers : Set Γ.Node) : Set (Γ.next g Idx).Node :=
  {w | ∃ u, (parent w u).1 ∈ readers ∧ colour (parent w u) = u}

end Generation

variable (g : ℕ) [NeZero g] (Idx : Type) [Fintype Idx]

/-- The generations that descend from one root. -/
def generation : ℕ → Generation
  | 0 => ⟨Unit, fun _ => 0⟩
  | j + 1 => (generation j).next g Idx

variable {g Idx}

theorem height_le : ∀ {j : ℕ} (P : (generation g Idx j).Node), (generation g Idx j).height P ≤ j
  | 0, _ => le_rfl
  | _ + 1, w => (Generation.height_next_le w).trans (Nat.succ_le_succ (height_le _))

/-- Every generation raises the number of cross terms to about the power `g`. -/
theorem card_generation_le {L : ℕ} (few : Fintype.card Idx ≤ 2 ^ L) :
    ∀ j, Fintype.card (generation g Idx j).Node ≤ 2 ^ (L * (2 * g) ^ j)
  | 0 => Nat.one_le_two_pow
  | j + 1 => Generation.card_next_le.trans <| calc
    _ ≤ (2 ^ (L * (2 * g) ^ j) * 2 ^ (L * (2 * g) ^ j)) ^ g := Nat.pow_le_pow_left (Nat.mul_le_mul (card_generation_le few j)
        (few.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos two_pos (NeZero.pos g))))))) g
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

end MinRankToLPN.Merging
