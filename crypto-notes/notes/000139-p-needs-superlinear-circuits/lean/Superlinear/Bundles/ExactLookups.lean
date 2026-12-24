import Superlinear.SignedSums
import Shared.Complexity.DataMovement.Segments

/-! # Exact look-ups (Lemma 14.1)

Divide the addresses into groups of `2 ^ p`. A sorting network brings each group together with the entries of the table,
and one pass copies each entry to the addresses that follow it. The shared library has this circuit, with Pratt's
network in place of Batcher's. -/

noncomputable section
namespace Superlinear
open Complexity Finset

/-- One group: `O(p³ 2ᵖ)` gates read a table of `2 ^ p` entries at `2 ^ p` addresses. -/
theorem hasCirc_group_of_lookups : ∃ C, ∀ p > 0,
    HasCirc (fun (x : (Word p → Word 2) × (Fin (2 ^ p) → Word p)) i => x.1 (x.2 i)) (C * (p ^ 3 * 2 ^ p)) := by
  -- The library's circuits are written by a machine, here in time polynomial in `2 ^ p`.
  have length : PTime (budgetOn enc fun p : ℕ => p) fun p => p := ptree_budgetOn
  have power : PTime (budgetOn enc fun p : ℕ => p) fun p => 2 ^ p := ptime_budgetOn
  have double : PTime (budgetOn enc fun p : ℕ => p) fun p => 2 ^ (p + 1) := power.mulNat (.const 2)
  obtain ⟨C, searching⟩ := (UCircO.search_by_network (B := fun _ => Fin 2) power power length.succ length
    (.fin (.const 2)) double.pbound (fun p => (Nat.two_pow_succ p).ge) Nat.lt_succ_self).hasCirc
  refine ⟨C * 49, fun p pos => ?_⟩
  -- The records to be searched are the entries of the table, each with its own address.
  have circuit := (searching p).comp_proj (f := fun x : (Word p → Word 2) × (Fin (2 ^ p) → Word p) =>
    (fun j : Fin (2 ^ p) => (bin p j, x.1 (bin p j)), x.2)) (by fun_prop)
  refine (circuit.congr fun x => funext fun i => ?_).mono ?_
  · exact (Record.search_eq (value := x.1) (fun _ => rfl) ⟨⟨num (x.2 i), num_lt _⟩, bin_num _⟩).symm
  · have entries := Nat.two_pow_pos p
    rw [Fintype.card_fin, Nat.mul_assoc C]
    refine Nat.mul_le_mul_left C ?_
    calc _ ≤ 3 * 2 ^ p * (2 * p) ^ 2 * (4 * p) + p ^ 3 * 2 ^ p :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega))
            (Nat.mul_pos (Nat.pow_pos pos) entries)
      _ = _ := by ring

/-- Any number of groups take `O(p²)` gates for each bit of the addresses, with no error. -/
theorem lookups_by_sorting :
    ∃ C, ∀ p m, 0 < p → p ≤ m → IsSignedSum (lookups p m) (C * p ^ 2 * (p * 2 ^ m)) := by
  obtain ⟨C, group⟩ := hasCirc_group_of_lookups
  refine ⟨C + 4, fun p m pos many => ?_⟩
  obtain ⟨groups, rfl⟩ := Nat.exists_eq_add_of_le many
  have place : Word groups × Fin (2 ^ p) ≃ Word (p + groups) := Fintype.equivOfCardEq (by lengths; ring)
  have product := IsSignedSum.prod univ fun i _ =>
    IsSignedSum.value (σ := fun y : Fin (2 ^ p) → Word 2 => (y i 0, y i 1)) (s := 0) (by gates)
  have all := IsSignedSum.prod univ fun g _ => (product.comp (group p pos)).comp (t := 0)
    (g := fun x : (Word p → F2 × F2) × (Word (p + groups) → Word p) =>
      (fun a b => if b = 0 then (x.1 a).1 else (x.1 a).2, fun i => x.2 (place (g, i)))) (by clear group; gates)
  refine (all.congr fun x => ?_).mono ?_
  · rw [lookups, ← place.prod_comp, Fintype.prod_prod_type]
    rfl
  · lengths
    rw [pow_add]
    linarith [Nat.le_mul_of_pos_left (2 ^ p * 2 ^ groups) (Nat.pow_pos (n := 3) pos),
      Nat.le_mul_of_pos_left (2 ^ groups) (Nat.two_pow_pos p)]

/-- **Lemma 14.1**, in the form that is used: the overhead is polynomial in the address length. -/
theorem exact_lookups : ∃ c, ∀ p m, 0 < p → p ≤ m → IsSignedSum (lookups p m) ((2 * p) ^ c * 2 ^ m) := by
  obtain ⟨C, sorting⟩ := lookups_by_sorting
  refine ⟨C + 3, fun p m pos many => (sorting p m pos many).mono ?_⟩
  calc C * p ^ 2 * (p * 2 ^ m) ≤ (2 * p) ^ C * (2 * p) ^ 2 * (2 * p * 2 ^ m) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) 2))
          (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

end Superlinear
