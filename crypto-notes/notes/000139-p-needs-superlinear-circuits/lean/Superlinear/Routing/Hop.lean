import Superlinear.Routing.Bins

/-! # One hop (Section 17.5)

The items now sit in many cells `u : Γ`, each with the locations `S`. A *hop* is a bin placement in every cell, after
which fixed wires carry the bin of the port `q` from the cell `u` to the cell `next q u`. All that we will need to know
about it is collected in `Hops`. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {Γ S S' Port α I : Type} [Fintype Γ] [Fintype S] [Fintype S'] [Fintype Port] [Fintype I]
  {N n c κ w v room : ℕ}

/-! ## Counting items in cells -/

/-- The sum over all items of a function of the item and its cell. -/
def cellTotal (x : Γ × S → Bool × α) (φ : Γ → α → ℕ) : ℕ := ∑ i, if (x i).1 then φ i.1 (x i).2 else 0

open Classical in
/-- The number of items `a`, in cells `u`, that satisfy `P u a`. -/
def numWith (x : Γ × S → Bool × α) (P : Γ → α → Prop) : ℕ := cellTotal x fun u a => if P u a then 1 else 0

section
variable (x : Γ × S → Bool × α) {P : Γ → α → Prop}

theorem cellTotal_eq (φ : Γ → α → ℕ) : cellTotal x φ = ∑ u, total (fun s => x (u, s)) (φ u) :=
  Fintype.sum_prod_type _

theorem numWith_eq_sum (P : Γ → α → Prop) [∀ u a, Decidable (P u a)] :
    numWith x P = ∑ i, if (x i).1 ∧ P i.1 (x i).2 then 1 else 0 :=
  sum_congr rfl fun i _ => by by_cases h : P i.1 (x i).2 <;> simp [h]

/-- Counting within one cell. -/
theorem numWith_cell (u : Γ) (Q : α → Prop) [DecidablePred Q] :
    numWith x (fun u' a => u' = u ∧ Q a) = total (fun s => x (u, s)) fun a => if Q a then 1 else 0 := by
  rw [numWith, cellTotal_eq, Fintype.sum_eq_single u fun u' other => by simp [total, other]]
  exact congrArg _ (funext fun a => by by_cases h : Q a <;> simp [h])

/-- The union bound. -/
theorem numWith_le_sum {Q : I → Γ → α → Prop} (covers : ∀ u a, P u a → ∃ i, Q i u a) :
    numWith x P ≤ ∑ i, numWith x (Q i) := by
  classical
  simp only [numWith_eq_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := covers _ _ h.2
    exact le_trans (by rw [ite_eq_left ⟨h.1, hi⟩]) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  · exact Nat.zero_le _

/-- Counting separately for each value of `f`. -/
theorem sum_numWith (f : α → I) (cell : I → Γ) :
    ∑ i, numWith x (fun u a => u = cell i ∧ f a = i) = numWith x fun u a => u = cell (f a) := by
  classical
  simp only [numWith_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (f (x j).2) fun i other => ite_eq_right fun h => other h.2.2.symm]
  simp

/-- Items with distinct names are no more than there are names. -/
theorem numWith_le_card (name : Γ × S → I)
    (distinct : ∀ i j, (x i).1 ∧ P i.1 (x i).2 → (x j).1 ∧ P j.1 (x j).2 → name i = name j → i = j) :
    numWith x P ≤ Fintype.card I := by
  classical
  rw [numWith_eq_sum, ← card_filter]
  exact card_le_card_of_injOn name (fun _ _ => mem_univ _)
    fun i hi j hj => distinct i j (mem_filter.1 hi).2 (mem_filter.1 hj).2

end

/-! ## Hops -/

/-- One hop takes the items `x` to `arrived`, except for those in `left`. The bins of a cell have `room` places in all,
so each has the capacity `room / |Port|`. -/
structure Hops (next : Port → Equiv.Perm Γ) (port : α → Port) (room : ℕ) (x : Γ × S → Bool × α)
    (arrived : Γ × S' → Bool × α) (left : Γ × S → Bool × α) : Prop where
  /-- Every item has either gone through its port or been left behind, and there are no new items. -/
  conserves : ∀ φ : Γ → α → ℕ, cellTotal arrived φ + cellTotal left (fun u a => φ (next (port a) u) a) =
    cellTotal x fun u a => φ (next (port a) u) a
  /-- The bin `q` of the cell `u` leaves behind as many items as exceed its capacity. -/
  overflow : Fintype.card Port * numItems left =
    ∑ u, ∑ q, (Fintype.card Port * numWith x (fun u' a => u' = u ∧ port a = q) - room)

namespace Hops
variable {next : Port → Equiv.Perm Γ} {port : α → Port} {x left : Γ × S → Bool × α} {arrived : Γ × S' → Bool × α}
  (h : Hops next port room x arrived left)
include h

theorem total_eq (ψ : α → ℕ) : total arrived ψ + total left ψ = total x ψ := h.conserves fun _ => ψ

theorem cellTotal_le (φ : Γ → α → ℕ) : cellTotal arrived φ ≤ cellTotal x fun u a => φ (next (port a) u) a :=
  Nat.le.intro (h.conserves φ)

theorem numWith_le (P : Γ → α → Prop) : numWith arrived P ≤ numWith x fun u a => P (next (port a) u) a :=
  h.cellTotal_le _

/-- If no bin is assigned too many items, none is left behind. -/
theorem none_left (fits : ∀ u q, Fintype.card Port * numWith x (fun u' a => u' = u ∧ port a = q) ≤ room)
    [Nonempty Port] : numItems left = 0 :=
  Nat.eq_of_mul_eq_mul_left Fintype.card_pos <| h.overflow.trans <|
    sum_eq_zero fun u _ => sum_eq_zero fun q _ => Nat.sub_eq_zero_of_le (fits u q)

end Hops

variable [DecidableEq Port] [Strings α]

/-- Bin placement and wiring make a hop. The new locations `S'` of a cell are the places of the bins that lead to it. -/
theorem hops_by_bins (next : Port → Equiv.Perm Γ) (port : α → Port) (place : S' ≃ Port × Word c) (fits : len α < v)
    (x : Γ × S → Bool × α) :
    Hops next port (Fintype.card Port * 2 ^ c) x
      (fun i : Γ × S' => binned port c v (fun s => x ((next (place i.2).1).symm i.1, s)) (place i.2))
      (fun i => overflowing port c (fun s => x (i.1, s)) i.2) where
  conserves φ := by
    have eachCell (u : Γ) := binned_add_overflowing port c v (fun s => x (u, s)) fits fun q => φ (next q u)
    simp only [cellTotal_eq]
    rw [← sum_congr rfl fun u _ => eachCell u, sum_add_distrib]
    refine congrArg (· + _) ?_
    -- The left side lists the bins by the cell where they arrive, and the right side by the cell where they start.
    simp only [total, ← place.symm.sum_comp, Equiv.apply_symm_apply, Fintype.sum_prod_type]
    refine sum_comm.trans (Eq.trans (sum_congr rfl fun q _ => ?_) sum_comm)
    rw [← Equiv.sum_comp (next q)]
    simp only [Equiv.symm_apply_apply]
  overflow := by
    have byCells : numItems (fun i : Γ × S => overflowing port c (fun s => x (i.1, s)) i.2) =
      ∑ u, numItems (overflowing port c fun s => x (u, s)) := Fintype.sum_prod_type _
    simp only [byCells, numItems_overflowing, numWith_cell, queueLength, mul_sum, Nat.mul_sub]

/-- **A hop costs a constant number of passes.** The cells have at most `2 * 2 ^ n` locations before it, and exactly
that many after it. An item and the circuit for its port must fit into a word of `v` bits. -/
theorem exists_hop [Nonempty Γ] [Strings Port] (M : Multiprefix O N (n + 2) κ w) (S : Type) [Fintype S]
    (next : Port → Equiv.Perm Γ) (port : α → Port) (slots : Fintype.card S ≤ 2 * 2 ^ n) (ports : len Port ≤ n + 1)
    (fits : len α < v) (wide : w ≤ v) (circuit : HasCirc port v := by gates) :
    ∃ hop : (Γ × S → Bool × α) → (Γ × Word (n + 1) → Bool × α) × (Γ × S → Bool × α),
      Computes O N hop (220 * (κ * (Fintype.card Γ * 2 ^ n) * v)) ∧
      ∀ x, Hops next port (2 * 2 ^ n) x (hop x).1 (hop x).2 := by
  obtain ⟨c, bins⟩ := Nat.le.dest ports
  have places : Fintype.card Port * 2 ^ c = 2 * 2 ^ n := by rw [card_strings, ← Nat.pow_add, bins, Nat.pow_succ']
  have place : Word (n + 1) ≃ Port × Word c := recodeEquiv (by lengths; omega)
  have placed := ((bin_placement M slots bins circuit fits wide).each Γ).on (fun _ => True)
    fun (x : Γ × S → Bool × α) u s => x (u, s)
  have wired := placed.map fun (_, cell) =>
    (fun i : Γ × Word (n + 1) => (cell ((next (place i.2).1).symm i.1)).1 (place i.2),
      fun i : Γ × S => (cell i.1).2 i.2)
  refine ⟨_, wired.le ?_, fun x => places ▸ hops_by_bins next port place fits x⟩
  have item : len α + 1 ≤ v := fits
  lengths
  rw [Nat.pow_succ]
  linarith [M.units wide (Fintype.card Γ * 2 ^ n), Nat.mul_le_mul_left (Fintype.card Γ) (Nat.mul_le_mul slots item),
    Nat.mul_le_mul_left (Fintype.card Γ * 2 ^ n) item, Nat.mul_pos (Fintype.card_pos (α := Γ)) (Nat.two_pow_pos n)]

end Superlinear.Recursion
