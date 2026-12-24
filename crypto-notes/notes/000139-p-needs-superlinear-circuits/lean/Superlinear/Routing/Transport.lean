import Superlinear.Routing.ThreeHops

/-! # Taking items to their cells (Lemma 17.7, Step 1)

Number the items of each cell by their directions, and read the residue of the number as a route. By the residue bound
the routes are even, so three hops take nearly all items to their goals. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {Γ Ξ Υ S α : Type} [Fintype Γ] [Fintype S] [Strings Ξ] [DecidableEq Ξ] [Strings Υ]
  {direction : α → Ξ} {N n κ w v : ℕ} {ε : ℝ}

/-- Puts a route in front of each item: the residue of its number among the items with its cell and its direction. -/
def withRoutes (Υ : Type) [Strings Υ] (direction : α → Ξ) (x : Γ × S → Bool × α) (i : Γ × S) : Bool × (Ξ × Υ) × α :=
  ((x i).1, residueIn (Ξ × Υ) (queueNumber direction (fun s => x (i.1, s)) i.2), (x i).2)

/-- Choosing the routes takes one pass. -/
theorem computes_withRoutes [Nonempty Γ] [Strings α] (M : Multiprefix O N (n + 2) κ w) (wiring : HasCirc direction 0)
    (few : len Ξ ≤ n) (fits : len ((Ξ × Υ) × α) < v) (wide : w ≤ v) :
    Computes O N (withRoutes (Γ := Γ) (S := Word n) Υ direction) (32 * (κ * (Fintype.card Γ * 2 ^ n) * v)) := by
  have slots : Fintype.card (Word n) ≤ 2 * 2 ^ n := by lengths; omega
  have numberCell := computes_queueNumber M slots (by omega) (wiring.mono v.zero_le) wide
  have numbers := (numberCell.each Γ).on (fun _ => True) fun (x : Γ × Word n → Bool × α) u s => x (u, s)
  have program := numbers.map fun (x, number) (i : Γ × Word n) =>
    ((x i).1, recode (Ξ × Υ) (bin (len (Ξ × Υ)) (num (number i.1 i.2))), (x i).2)
  refine program.finish (fun x _ => funext fun i => ?value) ?cost
  case value => simp only [withRoutes, residueIn, num_bin_queueNumber _ slots (show n < v by have := M.wide; omega)]
  case cost =>
    have item : len ((Ξ × Υ) × α) + 1 ≤ v := fits
    lengths at item ⊢
    linarith [M.units wide (Fintype.card Γ * 2 ^ n), Nat.mul_le_mul_left (Fintype.card Γ * 2 ^ n) item,
      Nat.mul_pos (Fintype.card_pos (α := Γ)) (Nat.two_pow_pos n)]

variable [Fintype Ξ] [Fintype Υ] [DecidableEq Υ]

/-- By the residue bound, these routes are even. -/
theorem evenRoutes_withRoutes (few : 2 * len Ξ + len Υ ≤ n) (x : Γ × Word n → Bool × α) :
    EvenRoutes (fun a => a.1) (fun a => direction a.2) (2 ^ n) (withRoutes Υ direction x) where
  even u ρ ξ := by
    have items : demand (fun a => direction a.2) (withRoutes Υ direction x) u ξ =
      queueLength direction (fun s => x (u, s)) ξ := numWith_cell _ u _
    rw [items]
    refine le_trans (Nat.mul_le_mul_left _ (le_of_eq ?_)) (residue_bound ρ _)
    rw [numWith_cell, ← sum_queueNumber]
    refine sum_congr rfl fun s _ => ?_
    simp only [← ite_and]
    exact if_congr (by simp only [withRoutes]; tauto) rfl rfl
  cells u :=
    (numWith_le_card _ Prod.snd fun _ _ hi hj same => Prod.ext (hi.2.trans hj.2.symm) same).trans_eq (card_word n)
  few := by
    rw [card_strings Ξ, card_strings, ← Nat.pow_add]
    exact Nat.pow_le_pow_right two_pos (by lengths; omega)

/-- **Steps 1 and 2 of Lemma 17.7.** With a constant number of passes, the items in cells of `2 ^ n` locations move one
step in their directions, except for a fraction `ε * |Ξ|`. The program returns those that have arrived and those that
were left behind. A word of `v` bits must have room for an item and its route. -/
theorem exists_transport [AddCommGroup Γ] [AddCommGroup Ξ] [LinearBits Ξ] [Strings α] (M : Multiprefix O N (n + 2) κ w)
    (D : Directions Γ Ξ Υ ε) (wiring : HasCirc direction 0) (few : 2 * len Ξ + len Υ ≤ n)
    (fits : len ((Ξ × Υ) × α) < v) (wide : w ≤ v) :
    ∃ arrived left : (Γ × Word n → Bool × α) → Γ × Word (n + 1) → Bool × α,
      Computes O N (fun x => (arrived x, left x)) (750 * (κ * (Fintype.card Γ * 2 ^ n) * v)) ∧
      ∀ x, Transports (fun u a => u + D.step (direction a)) (2 ^ n) x (arrived x) (left x) ∧
        (numItems (left x) : ℝ) ≤ ε * Fintype.card Ξ * (Fintype.card Γ * (2 ^ n : ℕ)) := by
  have slots : Fintype.card (Word n) ≤ 2 * 2 ^ n := by lengths; omega
  have bins : Fintype.card (Word (n + 1)) ≤ 2 * 2 ^ n := by lengths; omega
  have routes : len (Ξ × Υ) ≤ n + 1 := by lengths; omega
  obtain ⟨hop₁, runs₁, first⟩ := exists_hop M (Word n) D.first (fun a : (Ξ × Υ) × α => a.1) slots routes fits wide
  obtain ⟨hop₂, runs₂, middle⟩ := exists_hop M (Word (n + 1)) D.middle (fun a : (Ξ × Υ) × α => direction a.2 + a.1.1)
    bins (by omega) fits wide (by have := M.wide; gates)
  obtain ⟨hop₃, runs₃, last⟩ := exists_hop M (Word (n + 1)) D.last (fun a : (Ξ × Υ) × α => a.1) bins routes fits wide
  -- Make the three hops, keep what the middle one leaves behind, and drop the routes.
  have twoHops := ((computes_withRoutes M wiring (by omega) fits wide).call runs₁ fun (_, x) => x).call runs₂
    fun (_, x₁, _) => x₁
  have lastHop := (runs₃.on (fun _ => True) fun z : _ × (Γ × Word (n + 1) → Bool × (Ξ × Υ) × α) => z.1).map
    fun ((_, left), x₃, _) => (mapItems Prod.snd x₃, mapItems Prod.snd left)
  have program := twoHops.call lastHop fun (_, afterTwo) => afterTwo
  let afterTwo (x : Γ × Word n → Bool × α) := hop₂ (hop₁ (withRoutes Υ direction x)).1
  refine ⟨fun x => mapItems Prod.snd (hop₃ (afterTwo x).1).1, fun x => mapItems Prod.snd (afterTwo x).2,
    program.le ?cost, fun x => ?value⟩
  case value =>
    obtain ⟨transports, overflow⟩ := three_hops D (evenRoutes_withRoutes few x) (first _) (middle _) (last _)
    exact ⟨Transports.map (goal := fun u a => u + D.step (direction a)) Prod.snd transports, overflow⟩
  case cost =>
    have item : len α + 1 ≤ v := by lengths at fits; omega
    lengths
    rw [Nat.pow_succ]
    linarith [M.units wide (Fintype.card Γ * 2 ^ n), Nat.mul_le_mul_left (Fintype.card Γ * 2 ^ n) item,
      Nat.mul_pos (Fintype.card_pos (α := Γ)) (Nat.two_pow_pos n)]

end Superlinear.Recursion
