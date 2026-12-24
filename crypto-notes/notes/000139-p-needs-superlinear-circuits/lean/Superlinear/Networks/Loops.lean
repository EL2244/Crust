import Superlinear.Networks.Basic
import Superlinear.Networks.Boxes

/-! # Removing loops (operation O4)

Only one node reads the number on a loop, so the sum over this number can be taken inside that node's tensor. -/

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] (N : Network G Δ) (A : Translations G Δ)

/-- Both ends of the wire are at the same node of the same site. -/
abbrev IsLoop (e : N.Wire) : Prop := N.node (e, true) = N.node (e, false) ∧ N.offset (e, true) = N.offset (e, false)

variable {N} in
theorem IsLoop.either_end {e : N.Wire} (loop : N.IsLoop e) :
    ∀ side, N.node (e, side) = N.node (e, false) ∧ N.offset (e, side) = N.offset (e, false)
  | false => ⟨rfl, rfl⟩
  | true => loop

/-- The loads of the loops at the nodes of site 0. The other wires count as having no bits. -/
def loopLoad (δ : Δ) (e : N.Wire) : ℕ := if N.IsLoop e then N.loadAtEnd A (e, false) δ else 0

/-- The numbers at all wire ends, from the numbers `y` on the loops and `z` at the ends of the other wires. -/
def withLoops (y : N.Wire → ℕ) (z : {e // ¬N.IsLoop e} × Bool → ℕ) (i : N.Wire × Bool) : ℕ :=
  if loop : N.IsLoop i.1 then y i.1 else z (⟨i.1, loop⟩, i.2)

/-- The loops are deleted, and each node sums its tensor over the numbers on its own loops. -/
abbrev withoutLoops : Network G Δ where
  Node := N.Node
  Wire := {e // ¬N.IsLoop e}
  node i := N.node (i.1, i.2)
  offset i := N.offset (i.1, i.2)
  load e := N.load e
  tensor u δ z :=
    ∑ y ∈ box fun e => if N.node (e, false) = u then N.loopLoad A δ e else 0, N.tensor u δ (N.withLoops y z)
  tensor_local u δ z z' same := sum_congr rfl fun y _ => N.tensor_local _ _ _ _ fun i here => by
    unfold withLoops
    split_ifs
    exacts [rfl, same _ here]

/-- Together, the nodes of one site sum over all its loops. -/
theorem prod_withoutLoops (δ : Δ) (z : {e // ¬N.IsLoop e} × Bool → ℕ) :
    ∏ u, (N.withoutLoops A).tensor u δ z = ∑ y ∈ box (N.loopLoad A δ), ∏ u, N.tensor u δ (N.withLoops y z) := by
  refine prod_sum_owned (fun e => N.node (e, false)) (N.loopLoad A δ) (fun u y => N.tensor u δ (N.withLoops y z))
    fun u y y' same => N.tensor_local _ _ _ _ fun i here => ?_
  unfold withLoops
  split_ifs with loop
  exacts [same _ ((loop.either_end i.2).1.symm.trans here), rfl]

/-- An assignment consists of an assignment `z` of the other wires and, at each site `a`, numbers `Y a` on its loops. -/
theorem sum_assignments_loops (δ : Δ) (f : (N.Wire × G → ℕ) → ℝ) :
    ∑ z ∈ N.assignments A δ, f z =
      ∑ z ∈ (N.withoutLoops A).assignments A δ, ∑ Y ∈ Fintype.piFinset fun a => box (N.loopLoad A (A.act a δ)),
        f fun w => if loop : N.IsLoop w.1 then Y (w.2 - N.offset (w.1, false)) w.1 else z (⟨w.1, loop⟩, w.2) := by
  rw [← sum_product']
  symm
  refine sum_nbij' _
    (fun z => (fun w => z (w.1, w.2), fun a e => if N.IsLoop e then z (e, N.offset (e, false) + a) else 0))
    ?joined ?split ?back ?forth fun _ _ => rfl
  all_goals simp only [assignments, loopLoad, loadAtEnd, mem_product, Fintype.mem_piFinset, mem_range, act_act]
  case joined =>
    intro p fits w
    split_ifs with loop
    · simpa only [ite_eq_left loop, add_sub_cancel] using fits.2 (w.2 - N.offset (w.1, false)) w.1
    · exact fits.1 (⟨w.1, loop⟩, w.2)
  case split =>
    refine fun z fits => ⟨fun w => fits (w.1, w.2), fun a e => ?_⟩
    split_ifs
    exacts [fits (e, _), by omega]
  case back =>
    refine fun p fits => Prod.ext (funext fun w => dite_eq_right w.1.2) (funext fun a => funext fun e => ?_)
    have fits := fits.2 a e
    dsimp only
    split_ifs at fits ⊢
    exacts [by rw [add_sub_cancel_left], by omega]
  case forth =>
    refine fun z _ => funext fun w => ?_
    split_ifs <;> simp

theorem contraction_withoutLoops (δ : Δ) : (N.withoutLoops A).contraction A δ = N.contraction A δ := by
  rw [contraction, contraction, N.sum_assignments_loops]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_congr rfl fun a _ => N.prod_withoutLoops A (A.act a δ) _, prod_univ_sum]
  refine sum_congr rfl fun Y _ => prod_congr rfl fun a _ => prod_congr rfl fun u _ => congrArg _ (funext fun i => ?_)
  dsimp only [withLoops]
  split_ifs with loop
  exacts [by rw [(loop.either_end i.2).2, add_sub_cancel_right], rfl]

theorem energy_withoutLoops_le (δ : Δ) : (N.withoutLoops A).energy A δ ≤ N.energy A δ :=
  sum_le_sum fun a _ => le_add_self.trans_eq <|
    Fintype.sum_subtype_add_sum_subtype N.IsLoop fun e => N.load e (A.act a δ) ^ 2

variable {N} {l r c D : ℕ}

theorem DegreeAtMost.withoutLoops (h : N.DegreeAtMost D) : (N.withoutLoops A).DegreeAtMost D :=
  h.card_at_node (X := {e // ¬N.IsLoop e} × Bool) (Subtype.val_injective.prodMap Function.injective_id)

/-- A sum inside the node `u` has few terms, if each variable `x` stands for a wire end `place x` and is no longer than
a wire. So the sum adds little to the height. -/
theorem Tame.card_box_le (h : N.Tame l r c) {X : Type} [Fintype X] [DecidableEq X] {place : X → N.Wire × Bool}
    (injective : Function.Injective place) (u : N.Node) {n : X → ℕ} (short : ∀ x, n x ≤ c * l) :
    (box fun x => if N.node (place x) = u then n x else 0).card ≤ 2 ^ (c * c * l ^ 2) := by
  rw [card_box, ← sum_filter, Nat.mul_assoc]
  refine Nat.pow_le_pow_right two_pos ((sum_le_card_nsmul _ _ _ fun x _ => short x).trans ?_)
  exact Nat.mul_le_mul (h.degree.card_at_node injective u) (Nat.mul_le_mul_left c (Nat.le_self_pow two_ne_zero l))

theorem Tame.withoutLoops (h : N.Tame l r c) (r_pos : 0 < r) : (N.withoutLoops A).Tame l r (c + c * c) where
  degree := (h.degree.withoutLoops A).mono (Nat.le_add_right _ _)
  load_le e := (h.mono (Nat.le_add_right _ _)).load_le e
  load_reads e := (h.load_reads e).mono (Nat.le_add_right _ _)
  tensor_reads u := h.reads_nearby A r_pos u fun δ δ' sameTensor sameLoads => by
    simp +contextual only [loopLoad, sameTensor, sameLoads]
  height u δ z := by
    have short (e : N.Wire) : N.loopLoad A δ e ≤ c * l := by
      unfold loopLoad
      split_ifs
      exacts [h.load_le _ _, Nat.zero_le _]
    have few := h.card_box_le (Prod.mk_left_injective false) u short
    exact (HasHeight.sum (fun _ _ => h.height _ _ _) few).mono (le_of_eq (by ring))

end Superlinear.Network
