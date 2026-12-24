import Superlinear.Sums.Cells
import Superlinear.Halving.Steps

/-! # A bundled sum is a network of bounded degree (Lemmas 10.2 and 10.8)

A variable may be read by many gates and tables, but a wire has only two ends. `Sums/Cells.lean` gives every reader its
own copies of the variables that it reads, in at most four *slots*, and joins the slots of one variable in a cycle. Now
every reader becomes a node, and every slot a thick wire to the node of the slot before it in its cycle. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

section
/- The readers are `U`, and the positions of a bundle are `H`. The slot after `p` is `next p`, and its position and site
are those of `p` plus `jump p`. -/
variable {H U : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype U] [DecidableEq U]
  (next : Equiv.Perm (U × Option (Fin 3))) (jump : U × Option (Fin 3) → H × G)
  (table : U → Δ → (Option (Fin 3) → H → F2) → ℝ)

/-- The node `u` has a table of its four slots, and it compares each of them with the next slot. -/
abbrev slotNetwork : Network G Δ where
  Node := U
  Wire := U × Option (Fin 3)
  node i := if i.2 then (next.symm i.1).1 else i.1.1
  offset i := if i.2 then (jump (next.symm i.1)).2 else 0
  load _ _ := Fintype.card H
  tensor u δ z :=
    𝟙[∀ i f, wireBits H (z (next (u, i), true)) (f + (jump (u, i)).1) = wireBits H (z ((u, i), false)) f] *
      table u δ fun i => wireBits H (z ((u, i), false))
  tensor_local u δ z z' same := by
    simp only [fun i => same (next (u, i), true) (by simp), fun i => same ((u, i), false) (by simp)]

/-- A node has the wires of its own slots and of the next ones. -/
theorem slotNetwork_degree : (slotNetwork next jump table).DegreeAtMost 8 := fun u => by
  let wireEnd (x : Option (Fin 3) × Bool) := (if x.2 then next (u, x.1) else (u, x.1), x.2)
  refine (card_le_card (t := univ.image wireEnd) ?_).trans (card_image_le.trans (by simp))
  rintro ⟨p, side⟩ here
  obtain rfl := (mem_filter.1 here).2
  exact mem_image.2 ⟨(if side then (next.symm p).2 else p.2, side), mem_univ _, by cases side <;> simp [wireEnd]⟩

theorem slotNetwork_tame {r : ℕ} (reads : ∀ u, Reads r (table u)) (values : ∀ u δ y, HasHeight 0 (table u δ y)) :
    (slotNetwork next jump table).Tame (Fintype.card H) r 8 where
  degree := slotNetwork_degree next jump table
  load_le _ _ := Nat.le_mul_of_pos_left _ (by omega)
  load_reads _ := .const _
  tensor_reads u := ((reads u).mono (by omega)).determines fun δ δ' same => by simp only [same]
  height u δ _ := ((HasHeight.ind (h := 0) _).mul (values u δ _)).mono (Nat.zero_le _)

/-- The network sums the product of the tables over all consistent contents of the slots. -/
theorem slotNetwork_contraction (A : Translations G Δ) (δ : Δ) : (slotNetwork next jump table).contraction A δ =
    ∑ Z : H × G → U × Option (Fin 3) → F2,
      𝟙[Consistent next jump Z] * ∏ a, ∏ u, table u (A.act a δ) fun i f => Z (f, a) (u, i) := by
  rw [Network.contraction_static _ A H fun _ _ => rfl]
  refine Fintype.sum_equiv ⟨fun Z x p => Z (p, x.2) x.1, fun Z e f => Z (f, e.2) e.1, fun _ => rfl, fun _ => rfl⟩ _ _
    fun Z => ?_
  simp only [wireBits_wireNumber, ite_true, Bool.false_eq_true, ite_false, add_zero, Equiv.symm_apply_apply,
    prod_mul_distrib, prod_ind]
  exact congrArg (· * _) (ind_congr ⟨fun h x p => h x.2 p.1 p.2 x.1, fun h a u i f => h (f, a) (u, i)⟩)

end

/-- A bundled sum with `n` bundles of `l` bits is a static network of load `l` and degree 8, with `O(n)` nodes. -/
theorem IsBundledSum.exists_network {A : Translations G Δ} {l n r : ℕ} {F : Δ → ℝ} (h : IsBundledSum A l n r F) :
    ∃ N : Network G Δ, Fintype.card N.Node ≤ 3 * n + 2 ∧ N.IsStatic l ∧ N.Tame l r 8 ∧ F = N.contraction A := by
  obtain ⟨H, J, _, _, _, _, _, Φ, table, rfl, few, count, reads, values, value⟩ := h
  -- The readers are the tables `J`, which use the slot `none`, and `2 * n + 2` cells, which read the other three.
  let slot : J ⊕ Fin (2 * n + 2) × Option (Fin 3) ↪ (J ⊕ Fin (2 * n + 2)) × Option (Fin 3) :=
    ⟨Sum.elim (fun j => (.inl j, none)) fun x => (.inr x.1, x.2), by rintro (x | x) (y | y) <;> simp [Prod.ext_iff]⟩
  obtain ⟨gate, next, jump, cells⟩ := count.cells slot (by simp)
  -- The node of a cell applies its table of three bits, `gate q`, at every position of its bundles.
  let tensor : J ⊕ Fin (2 * n + 2) → Δ → (Option (Fin 3) → H → F2) → ℝ :=
    Sum.elim (fun j δ y => table j δ (y none)) fun q _ y => ∏ f, signedValue (gate q fun i => y (some i) f)
  have tensorReads : ∀ u, Reads r (tensor u)
    | .inl j => (reads j).map fun t (y : Option (Fin 3) → H → F2) => t (y none)
    | .inr _ => (Reads.const ()).determines fun _ _ _ => rfl
  have tensorValues : ∀ u δ y, HasHeight 0 (tensor u δ y)
    | .inl j, _, _ => values _ _ _
    | .inr _, _, _ => HasHeight.prod (h := 0) fun _ _ => hasHeight_signedValue _
  refine ⟨slotNetwork next jump tensor, by simp; omega, fun _ _ => rfl,
    slotNetwork_tame next jump tensor tensorReads tensorValues, funext fun δ => ?_⟩
  rw [value, cells, slotNetwork_contraction]
  refine sum_congr rfl fun Z _ => congrArg _ ?_
  rw [mul_comm, Fintype.prod_prod_type, prod_comm (s := (univ : Finset H)), ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum_type, prod_comm (s := (univ : Finset H))]
  rfl

/-- **The first step of a stage.** Its statement has the paper's bound of 128 on the degree. -/
theorem bundles_are_networks : BundlesAreNetworks := by
  intro f k n g n0 easy Δ _ A F bundled
  obtain ⟨N, few, static, tame, rfl⟩ := bundled.exists_network
  exact easy Δ A N (by omega) (tame.degree.mono (by omega)) static (tame.mono (by omega))

end Superlinear
