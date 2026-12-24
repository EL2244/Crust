import Superlinear.Saving.Pairing
import Superlinear.Networks.Loops

/-! # Putting gadgets in place of the pairs (Step 5 of Proposition 11.2, second part)

Suppose that the ends of every pair have been merged, all in the same way. Replace the two wires of each pair by those
of a gadget, and give the factors of the gadget to the nodes at its ends. The number at an old end is then read by one
node only, so that node sums over it.

The value of the result is that of the old network, with the value of the gadget in place of the test of each pair. -/

noncomputable section
namespace Superlinear.Pairing
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

/-- The numbers at all old wire ends of one site, from the numbers `y` at the ends of the pairs and the numbers `z` at
the ends of the single wires. -/
def oldEnds {W : Type} (P : Pairing W) (y : P.Pair × Terminal → ℕ) (z : W × Bool → ℕ) (i : W × Bool) : ℕ :=
  (P.kind i.1).elim (fun x => y (x.1, x.2, i.2)) fun _ => z i

/-- The new wires have the names of the old ones. For the end `i` of a new wire, this is the old end at whose node it
is attached. -/
def moved {W : Type} (P : Pairing W) (o : Merging) (i : W × Bool) : W × Bool :=
  (P.kind i.1).elim (fun x => P.terminal (x.1, o.attached (x.2, i.2))) fun _ => i

variable {N : Network G Δ} (P : Pairing N.Wire) (A : Translations G Δ) {o : Merging} (gadget : P.Pair → Δ → Gadget o)

/-- The factor of a gadget at the end `x` of its pair, for the numbers `y` at the old ends and `z` at the new ones. -/
def factorAt (δ : Δ) (y : P.Pair × Terminal → ℕ) (z : N.Wire × Bool → ℕ) (x : P.Pair × Terminal) : ℝ :=
  (gadget x.1 (A.act (N.offset (P.terminal x)) δ)).factor x.2 (fun i => y (x.1, i)) fun i => z (P.terminal (x.1, i))

/-- The old tensor of the node `u`, times the factors of the gadgets at `u`. -/
def withFactors (u : N.Node) (δ : Δ) (y : P.Pair × Terminal → ℕ) (z : N.Wire × Bool → ℕ) : ℝ :=
  (∏ x with N.node (P.terminal x) = u, P.factorAt A gadget δ y z x) * N.tensor u δ (P.oldEnds y z)

variable {P} (merged : P.Merged N o)
include merged

/-- Because of the merge, this product reads only numbers at the node `u`. -/
theorem withFactors_local {u : N.Node} {δ : Δ} {y y' : P.Pair × Terminal → ℕ} {z z' : N.Wire × Bool → ℕ}
    (old : ∀ x, N.node (P.terminal x) = u → y x = y' x) (new : ∀ i, N.node (P.moved o i) = u → z i = z' i) :
    P.withFactors A gadget u δ y z = P.withFactors A gadget u δ y' z' := by
  refine congrArg₂ (· * ·) (prod_congr rfl fun x here => ?_) (N.tensor_local _ _ _ _ fun ⟨e, side⟩ here => ?_)
  · have atHost {i : Terminal} (together : o.Together i x.2) : N.node (P.terminal (x.1, i)) = u :=
      (merged x.1 _ _ together).1.trans (mem_filter.1 here).2
    exact Gadget.factor_local _ _ _ _ _ _ (fun i together => old _ (atHost together))
      fun i together => new _ (by simpa [moved] using atHost together)
  · rcases P.paired_or_single e with ⟨p, k, rfl⟩ | ⟨r, rfl⟩
    · simpa [oldEnds] using old (p, k, side) here
    · simpa [oldEnds] using new (P.single r, side) (by simpa [moved] using here)

/-- The network with the gadgets in place of the pairs. The gadget of a pair may depend on the data. -/
abbrev rewired : Network G Δ where
  Node := N.Node
  Wire := N.Wire
  node i := N.node (P.moved o i)
  offset i := N.offset (P.moved o i)
  load e δ := (P.kind e).elim (fun x => (gadget x.1 δ).load x.2) fun _ => N.load e δ
  tensor u δ z :=
    ∑ y ∈ box fun x => if N.node (P.terminal x) = u then N.loadAtEnd A (P.terminal x) δ else 0,
      P.withFactors A gadget u δ y z
  tensor_local _ _ _ _ same := sum_congr rfl fun _ _ => withFactors_local A gadget merged (fun _ _ => rfl) same

/-! ## The value -/

/-- The four factors of one gadget may be at different sites, but they all see the same numbers. So the factors can be
collected by gadgets instead of by sites. -/
theorem prod_factors (δ : Δ) (Y : P.Pair × G → Terminal → ℕ) (z : N.Wire × G → ℕ) :
    ∏ a, ∏ x, P.factorAt A gadget (A.act a δ) (fun x => Y (x.1, a + N.offset (P.terminal x)) x.2)
      (fun i => z (i.1, a + N.offset (P.moved o i))) x =
    ∏ p : P.Pair × G, ∏ t, (gadget p.1 (A.act p.2 δ)).factor t (Y p) fun i => z (P.wire p.1 i.1, p.2) := by
  simp only [factorAt, moved, kind_wire, Sum.elim_inl]
  rw [prod_comm, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun p _ => Eq.trans (prod_congr rfl fun t _ => ?_) prod_comm
  refine Fintype.prod_equiv (Equiv.addRight (N.offset (P.terminal (p, t)))) _ _ fun a => ?_
  dsimp only [Equiv.coe_addRight]
  rw [act_act, add_comm _ a]
  refine Gadget.factor_local _ _ _ _ _ _ (fun i together => ?_) fun i together => ?_
  all_goals rw [(merged p _ _ together).2]

/-- The term of the new network for the assignment `z`, as a sum over the numbers `Y` at all old ends. -/
theorem prod_rewired (δ : Δ) (z : N.Wire × G → ℕ) :
    (∏ a, ∏ u, (rewired A gadget merged).tensor u (A.act a δ) fun i => z (i.1, a + N.offset (P.moved o i))) =
    ∑ Y ∈ P.endValues A δ,
      (∏ p, ∏ t, (gadget p.1 (A.act p.2 δ)).factor t (Y p) fun i => z (P.wire p.1 i.1, p.2)) *
      N.term A δ (P.numberAtEnd Y fun r => z (P.single r.1, r.2)) := by
  -- Together, the nodes of one site sum over all its old ends.
  have site (δ : Δ) (z : N.Wire × Bool → ℕ) : ∏ u, (rewired A gadget merged).tensor u δ z =
      ∑ y ∈ box fun x => N.loadAtEnd A (P.terminal x) δ, ∏ u, P.withFactors A gadget u δ y z :=
    prod_sum_owned (fun x => N.node (P.terminal x)) (fun x => N.loadAtEnd A (P.terminal x) δ)
      (fun u y => P.withFactors A gadget u δ y z)
      fun _ _ _ same => withFactors_local A gadget merged same fun _ _ => rfl
  rw [prod_congr rfl fun a _ => site (A.act a δ) fun i => z (i.1, a + N.offset (P.moved o i)), prod_univ_sum]
  -- Name each old end after the site of its pair, instead of the site of its node.
  symm
  refine sum_nbij' (fun Y a x => Y (x.1, a + N.offset (P.terminal x)) x.2)
    (fun X p i => X (p.2 - N.offset (P.terminal (p.1, i))) (p.1, i))
    ?byNodes ?byPairs (fun _ _ => by simp) (fun _ _ => by simp) fun Y _ => ?term
  case byNodes =>
    simp only [mem_endValues, Fintype.mem_piFinset, mem_range, Network.loadAtEnd, act_act]
    exact fun Y fits a x => add_comm a _ ▸ fits (x.1, a + N.offset (P.terminal x)) x.2
  case byPairs =>
    simp only [mem_endValues, Fintype.mem_piFinset, mem_range, Network.loadAtEnd, act_act]
    exact fun X fits p i => by simpa only [add_sub_cancel] using fits (p.2 - N.offset (P.terminal (p.1, i))) (p.1, i)
  case term =>
    rw [← prod_factors A gadget merged]
    simp only [withFactors, prod_mul_distrib, prod_fiberwise]
    refine congrArg _ (prod_congr rfl fun a _ => prod_congr rfl fun u _ => congrArg _ (funext fun ⟨e, side⟩ => ?_))
    rcases P.paired_or_single e with ⟨p, k, rfl⟩ | ⟨r, rfl⟩ <;> simp [numberAtEnd, oldEnds, moved]

/-- **The gadgets take the place of the tests** in `contraction_eq_opened`. -/
theorem contraction_rewired (δ : Δ) : (rewired A gadget merged).contraction A δ =
    ∑ Y ∈ P.endValues A δ, (∏ p, (gadget p.1 (A.act p.2 δ)).value (Y p)) * P.opened A δ Y := by
  rw [Network.contraction, sum_congr rfl fun z _ => prod_rewired A gadget merged δ z, sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  -- The gadgets read only the new wires, and the old tensors only the single wires.
  rw [Network.assignments, P.sum_box fun e => (rewired A gadget merged).load e.1 (A.act e.2 δ)]
  simp only [kind_wire, kind_single, Sum.elim_inl, Sum.elim_inr, Gadget.value, opened]
  rw [prod_univ_sum, sum_mul_sum]

/-! ## The bounds -/

/-- At most two new ends are attached at each old end. -/
theorem rewired_degree {D : ℕ} (degree : N.DegreeAtMost D) : (rewired A gadget merged).DegreeAtMost (2 * D) := by
  intro u
  -- The only end of a pair that can move is the near end of its second wire.
  let mover (i : N.Wire × Bool) := (P.kind i.1).elim (fun x => P.terminal (x.1, nearEnd true)) fun _ => i
  have covered : (rewired A gadget merged).ends u ⊆ N.ends u ∪ (N.ends u).image mover := by
    rintro ⟨e, side⟩ here
    have here : N.node (P.moved o (e, side)) = u := (mem_filter.1 here).2
    rcases P.paired_or_single e with ⟨p, k, rfl⟩ | ⟨r, rfl⟩ <;>
      simp only [moved, kind_wire, kind_single, Sum.elim_inl, Sum.elim_inr, Merging.attached] at here
    · split_ifs at here with moves
      · exact mem_union_right _ (mem_image.2 ⟨_, Network.mem_ends.2 here, by cases moves.2; simp [mover]⟩)
      · exact mem_union_left _ (Network.mem_ends.2 here)
    · exact mem_union_left _ (Network.mem_ends.2 here)
  calc _ ≤ (N.ends u).card + ((N.ends u).image mover).card := (card_le_card covered).trans (card_union_le _ _)
    _ ≤ 2 * D := by linarith [degree u, card_image_le (s := N.ends u) (f := mover)]

/-- The new network is tame if the gadgets obey the same bounds as the old network, and read few bits of the data. -/
theorem rewired_tame {l r c : ℕ} (tame : N.Tame l r c) (r_pos : 0 < r) (reads : ∀ p, Reads c (gadget p))
    (loads : ∀ p δ k, (gadget p δ).load k ≤ c * l)
    (heights : ∀ p δ t x z, HasHeight (c * l ^ 2) ((gadget p δ).factor t x z)) :
    (rewired A gadget merged).Tame l r (2 * (c + c * c)) where
  degree := (rewired_degree A gadget merged tame.degree).mono (by omega)
  load_le e δ := by
    refine le_trans ?_ (Nat.mul_le_mul_right l (by omega : c ≤ _))
    rcases P.paired_or_single e with ⟨p, k, rfl⟩ | ⟨r, rfl⟩ <;> simp [loads, tame.load_le]
  load_reads e := by
    refine .mono (r := c) ?_ (by omega)
    rcases P.paired_or_single e with ⟨p, k, rfl⟩ | ⟨r, rfl⟩
    exacts [by simpa using (reads p).map (·.load k), by simpa using tame.load_reads (P.single r)]
  tensor_reads u := by
    -- A node reads its old tensor, the loads at its old ends, and the gadgets at these ends.
    let atNode := univ.filter fun x => N.node (P.terminal x) = u
    have old : Reads ((c + c * c) * r) fun δ =>
        (N.tensor u δ, fun x => if N.node (P.terminal x) = u then N.loadAtEnd A (P.terminal x) δ else 0) :=
      tame.reads_nearby A r_pos u fun δ δ' sameTensor sameLoads =>
        Prod.ext sameTensor (funext fun x => ite_congr rfl (sameLoads _) fun _ => rfl)
    have new : Reads (atNode.card * c) fun δ (x : atNode) => gadget x.1.1 (A.act (N.offset (P.terminal x)) δ) :=
      .of_family atNode (fun x => (reads x.1).comp (A.wiring (N.offset (P.terminal x))))
        fun δ δ' same => funext fun x => same x.1 x.2
    have few : (c + c * c) * r + atNode.card * c ≤ 2 * (c + c * c) * r := by
      have ends : atNode.card ≤ c := tame.degree.card_at_node P.terminal_injective u
      linarith [Nat.mul_le_mul_right c ends, Nat.le_mul_of_pos_right (c * c) r_pos, Nat.zero_le (c * r)]
    refine ((old.pair new).mono few).determines fun δ δ' same => ?_
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨sameTensor, sameLoads⟩, sameGadgets⟩ := same
    refine funext fun z => sum_congr (congrArg box sameLoads) fun y _ => ?_
    refine congrArg₂ (· * ·) (prod_congr rfl fun x here => ?_) (congrFun sameTensor _)
    exact congrArg (Gadget.factor · _ _ _) (congrFun sameGadgets ⟨x, here⟩)
  height u δ z := by
    have terms := tame.card_box_le P.terminal_injective u (n := fun x => N.loadAtEnd A (P.terminal x) δ)
      fun _ => tame.load_le _ _
    have factors := tame.degree.card_at_node P.terminal_injective u
    refine .mono (.sum (fun _ _ => (HasHeight.prod fun _ _ => heights _ _ _ _ _).mul (tame.height _ _ _)) terms) ?_
    linarith [Nat.mul_le_mul_right (c * l ^ 2) factors, Nat.zero_le (c * l ^ 2)]

end Superlinear.Pairing
