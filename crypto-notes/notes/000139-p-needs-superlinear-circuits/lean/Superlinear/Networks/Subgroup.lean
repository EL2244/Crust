import Superlinear.Networks.Basic
import Superlinear.Networks.Boxes

/-! # The same network, described differently (operation O1)

A network that is invariant under all translations is also invariant under a subgroup. It then has fewer sites, and
each node and each wire has several copies at one site. The copies of a node form its *fiber*.

A wire may also be turned around. Neither change affects the value, the energy, the degree or the tameness. -/

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations
variable {G H K Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ] (N : Network G Δ) (A : Translations G Δ) {l r c : ℕ}

/-! ## Restricting to a subgroup -/

/-- The sites are split as `H × K`, and only `K` remains. The copy `f` of a node or a wire at the new site `b` is the
old node or wire at the site `φ (f, b)`. -/
abbrev restrict (φ : H × K ≃+ G) : Network K Δ where
  Node := N.Node × H
  Wire := N.Wire × H
  node i := (N.node (i.1.1, i.2), i.1.2 - (φ.symm (N.offset (i.1.1, i.2))).1)
  offset i := (φ.symm (N.offset (i.1.1, i.2))).2
  load e δ := N.load e.1 (A.act (φ (e.2, 0)) δ)
  tensor u δ z := N.tensor u.1 (A.act (φ (u.2, 0)) δ) fun i => z ((i.1, u.2 + (φ.symm (N.offset i)).1), i.2)
  tensor_local _ _ _ _ same := N.tensor_local _ _ _ _ fun _ here => same _ (Prod.ext here (add_sub_cancel_right _ _))

variable (φ : H × K ≃+ G)

/-- The data that the copy `f` sees at the new site `b`. -/
theorem act_copy (f : H) (b : K) (δ : Δ) :
    A.act (φ (f, 0)) ((A.restrict (remaining φ)).act b δ) = A.act (φ (f, b)) δ := by
  simp [← map_add]

theorem contraction_restrict (δ : Δ) :
    (N.restrict A φ).contraction (A.restrict (remaining φ)) δ = N.contraction A δ := by
  -- The wires have only changed their names.
  let oldName : (N.Wire × H) × K ≃ N.Wire × G := (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr φ.toEquiv)
  simp only [contraction, assignments, act_copy]
  refine (sum_box_rename oldName (fun e => N.load e.1 (A.act e.2 δ)) _).trans (sum_congr rfl fun z _ => ?_)
  -- So have the nodes.
  symm
  rw [← φ.toEquiv.prod_comp, Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun b _ => ?_
  rw [Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun u _ => prod_congr rfl fun f _ => congrArg _ (funext fun i => ?_)
  have sameWire : φ (f, b) + N.offset i = φ ((f, b) + φ.symm (N.offset i)) := by rw [map_add, φ.apply_symm_apply]
  exact congrArg (fun a => z (i.1, a)) sameWire

theorem energy_restrict (δ : Δ) : (N.restrict A φ).energy (A.restrict (remaining φ)) δ = N.energy A δ := by
  simp only [energy, act_copy]
  rw [← φ.toEquiv.sum_comp, Fintype.sum_prod_type, sum_comm (s := (univ : Finset H))]
  exact sum_congr rfl fun b _ => (Fintype.sum_prod_type _).trans sum_comm

/-- A copy of a node has one copy of each of its wire ends. -/
theorem card_ends_restrict (u : N.Node × H) : ((N.restrict A φ).ends u).card ≤ (N.ends u.1).card := by
  refine card_le_card_of_injOn (fun i => (i.1.1, i.2))
    (fun i here => mem_ends.2 (congrArg Prod.fst (mem_ends.1 here) :)) ?_
  rintro ⟨⟨e, f⟩, side⟩ here ⟨⟨e', f'⟩, side'⟩ here' same
  obtain ⟨rfl, rfl⟩ : e = e' ∧ side = side' := Prod.mk.inj same
  simpa using (mem_ends.1 here).trans (mem_ends.1 here').symm

theorem Tame.restrict {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) (φ : H × K ≃+ G) :
    (N.restrict A φ).Tame l r c where
  degree u := (N.card_ends_restrict A φ u).trans (h.degree _)
  load_le _ _ := h.load_le _ _
  load_reads e := (h.load_reads e.1).comp (A.wiring _)
  tensor_reads u :=
    ((h.tensor_reads u.1).comp (A.wiring (φ (u.2, 0)))).determines fun _ _ same => funext fun _ => congrFun same _
  height _ _ _ := h.height _ _ _

/-! ## Turning wires around -/

/-- The end `start e` of each wire becomes its end `false`, and the wire now belongs to the site of that end. -/
abbrev orient (start : N.Wire → Bool) : Network G Δ where
  Node := N.Node
  Wire := N.Wire
  node i := N.node (i.1, i.2 ^^ start i.1)
  offset i := N.offset (i.1, i.2 ^^ start i.1) - N.offset (i.1, start i.1)
  load e δ := N.load e (A.act (N.offset (e, start e)) δ)
  tensor u δ z := N.tensor u δ fun i => z (i.1, i.2 ^^ start i.1)
  tensor_local _ _ _ _ same := N.tensor_local _ _ _ _ fun _ here => same _ (by simpa using here)

variable (start : N.Wire → Bool)

theorem contraction_orient (δ : Δ) : (N.orient A start).contraction A δ = N.contraction A δ := by
  let oldName : N.Wire × G ≃ N.Wire × G := Equiv.prodCongrRight fun e => Equiv.addLeft (N.offset (e, start e))
  simp only [contraction, assignments, act_act]
  refine (sum_box_rename oldName (fun e => N.load e.1 (A.act e.2 δ)) _).trans ?_
  exact sum_congr rfl fun z _ => prod_congr rfl fun a _ => by simp [oldName, add_left_comm _ a]

theorem energy_orient (δ : Δ) : (N.orient A start).energy A δ = N.energy A δ := by
  simp only [energy, act_act, sum_comm (s := (univ : Finset G))]
  exact sum_congr rfl fun e _ => Equiv.sum_comp (Equiv.addLeft _) fun a => N.load e (A.act a δ) ^ 2

theorem card_ends_orient (u : N.Node) : ((N.orient A start).ends u).card ≤ (N.ends u).card := by
  refine card_le_card_of_injOn (fun i => (i.1, i.2 ^^ start i.1)) (fun i here => mem_ends.2 (mem_ends.1 here :)) ?_
  rintro ⟨e, side⟩ _ ⟨e', side'⟩ _ same
  obtain rfl : e = e' := congrArg Prod.fst same
  simpa using same

theorem Tame.orient {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) (start : N.Wire → Bool) :
    (N.orient A start).Tame l r c where
  degree u := (N.card_ends_orient A start u).trans (h.degree _)
  load_le _ _ := h.load_le _ _
  load_reads e := (h.load_reads e).comp (A.wiring _)
  tensor_reads u := (h.tensor_reads u).determines fun _ _ same => funext fun _ => congrFun same _
  height _ _ _ := h.height _ _ _

end Superlinear.Network
