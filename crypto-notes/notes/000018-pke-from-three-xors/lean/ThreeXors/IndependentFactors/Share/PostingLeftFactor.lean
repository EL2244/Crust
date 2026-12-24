import ThreeXors.IndependentFactors.Share.ComposingWithInnerSharing
import ThreeXors.IndependentFactors.Share.OperationsOnSharings

/-! # The reset layer

Construction 20.7 and Proposition 20.8. Each left component is posted under a fresh pad ζ + Σ P Q. This leaves over the
products P · (Q b), where b is the right factor (`Pairs.reset`). They are better in two ways: their left factors do not
depend on the data, and their windows are cut by sets of our choice. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X : Type} [DecidableEq X]

/-- **Construction 20.7,** the products P · (Q b) that a reset leaves over. There is one for each product P Q in the pad
of each left component, and `S` gives the cuts of these pads. -/
noncomputable def Pairs.reset (P : Pairs X) (T : PadTree X) (S : P.A → T.Node → Finset X) : Pairs X where
  O := P.A × T.Node
  A := P.A × T.Node
  B := {x : (P.A × T.Node) × P.B // P.orgA x.1.1 = P.orgB x.2}
  orgA := id
  orgB x := x.1.1
  α x := T.win (P.α x.1) (S x.1) x.2 0
  β x := T.win (P.α x.1.1.1) (S x.1.1.1) x.1.1.2 1 ∩ P.β x.1.2

variable {P : Pairs X} {T : PadTree X} {S : P.A → T.Node → Finset X} {Cl : Type} [Fintype Cl]

/-- The composite of the reset layer and a sharing of what it leaves over. It has one new aggregate for each class of
origins, and no new shares. -/
noncomputable def Share.reset (σ : Share (P.reset T S)) (cls : P.O → Cl) : Share P where
  L := Cl ⊕ σ.L
  J := σ.J
  space := Sum.elim (P.classSpace cls) σ.space
  org j := P.orgA (σ.org j).1
  side := σ.side
  win := σ.win
  rest o := P.cross cls o ⊔
    (⨆ (i) (_ : P.orgA i = o) (f) (j) (_ : P.orgB j = o), Bl ((P.α i ∪ T.leaf f) ∩ P.β j)) ⊔
    ⨆ (x : P.A × T.Node) (_ : P.orgA x.1 = o), σ.rest x
  cof o := Sum.elim (fun c => if c = cls o then P.rightSpace o else ⊥)
    fun l => ⨆ (x : P.A × T.Node) (_ : P.orgA x.1 = o), σ.cof x l

/-- After a reset, each left factor has a single component. -/
theorem Pairs.reset_left (v : P.A × T.Node → Table X) (w) (x : (P.reset T S).O) :
    (P.reset T S).left (v, w) x = v x := by
  rw [Pairs.left, Finset.sum_filter]
  exact (Finset.sum_ite_eq' Finset.univ x v).trans (ite_eq_left (Finset.mem_univ _))

/-- After a reset, each right factor is a factor Q of a pad times the old right factor. -/
theorem Pairs.reset_right (v Q : P.A × T.Node → Table X) (d : P.Data) (x : (P.reset T S).O) :
    (P.reset T S).right (v, fun y => Q y.1.1 * d.2 y.1.2) x = Q x * P.right d (P.orgA x.1) := by
  rw [show P.right d _ = ∑ j with _, _ from rfl, Finset.mul_sum]
  refine Finset.sum_bij (fun y _ => y.1.2) ?_ ?_ (fun j hj => ⟨⟨(x, j), (Finset.mem_filter.1 hj).2.symm⟩, ?_, rfl⟩) ?_
  · rintro ⟨⟨x', j⟩, e⟩ h
    obtain rfl : x' = x := (Finset.mem_filter.1 h).2
    simpa using e.symm
  · rintro y h y' h' e
    exact Subtype.ext (Prod.ext ((Finset.mem_filter.1 h).2.trans (Finset.mem_filter.1 h').2.symm) e)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · rintro ⟨⟨x', j⟩, e⟩ h
    obtain rfl : x' = x := (Finset.mem_filter.1 h).2
    rfl

variable (P T S) in
/-- The reset as a layer. It has no shares, and its remainders are the masks of the pads times the right factors. -/
def Layer.reset : Layer P (P.reset T S) where
  J := Empty
  parent x := P.orgA x.1
  org := nofun
  side := nofun
  win := nofun
  rest o := ⨆ (i) (_ : P.orgA i = o) (f) (j) (_ : P.orgB j = o), Bl ((P.α i ∪ T.leaf f) ∩ P.β j)

/-- The masks of the pads times the right factor lie in the remainder space of the reset. -/
theorem Pairs.Valid.mask_mul_mem {d : P.Data} (hd : P.Valid d) (W : ∀ i, T.mask (P.α i)) (o : P.O) :
    (∑ i with P.orgA i = o, (W i : Table X)) * P.right d o ∈ (Layer.reset P T S).rest o := by
  rw [Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have le : T.mask (P.α i) * P.rightSpace o ≤ (Layer.reset P T S).rest o := by
    simp only [PadTree.mask, Pairs.rightSpace, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
    exact fun j hj f => Bl_mul_le.trans (le_iSup₂_of_le i (Finset.mem_filter.1 hi).2
      (le_iSup₂_of_le f j (le_iSup_of_le hj le_rfl)))
  exact le (Submodule.mul_mem_mul (W i).2 (hd.right_mem o))

variable [Fintype X] {size s : ℕ} {ε : ℝ}

/-- Pads realize the reset layer. The coins are a key and a mask for each left component, and the left factors that are
left over depend on the keys alone. -/
noncomputable def Layer.resetMaps (p : Pads T P.α S Unit Unit size s ε) (cls : P.O → Cl) :
    (Layer.reset P T S).Maps cls (fun _ _ => True) (fun d d' => d.1 = d'.1) s (Fintype.card P.A * ε) where
  Ω := ∀ i, T.Key × T.mask (P.α i)
  post ω d i := d.1 i + ((ω i).2 + p.diag i (ω i).1 () ())
  inner ω d := (fun x => p.P x.1 (ω x.1).1 x.2 (), fun y => p.Q y.1.1.1 (ω y.1.1.1).1 y.1.1.2 () * d.2 y.1.2)
  prod := 0
  rest ω d o := (∑ i with P.orgA i = o, ((ω i).2 : Table X)) * P.right d o
  post_affine ω := by fun_prop
  inner_affine ω := .prodMk (.const _) (.pi fun y => by fun_prop)
  rest_deg ω := degLE_pi.2 fun o => (IsAffine.const _).degLE_mul (Pairs.isAffine_right o)
  prod_congr _ _ _ _ := rfl
  inner_congr _ _ _ _ := rfl
  post_mem ω d hd i := add_mem (hd.1 i) (add_mem (PadTree.mask_le _ (ω i).2.2) (p.diag_mem _ _ _ _))
  inner_valid ω d hd := ⟨fun _ => p.P_mem _ _ _ _, fun _ => Bl.mul_inter (p.Q_mem _ _ _ _) (hd.2 _)⟩
  prod_mem := nofun
  rest_mem ω d hd := hd.mask_mul_mem fun i => (ω i).2
  identity ω d hd o := by
    -- The products that are left over add up to (Σ P Q) b.
    have pads : ∑ x : P.A × T.Node with P.orgA x.1 = o, p.P x.1 (ω x.1).1 x.2 () *
        (p.Q x.1 (ω x.1).1 x.2 () * P.right d (P.orgA x.1)) =
        (∑ i with P.orgA i = o, p.diag i (ω i).1 () ()) * P.right d o := by
      simp only [Finset.sum_filter, Finset.sum_mul, Pads.diag, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : P.orgA i = o <;> simp [h, Finset.sum_mul, mul_assoc]
    refine .trans ?_ (congrArg _ (pads.symm.trans (Finset.sum_congr rfl fun x _ => (congrArg₂ (· * ·)
      (Pairs.reset_left (fun x => p.P x.1 (ω x.1).1 x.2 ()) _ x)
      (Pairs.reset_right _ (fun x => p.Q x.1 (ω x.1).1 x.2 ()) d x)).symm)))
    -- So the mask and Σ P Q both occur twice, once in the post and once outside it.
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_eq_zero (f := fun j : (Layer.reset P T S).J => _) nofun, Pairs.left]
    linear_combination (exp := 1) -ZModModule.add_self ((∑ i with P.orgA i = o, ((ω i).2 : Table X)) * P.right d o) -
      ZModModule.add_self ((∑ i with P.orgA i = o, p.diag i (ω i).1 () ()) * P.right d o)
  hides b := by
    refine ⟨Unit, inferInstance, inferInstance, 0, fun _ => nofun, fun d hd => ?_⟩
    -- Replace the pads by uniform tables, one at a time.
    have sums := Indist.pi_shift p.hides_single (Φ := fun w => P.classSum cls fun i => d.1 i + w i) fun w i => by
      have shift (a) : (fun j => d.1 j + Function.update w i a j) = Function.update (d.1 + w) i (d.1 i + a) := by
        funext j
        by_cases h : j = i <;> simp [h]
      simp only [shift]
      exact (Pairs.isShift_classSum _ i).comp (by fun_prop)
    -- The uniform tables absorb the data.
    rw [Pairs.law_classSum hd.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sums
    simp only [Pi.zero_apply]
    rw [law_fst fun u : ∀ c, P.classSpace cls c => (fun c => (u c : Table X), (Layer.reset P T S).live b 0)]
    exact sums.map_proj (f := fun u => (u, (Layer.reset P T S).live b 0)) (by fun_prop)

/-- **Proposition 20.8.** If the shares of the inner sharing read only the left components, then the shares of the
composite do not depend on the data at all. -/
theorem Share.Holds.reset {σ : Share (P.reset T S)} (cls : P.O → Cl) {idx : ℕ} {δ : ℝ}
    (pad : T.Holds idx size s ε) (h : σ.Holds (fun d d' => d.1 = d'.1) s δ) :
    (σ.reset cls).Holds (fun _ _ => True) s (δ + Fintype.card P.A * ε) := by
  obtain ⟨p⟩ := pad.single P.α S
  exact (h.layer (Layer.resetMaps p cls)).reindex (Equiv.emptySum Empty σ.J).symm

end Pke.IndependentFactors
