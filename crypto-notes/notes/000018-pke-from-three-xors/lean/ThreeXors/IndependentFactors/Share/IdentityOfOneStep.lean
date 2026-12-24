import ThreeXors.IndependentFactors.Share.ComposingWithInnerSharing
import ThreeXors.IndependentFactors.Share.SecretMatrixCancellation

/-! # One step is correct

The first half of the proof of Theorem 20.18. Each left component is posted under the rows F of its two branches. Adding
up the cancellations of all branches writes each product in terms of posts, shares, a remainder and the products that
are left over (`Arrays.identity`). All of these lie in their spaces, and all but the shares are shown to be affine in
the data. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X Name Col Mask : Type} [DecidableEq X] {P : Pairs X} [Fintype Name] [Fintype Col] [Fintype Mask]

section SumMap
variable {A O J M : Type} [Fintype A] [Fintype J] [DecidableEq O] [DecidableEq (O ⊕ J)] [AddCommMonoid M] (f : A → O)
  (φ : A ⊕ J → M)

/-- The fiber of `Sum.map f id` over a point on the left is the fiber of `f`. -/
theorem sum_filter_map_inl (o : O) : ∑ i with i.map f id = .inl o, φ i = ∑ i with f i = o, φ (.inl i) := by
  simp [Finset.sum_filter]

omit [DecidableEq O] in
/-- The fiber of `Sum.map f id` over a point on the right is that point. -/
theorem sum_filter_map_inr (x : J) : ∑ i with i.map f id = .inr x, φ i = φ (.inr x) := by
  simp [Finset.sum_filter]

end SumMap

namespace Arrays
variable (a : Arrays P Name Col Mask)

/-- The step as a layer, with its shares and the spaces of its remainders. -/
noncomputable def layer : Layer P a.next where
  J := a.Keyed ⊕ a.Opened
  parent := a.parent
  org x := a.parent (.inr x)
  side := Sum.elim (fun x => x.1.2 + if x.2.1 then 0 else 1) fun x => x.1.2 + if x.2.1 then 0 else 1
  win
    | .inl x => ![(a.G x.1 x.2.1).own (.inl x.2.2), (a.G x.1 x.2.1).common (.inl x.2.2)]
    | .inr x => ![(a.G x.1 x.2.1).own (.inr x.2.2.1) ∩ a.opened x 0, a.opened x 1]
  rest o := ⨆ (g : P.A × F2) (_ : P.orgA g.1 = o) (e) (w) (f),
    Bl ((a.G g e).own (.inr w) ∩ ((a.G g e).common (.inr w) ∪ a.T.leaf f))

omit [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask] in
/-- A share is given by a branch, a sign and a product of that row scheme. -/
def index : a.Keyed ⊕ a.Opened ≃ (P.A × F2) × Bool × (Name ⊕ Col × a.T.Node) where
  toFun := Sum.elim (fun x => (x.1, x.2.1, .inl x.2.2)) fun x => (x.1, x.2.1, .inr x.2.2)
  invFun x := x.2.2.map (fun y => (x.1, x.2.1, y)) fun y => (x.1, x.2.1, y)
  left_inv := by rintro (x | x) <;> rfl
  right_inv := by rintro ⟨g, e, y | y⟩ <;> rfl

variable {a}

/-- A share has the origin of its branch. -/
theorem layer_org (x : a.layer.J) : a.layer.org x = P.orgA (a.index x).1.1 := by cases x <;> rfl

/-- The side of a share is the bit of its branch for the sign +, and the other bit for the sign −. -/
theorem layer_side (x : a.layer.J) : a.layer.side x = (a.index x).1.2 + if (a.index x).2.1 then 0 else 1 := by
  cases x <;> rfl

/-- A sum over the shares of an origin, taken branch by branch. -/
theorem sum_layer (o : P.O) (φ : (P.A × F2) × Bool × (Name ⊕ Col × a.T.Node) → Table X) :
    ∑ x with a.layer.org x = o, φ (a.index x) = ∑ g : P.A × F2 with P.orgA g.1 = o, ∑ e, ∑ y, φ (g, e, y) := by
  simp only [Finset.sum_filter, layer_org]
  refine (Fintype.sum_equiv a.index _ (fun x => if P.orgA x.1.1 = o then φ x else 0) fun _ => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp [Fintype.sum_prod_type (α₁ := Bool)]

/-- The products left over from an origin are one with its old right factor and one for each of its shares. -/
theorem sum_next (d : a.next.Data) (o : P.O) :
    ∑ o' with a.parent o' = o, a.next.left d o' * a.next.right d o' =
      (∑ g : P.A × F2 with P.orgA g.1 = o, ∑ m, d.1 (.inl g, m)) * (∑ j with P.orgB j = o, d.2 (.inl j)) +
        ∑ x with a.layer.org x = o, (∑ m, d.1 (.inr x, m)) * d.2 (.inr x) := by
  -- The two factors of a product that is left over.
  have left (o') : a.next.left d o' = ∑ i with i.map (fun g => P.orgA g.1) id = o', ∑ m, d.1 (i, m) := by
    simp only [Pairs.left, Finset.sum_filter]
    refine (Fintype.sum_prod_type (α₁ := (P.A × F2) ⊕ a.Keyed ⊕ a.Opened) (α₂ := Mask) _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.map (fun g => P.orgA g.1) id = o' <;> simp [next, h]
  have right (o') : a.next.right d o' = ∑ j : P.B ⊕ a.Keyed ⊕ a.Opened with j.map P.orgB id = o', d.2 j := rfl
  -- The origins of these products are the old origins and the shares.
  rw [Finset.sum_filter]
  refine (Fintype.sum_sum_type (α₁ := P.O) (α₂ := a.Keyed ⊕ a.Opened) _).trans (congrArg₂ _ ?_ ?_)
  · refine (Finset.sum_ite_eq' _ o fun o => a.next.left d (.inl o) * a.next.right d (.inl o)).trans ?_
    rw [ite_eq_left (Finset.mem_univ o)]
    exact congrArg₂ _ ((left _).trans (sum_filter_map_inl ..)) ((right _).trans (sum_filter_map_inl ..))
  · refine (Finset.sum_filter ..).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    exact congrArg₂ _ ((left _).trans (sum_filter_map_inr ..)) ((right _).trans (sum_filter_map_inr ..))

variable {F : ∀ g, a.Factors g}

/-- The coins of a step are independent coins for all its branches. -/
abbrev Coins (F : ∀ g, a.Factors g) : Type := ∀ i t, (F (i, t)).Coins

variable (ω : Coins F) (d : P.Data)

/-- The post of a left component is the component plus the rows F of its two branches. -/
def post (i : P.A) : Table X := d.1 i + ∑ t, Factors.post (ω i t)

/-- The two factors of a share. Of the data, they read only the right factor of its origin. -/
noncomputable def prod (x : a.layer.J) : Fin 2 → Table X :=
  Factors.prods (ω (a.index x).1.1 (a.index x).1.2) (P.right d (P.orgA (a.index x).1.1)) (a.index x).2.1
    (a.index x).2.2

/-- The remainder of an origin is the sum of the remainders of its branches. -/
noncomputable def rest (o : P.O) : Table X := ∑ g : P.A × F2 with P.orgA g.1 = o, Factors.rest (ω g.1 g.2) (P.right d o)

/-- The data of the products that are left over. The masks of the rows go into the left components, and the right
components are the old ones and the right factors of the shares. -/
def inner : a.next.Data :=
  (fun
    | (.inl g, m) => (ω g.1 g.2).1.2.1 none m
    | (.inr x, m) => let (g, e, y) := a.index x
      (F g e).prods (Factors.key (ω g.1 g.2) e) (Factors.mask (ω g.1 g.2) e · m) y 0,
   fun
    | .inl j => d.2 j
    | .inr x => let (g, e, y) := a.index x
      (F g e).second (Factors.key (ω g.1 g.2) e) y)

/-- (Layer-correct) for a step. It is the sum of Lemma 20.19(b) over the branches of the origin. -/
theorem identity (o : P.O) : P.left d o * P.right d o =
    (∑ i with P.orgA i = o, post ω d i) * P.right d o + ∑ x with a.layer.org x = o, prod ω d x 0 * prod ω d x 1 +
      rest ω d o + ∑ o' with a.parent o' = o, a.next.left (inner ω d) o' * a.next.right (inner ω d) o' := by
  have cancel (x u v w z : Table X) : x = x + (u + v + w + z) + v + w + (u + z) := by
    rw [show x + (u + v + w + z) + v + w + (u + z) = x + (u + v + w + z) + (u + v + w + z) by abel,
      add_add_cancel_right]
  -- Write each sum on the right as a sum over the branches of the origin: the posts, the shares, and the two sorts of
  -- products that are left over.
  have posts : ∑ i with P.orgA i = o, post ω d i =
      P.left d o + ∑ g : P.A × F2 with P.orgA g.1 = o, Factors.post (ω g.1 g.2) := by
    simp only [post, Finset.sum_add_distrib, Pairs.left, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  have prods : ∑ x with a.layer.org x = o, prod ω d x 0 * prod ω d x 1 = ∑ g : P.A × F2 with P.orgA g.1 = o,
      ∑ e, ∑ y, Factors.prods (ω g.1 g.2) (P.right d o) e y 0 * Factors.prods (ω g.1 g.2) (P.right d o) e y 1 :=
    (sum_layer (a := a) o fun x => Factors.prods (ω x.1.1 x.1.2) (P.right d (P.orgA x.1.1)) x.2.1 x.2.2 0 *
      Factors.prods (ω x.1.1 x.1.2) (P.right d (P.orgA x.1.1)) x.2.1 x.2.2 1).trans
      (Finset.sum_congr rfl fun g hg => by simp only [(Finset.mem_filter.1 hg).2])
  have masks : ∑ x with a.layer.org x = o, (∑ m, (inner ω d).1 (.inr x, m)) * (inner ω d).2 (.inr x) = _ :=
    sum_layer (a := a) o fun (g, e, y) =>
      (∑ m, (F g e).prods (Factors.key (ω g.1 g.2) e) (Factors.mask (ω g.1 g.2) e · m) y 0) *
        (F g e).second (Factors.key (ω g.1 g.2) e) y
  have first : (∑ g : P.A × F2 with P.orgA g.1 = o, ∑ m, (inner ω d).1 (.inl g, m)) *
      (∑ j with P.orgB j = o, (inner ω d).2 (.inl j)) =
      ∑ g : P.A × F2 with P.orgA g.1 = o, (∑ m, ((ω g.1 g.2).1.2.1 none m : Table X)) * P.right d o :=
    Finset.sum_mul ..
  -- Expand F b in each branch. Everything but the original product then occurs twice.
  rw [posts, sum_next, add_mul, Finset.sum_mul, prods, masks, first, rest]
  simp only [Factors.post_mul_eq, Finset.sum_add_distrib]
  exact cancel _ _ _ _ _

section Degrees
variable [Finite X]

theorem isAffine_post : IsAffine (post ω) := by
  unfold post
  fun_prop

theorem isAffine_inner : IsAffine (inner ω) := .prodMk (.const _) <| .pi fun
  | .inl j => (IsAffine.apply j).comp IsAffine.id.snd
  | .inr _ => .const _

omit [Fintype Mask] in
theorem isAffine_rest : IsAffine (rest ω) := by
  refine .pi fun o => .sum _ fun g => .sum _ fun e => .sum _ fun w => .mul_table _ ?_
  cases e <;> simp only [Factors.bare] <;> fun_prop

end Degrees

variable {d} (good : a.Good) (hd : P.Valid d)
include good hd

omit [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask] in
/-- By (Right-nested), the right factor is blind to every own window of the scheme +. -/
theorem right_mem (g : P.A × F2) (y) : P.right d (P.orgA g.1) ∈ Bl ((a.G g true).own y) :=
  sum_mem fun j hj => Bl.mono (hd.2 j) (good.own_right g y j (Finset.mem_filter.1 hj).2)

/-- A post is blind to the window of its component. -/
theorem post_mem (i : P.A) : post ω d i ∈ Bl (P.α i) :=
  add_mem (hd.1 i) (sum_mem fun t _ => Factors.post_mem (ω i t) good)

omit good hd in
/-- The shares have their windows whenever the rows in them are blind to the own windows. This serves for the real
shares and for the simulated ones. -/
theorem prods_mem (x : a.layer.J) (k) {B : Name ⊕ Col → Table X}
    (hB : ∀ y, B y ∈ Bl ((a.G (a.index x).1 (a.index x).2.1).own y)) (n : Fin 2) :
    (F (a.index x).1 (a.index x).2.1).prods k B (a.index x).2.2 n ∈ Bl (a.layer.win x n) := by
  rcases x with x | x <;> fin_cases n
  exacts [hB _, (F _ _).A_mem _ _, Bl.mul_inter (hB _) ((F _ _).P_mem _ _ _), (F _ _).Q_mem _ _ _]

/-- The factors of the shares are blind to their windows. -/
theorem prod_mem (x : a.layer.J) (n : Fin 2) : prod ω d x n ∈ Bl (a.layer.win x n) :=
  prods_mem x _ (Factors.row_mem _ good (right_mem good hd _) _) n

/-- The remainder of the step lies in its space. -/
theorem rest_mem (o : P.O) : rest ω d o ∈ a.layer.rest o := by
  refine Submodule.sum_mem _ fun g hg => Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun w _ => ?_
  obtain rfl := (Finset.mem_filter.1 hg).2
  refine (?_ : Bl _ * _ ≤ _) (Submodule.mul_mem_mul (Factors.bare_mem (ω g.1 g.2) good (right_mem good hd g) e (.inr w))
    ((F g e).W_mem _ w))
  rw [PadTree.mask, Submodule.mul_iSup]
  exact iSup_le fun f => Bl_mul_le.trans (le_iSup₂_of_le g rfl (le_iSup₂_of_le e w (le_iSup_of_le f le_rfl)))

omit good in
/-- The components of the products that are left over are blind to their windows. -/
theorem inner_valid : a.next.Valid (inner ω d) := by
  constructor
  · rintro ⟨g | x | x, m⟩
    exacts [((ω g.1 g.2).1.2.1 none m).2, Factors.mask_mem (ω x.1.1 x.1.2) _ _ m,
      Bl.mul_inter (Factors.mask_mem (ω x.1.1 x.1.2) _ _ m) ((F _ _).P_mem _ _ _)]
  · rintro (j | x | x)
    exacts [hd.2 j, (F _ _).A_mem _ _, (F _ _).Q_mem _ _ _]

end Arrays

end Pke.IndependentFactors
