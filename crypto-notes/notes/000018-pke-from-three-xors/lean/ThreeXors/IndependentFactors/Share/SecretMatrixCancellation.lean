import ThreeXors.IndependentFactors.Share.RowsWithPads
import ThreeXors.IndependentFactors.Share.SpacesOfOneStep

/-! # The cancellation in one branch

Lemma 20.19, which holds the idea of the sharing. A branch draws two vectors G⁺ and G⁻ of common factors, a secret
vector r, a secret matrix R and masks μ, μ⁺, μ⁻. For the right factor b it forms one table and two vectors,

    F = μ + r·G⁺,    F⁺ = μ⁺ + R G⁻ + r b,    F⁻ = μ⁻ + Rᵀ G⁺.

The terms with R cancel, so F b is F⁺·G⁺ + F⁻·G⁻ plus products with a mask (`post_mul_eq`). The two inner products are
the two sides. Apart from r b, the entries of F⁺ are rows for G⁻, so they look uniform to someone who sees G⁺
(`Hide.prods_true`). In the same way, F and F⁻ look uniform to someone who sees G⁻ (`Hide.prods_false`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {X Name Col Mask : Type} [DecidableEq X] {P : Pairs X} {a : Arrays P Name Col Mask} {g : P.A × F2}

/-- The sets to which the rows of the scheme + are blind. The row `none` is F, which has the window of the left
component, and the others are the entries of F⁻. -/
def Arrays.further (a : Arrays P Name Col Mask) (g : P.A × F2) (i : Option (Name ⊕ Col)) : Finset X :=
  i.elim (P.α g.1) (a.G g false).own

/-- The common factors G⁺ and G⁻ of the branch `g`, as functions of their seeds. -/
abbrev Arrays.Factors (a : Arrays P Name Col Mask) (g : P.A × F2) : Type 1 :=
  ∀ e, (a.G g e).Factors a.T (a.S g e)

namespace Arrays.Factors
variable (F : a.Factors g)

/-- The coins of a branch. For the scheme + they are a seed, masks, and the own factors r and R. For the scheme − they
are only a seed and masks, since its own factors are the same matrix R. -/
abbrev Coins : Type :=
  ((F true).K × (∀ i m, Bl ((a.G g true).mask m ∪ a.further g i)) × ∀ i y, Bl ((a.G g true).own y ∪ a.further g i)) ×
    (F false).K × ∀ y m, Bl ((a.G g false).mask m ∪ (a.G g true).own y)

variable {F} (c : F.Coins) (b : Table X)

/-- The seed of the common factors with the sign `e`. -/
def key : ∀ e, (F e).K
  | true => c.1.1
  | false => c.2.1

/-- The masks μ⁺ and μ⁻ in the entries of F⁺ and F⁻. -/
def mask : Bool → Name ⊕ Col → Mask → Table X
  | true, y, m => c.2.2 y m
  | false, z, m => c.1.2.1 (some z) m

/-- The masks of F⁺ are blind to mask windows of the scheme − and to own windows of the scheme +, and conversely. -/
theorem mask_mem : ∀ e y m, mask c e y m ∈ Bl ((a.G g (!e)).mask m ∪ (a.G g e).own y)
  | true, y, m => (c.2.2 y m).2
  | false, z, m => (c.1.2.1 (some z) m).2

variable [Fintype Name] [Fintype Col] [Fintype Mask]

/-- The row F = μ + r·G⁺, under which the left component is posted. -/
def post : Table X := ∑ m, (c.1.2.1 none m : Table X) + ∑ y, (c.1.2.2 none y : Table X) * (F true).common c.1.1 y

/-- The entries of F⁺ and F⁻ without their masks. -/
def bare : Bool → Name ⊕ Col → Table X
  | true, y => ∑ z, (c.1.2.2 (some z) y : Table X) * (F false).common c.2.1 z + c.1.2.2 none y * b
  | false, z => ∑ y, (c.1.2.2 (some z) y : Table X) * (F true).common c.1.1 y

/-- The entries of F⁺ and F⁻. The entry `y` will be multiplied by the common factor `y` with the same sign. -/
def row (e : Bool) (y : Name ⊕ Col) : Table X := ∑ m, mask c e y m + bare c b e y

/-- The shares of the branch with the sign `e`, which are the products in F⁺·G⁺ or in F⁻·G⁻. -/
def prods (e : Bool) : Name ⊕ Col × a.T.Node → Fin 2 → Table X := (F e).prods (key c e) (row c b e)

/-- The remainder of the branch, which comes from the masks of the pads among the common factors. -/
def rest : Table X := ∑ e, ∑ w, bare c b e (.inr w) * (F e).W (key c e) w

/-- The cancellation, before the masks μ⁺ and μ⁻ are added. The term G⁺·R G⁻ occurs in both inner products. -/
theorem post_mul : post c * b = (∑ m, (c.1.2.1 none m : Table X)) * b +
    ∑ e, ∑ y, bare c b e y * (F e).common (key c e) y := by
  have twice : ∑ y, (∑ z, (c.1.2.2 (some z) y : Table X) * (F false).common c.2.1 z) * (F true).common c.1.1 y =
      ∑ z, (∑ y, (c.1.2.2 (some z) y : Table X) * (F true).common c.1.1 y) * (F false).common c.2.1 z := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm.trans (by simp only [mul_right_comm])
  simp only [post, Fintype.sum_bool, bare, key, add_mul, Finset.sum_add_distrib, twice]
  rw [add_right_comm (∑ z, _), ZModModule.add_self, zero_add]
  simp only [Finset.sum_mul, mul_right_comm _ b]

/-- **Lemma 20.19(b).** F b is the sum of the shares, the remainder, and the products with the masks μ, μ⁺ and μ⁻. -/
theorem post_mul_eq : post c * b = (∑ m, (c.1.2.1 none m : Table X)) * b +
    ∑ e, ∑ x, prods c b e x 0 * prods c b e x 1 + rest c b +
    ∑ e, ∑ x, (∑ m, (F e).prods (key c e) (mask c e · m) x 0) * (F e).second (key c e) x := by
  -- A product with an unmasked row is the share plus the same product with the masks.
  have one (e x) : (F e).prods (key c e) (bare c b e) x 0 * (F e).prods (key c e) (bare c b e) x 1 =
      prods c b e x 0 * prods c b e x 1 +
        (∑ m, (F e).prods (key c e) (mask c e · m) x 0) * (F e).second (key c e) x := by
    rcases x with y | x <;>
      simp only [prods, Rows.Factors.prods, Rows.Factors.second, row, Matrix.cons_val_zero, Matrix.cons_val_one,
        Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul, add_mul, add_add_cancel_middle]
  simp only [post_mul, Rows.Factors.sum_mul_common, one, rest, Finset.sum_add_distrib]
  abel

variable {b} (good : a.Good)
include good

/-- F is blind to the window of the left component (Lemma 20.19(a)). -/
theorem post_mem : post c ∈ Bl (P.α g.1) :=
  add_mem (sum_mem fun m _ => Bl.mono (c.1.2.1 none m).2 Finset.subset_union_right) <| sum_mem fun y _ =>
    Bl.mul (Bl.mono (c.1.2.2 none y).2 Finset.subset_union_right)
      (Bl.mono ((F true).common_mem _ y) (good.left_common g y))

omit [Fintype Mask] in
/-- By the nesting conditions, the unmasked entries of F⁺ and F⁻ are blind to the own windows with their sign. -/
theorem bare_mem (hb : ∀ y, b ∈ Bl ((a.G g true).own y)) : ∀ e y, bare c b e y ∈ Bl ((a.G g e).own y)
  | true, y => add_mem
      (sum_mem fun z _ => Bl.mul (Bl.mono (c.1.2.2 (some z) y).2 Finset.subset_union_left)
        (Bl.mono ((F false).common_mem _ z) (good.own_common g false y z)))
      (Bl.mul (Bl.mono (c.1.2.2 none y).2 Finset.subset_union_left) (hb y))
  | false, z => sum_mem fun y _ => Bl.mul (Bl.mono (c.1.2.2 (some z) y).2 Finset.subset_union_right)
      (Bl.mono ((F true).common_mem _ y) (good.own_common g true z y))

/-- The entries of F⁺ and F⁻ are blind to the own windows with their sign (Lemma 20.19(a)). -/
theorem row_mem (hb : ∀ y, b ∈ Bl ((a.G g true).own y)) (e y) : row c b e y ∈ Bl ((a.G g e).own y) :=
  add_mem (sum_mem fun m _ => Bl.mono (mask_mem c e y m) Finset.subset_union_right) (bare_mem c good hb e y)

end Arrays.Factors

variable [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] {idx idx' size s : ℕ} {ε η : ℝ}

namespace Arrays.Factors
variable (F : a.Factors g)

/-- In each of the two schemes, taken by itself, the rows of the branch look uniform. -/
structure Hide (s : ℕ) (ε : ℝ) : Prop where
  /-- F and the entries of F⁻ look uniform. -/
  first : (F true).Hides (a.further g) (fun i y => (a.G g true).own y ∪ a.further g i) s ε
  /-- The entries of F⁺ look uniform, if r b is left out. -/
  second : (F false).Hides (a.G g true).own (fun y z => (a.G g true).own y ∪ (a.G g false).own z) s ε

/-- The coins for simulating the shares with the sign `e`: a seed, and uniform tables in place of F⁺ or F⁻. -/
abbrev Ideal (e : Bool) : Type := (F e).K × ∀ y, Bl ((a.G g e).own y)

variable {F}

/-- The simulated shares. They do not depend on the right factor. -/
def ideal {e : Bool} (q : F.Ideal e) : Name ⊕ Col × a.T.Node → Fin 2 → Table X := (F e).prods q.1 fun y => q.2 y

variable (h : F.Hide s ε) {b : Table X}
include h

/-- The first half of **Lemma 20.19(c).** The shares with the sign + can be simulated, because rows of the scheme − hide
r b. -/
theorem Hide.prods_true (hb : ∀ y, b ∈ Bl ((a.G g true).own y)) :
    (law fun c : F.Coins => prods c b true) ≈[s, ε] law (ideal (F := F) (e := true)) := by
  -- Separate the coins of the rows of the scheme − from all the others.
  let e : ((F true).K × (∀ i m, Bl ((a.G g true).mask m ∪ a.further g i)) ×
        ∀ y, Bl ((a.G g true).own y ∪ P.α g.1)) ×
      (F false).K × (∀ y m, Bl ((a.G g false).mask m ∪ (a.G g true).own y)) ×
        (∀ y z, Bl ((a.G g true).own y ∪ (a.G g false).own z)) ≃ F.Coins :=
    { toFun p := ((p.1.1, p.1.2.1, fun | none, y => p.1.2.2 y | some z, y => p.2.2.2 y z), p.2.1, p.2.2.1)
      invFun c := ((c.1.1, c.1.2.1, c.1.2.2 none), c.2.1, c.2.2, fun y z => c.1.2.2 (some z) y)
      left_inv _ := rfl
      right_inv c := Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl))) rfl }
  rw [← law_equiv e, ← law_comp (law_pair_unif (law_fst (Ξ := (∀ i m, Bl ((a.G g true).mask m ∪ a.further g i)) ×
    ∀ y, Bl ((a.G g true).own y ∪ P.α g.1)) fun k => k) fun _ => law_id) ideal]
  -- Fix the others. Then r b is a fixed vector δ, which uniform rows absorb.
  refine Indist.law_prod fun p => ?_
  let δ (y) : Bl ((a.G g true).own y) := ⟨p.2.2 y * b, Bl.mul (Bl.mono (p.2.2 y).2 Finset.subset_union_left) (hb y)⟩
  rw [← law_comp (law_add_right δ)]
  -- The shares are a 1-local function of the rows.
  refine (Indist.of_eq (law_congr fun q => ?_)).trans (h.second.map_shift
    (f := fun t => (F true).prods p.1 (t + fun y => (δ y : Table X)))
    (((F true).isProj_prods p.1).isShift.comp (by fun_prop))) |>.mono le_rfl (zero_add ε).le
  exact congrArg ((F true).prods p.1) (funext fun y => (add_assoc ..).symm)

/-- The second half of **Lemma 20.19(c).** The shares with the sign − can be simulated, and F looks uniform beside them,
because F and F⁻ are the rows of the scheme +. -/
theorem Hide.prods_false : (law fun c : F.Coins => (post c, prods c b false)) ≈[s, ε]
    law fun q : Bl (P.α g.1) × F.Ideal false => ((q.1 : Table X), ideal q.2) := by
  -- Regroup the ideal coins into uniform rows for the scheme + and the coins of the scheme −.
  let e : ((∀ i, Bl (a.further g i)) × (F false).K × ∀ y m, Bl ((a.G g false).mask m ∪ (a.G g true).own y)) ≃
      (Bl (P.α g.1) × F.Ideal false) × ∀ y m, Bl ((a.G g false).mask m ∪ (a.G g true).own y) :=
    { toFun p := ((p.1 none, p.2.1, fun z => p.1 (some z)), p.2.2)
      invFun q := (fun | none => q.1.1 | some z => q.1.2.2 z, q.1.2.1, q.2)
      left_inv p := Prod.ext (funext fun i => by cases i <;> rfl) rfl
      right_inv _ := rfl }
  rw [← law_comp (law_fst_of_bijective e.bijective)]
  -- When the latter are fixed, the view is a projection of the rows.
  exact Indist.law_prod' fun p => h.first.map_proj (f := fun t => (t none, (F false).prods p.1 fun z => t (some z)))
    (.prodMk (.apply none) (((F false).isProj_prods p.1).comp (by fun_prop)))

end Arrays.Factors

/-- Secure row schemes and pads give every branch the common factors that it needs. This applies Lemma 20.16 to both
schemes. -/
theorem Arrays.Good.factors {a : Arrays P Name Col Mask} (good : a.Good) (rows : ∀ g e, (a.G g e).Holds idx s η)
    (few : Fintype.card Name + Fintype.card Col + 1 ≤ 2 ^ idx) (pad : a.T.Holds idx' size s ε) (g : P.A × F2) :
    ∃ F : a.Factors g, F.Hide s (η + Fintype.card Col * ε) := by
  obtain ⟨f, hf⟩ := (rows g true).factors pad (a.S g true) (I := Option (Name ⊕ Col)) (by simpa using few)
    (E := a.further g) (fun | none => good.base_left g | some z => good.base_own g true z)
    (fun | none => good.left_common g | some z => good.own_common g true z) fun _ _ => rfl
  obtain ⟨f', hf'⟩ := (rows g false).factors pad (a.S g false) (I := Name ⊕ Col) (by simpa using Nat.le_of_succ_le few)
    (good.base_own g false) (good.own_common g false) fun _ _ => Finset.union_comm _ _
  exact ⟨fun | true => f | false => f', hf, hf'⟩

end Pke.IndependentFactors
