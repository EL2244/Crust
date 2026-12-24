import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.Rows.RowsWithRevealedFactors
import ThreeXors.Pads.Tree.ChoosingFamiliesOfPads
import Foundations.Bits.DegreeSmul

/-! # The forms of the reduction for rows

The first half of the proof of Proposition 20.15. The reduction writes each row, without its terms at the columns, as an
affine form Θ in the wires (`forms`). Two identities about Θ are proved here. Its value has the shape of a row, with
translated masks and factors (`eval_forms`). Its coefficient at each wire, after the change of origin, contains a pad as
a summand (`forms_plant`). `DistributionOfForms` draws the conclusions about distributions. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X V I : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype I] {T : PadTree X} {w : Wiring (Item T V)}
  {D : Finset X} {S : w.Wire V → T.Node → Finset X} {Z s : ℕ} {ε : ℝ}

variable (T I D) in
/-- A pad coin: the key of one pad, and a mask for each row. -/
abbrev PadCoin : Type := T.Key × (Unit × I → T.mask D)

variable (w) in
/-- The indicator χ that the pair `x.1` of hidden bits has the values `x.2`, as a form in all wires. -/
noncomputable def indicator (x : (V × V) × F2 × F2) : Form X (w.Wire V) := Form.lift .inl (Form.ind x.1 x.2)

namespace Print
variable (p : Pads T (fun _ : w.Wire V => D) S Unit I Z s ε)

/-- The pad z of the wire `u` with the coin `k`, in row `i`: a mask plus a sum of products. -/
def fill (u : w.Wire V) (k : PadCoin I T D) (i : I) : Table X := k.2 ((), i) + p.diag u k.1 () i

/-- The terms of Θ that contain a uniform factor: an own factor `e`, or a common factor `a` of a gate. `C` holds the
four encrypted tables of each item, and `g` the pad coins of the gates. -/
noncomputable def rest (κ : w.Coef X V) (e : I → w.Wire V × T.Node → Table X) (a : w.Gate × T.Node → Table X)
    (C : Item T V → F2 × F2 → Table X) (g : w.Gate → PadCoin I T D) (i : I) : Form X (w.Wire V) :=
  ∑ y : Item T V, e i (.inl y.1, y.2) • (∑ b, C y b • indicator w (y.1, b) + κ.2 y) +
    ∑ y : w.Gate × T.Node, ((a y * e i (.inr y.1, y.2)) • Form.unit none +
      (e i (.inr y.1, y.2) * p.P (.inr y.1) (g y.1).1 y.2 ()) • κ.1 y.1 0 +
      (a y * p.Q (.inr y.1) (g y.1).1 y.2 i) • κ.1 y.1 1)

/-- The form Θ of row `i` in the proof of Proposition 20.15. `μ` is the sum of the masks, `k` has a pad coin for each of
the four values of each pair of hidden bits, and `d` is the program with its selection tables. The hidden bits do not
occur. -/
noncomputable def forms (μ : I → Table X) (e : I → w.Wire V × T.Node → Table X) (a : w.Gate × T.Node → Table X)
    (k : (V × V) × F2 × F2 → PadCoin I T D) (g : w.Gate → PadCoin I T D)
    (d : w.Coef X V × (Item T V → F2 × F2 → Table X)) (i : I) : Form X (w.Wire V) :=
  μ i • Form.unit none + (∑ x, fill p (.inl x.1) (k x) i • indicator w x +
    ∑ γ, fill p (.inr γ) (g γ) i • Form.unit (some (.inr γ))) +
    rest p d.1 e a (fun y b => p.P (.inl y.1) (k (y.1, b)).1 y.2 () + d.2 y b) g i

/-- The forms are affine in the program and its selection tables, so a small circuit computes them. -/
theorem degLE_forms (μ e a k g) : DegLE (forms p μ e a k g) 1 := by
  have table (y b) : DegLE (fun d : w.Coef X V × (Item T V → F2 × F2 → Table X) => d.2 y b) 1 :=
    IsAffine.degLE_pi (by fun_prop)
  have gate (γ j) : DegLE (fun d : w.Coef X V × (Item T V → F2 × F2 → Table X) => d.1.1 γ j) 1 :=
    degLE_pi.2 fun u => IsAffine.degLE_pi (by fun_prop)
  have last (y) : DegLE (fun d : w.Coef X V × (Item T V → F2 × F2 → Table X) => d.1.2 y) 1 :=
    degLE_pi.2 fun u => IsAffine.degLE_pi (by fun_prop)
  exact degLE_pi.2 fun i => (DegLE.const _).add
    ((DegLE.sum _ fun y _ => ((DegLE.sum _ fun b _ =>
      ((DegLE.const _).add (table y b)).smul_const _).add (last y)).const_smul _).add
    (.sum _ fun y _ => ((DegLE.const _).add ((gate _ 0).const_smul _)).add ((gate _ 1).const_smul _)))

omit [Fintype V] in
/-- The pad of a wire looks uniform in all rows together. -/
theorem indist_fill (u : w.Wire V) : law (fill p u) ≈[s, ε] unifOn (.pi Set.univ fun _ => Bl D) := by
  have := (p.hides u).map_proj (f := fun t i => t ((), i)) (by fun_prop)
  rw [← unifOn_pi, ← law_comp (law_restrict (e := fun i : I => ((), i)) fun _ _ h => (Prod.mk.inj h).2)]
  exact this

omit [Fintype V] in
/-- The left factors of the pads are blind to the base. -/
theorem left_mem (u k y) : p.P u k y () ∈ Bl D := Bl.mono (p.P_mem _ _ _ _) Finset.subset_union_left

omit [Fintype V] in
/-- The right factors of the pads are blind to the base. -/
theorem right_mem (u k y i) : p.Q u k y i ∈ Bl D := Bl.mono (p.Q_mem _ _ _ _) Finset.subset_union_left

omit [Fintype V] in
/-- The pads are blind to the base. -/
theorem fill_mem (u k i) : fill p u k i ∈ Bl D :=
  add_mem ((iSup_le fun _ => Bl_antitone Finset.subset_union_left : T.mask D ≤ Bl D) (k.2 _).2)
    (sum_mem fun _ _ => Bl.mul (left_mem p _ _ _) (right_mem p _ _ _ _))

/-! ## The value of the forms -/

/-- The two factors of the value of a gate: a table for `j = 0` and a bit for `j = 1`. At an input wire both are taken
to be 1. -/
def factor (κ : w.Coef X V) (val : w.Wire V → Table X) (j : Fin 2) : w.Wire V → Table X :=
  Sum.elim 1 fun γ => Form.eval val (κ.1 γ j)

/-- The keyed common factors. At an input wire they are the left factors of its pad, and at the gates they are the given
tables `a`. -/
def common (key : V × V → T.Key) (a : w.Gate × T.Node → Table X) (y : w.Wire V × T.Node) : Table X :=
  y.1.elim (fun v => p.P (.inl v) (key v) y.2 ()) fun γ => a (γ, y.2)

variable {κ : w.Coef X V} {c : V → F2} {val : w.Wire V → Table X} {out : Item T V → Table X}
  (runs : Wiring.Runs (itemWin T D fun v => S (.inl v)) κ c val out)
include runs

omit p [Fintype I] in
/-- A sum over the four indicators picks out the active term. -/
private theorem eval_select (v : V × V) (f : F2 × F2 → Table X) :
    Form.eval val (∑ b, f b • indicator w (v, b)) = f (liveAt c v) := by
  simp [indicator, Form.eval_lift, show val ∘ Sum.inl = inputValue c from funext runs.input, Form.eval_ind]

/-- The value of Θ has the shape of a row. Its masks and factors are the uniform ones, translated by tables that depend
on the pad coins `K` of the active values and of the gates. -/
theorem eval_forms (μ e a k g) {E : Item T V → F2 × F2 → Table X} (live : ∀ y, E y (liveAt c y.1) = out y)
    {K : w.Wire V → PadCoin I T D} (hK : K = Sum.elim (fun v => k (v, liveAt c v)) g) (i : I) :
    Form.eval val (forms p μ e a k g (κ, E) i) =
      μ i + ∑ u, factor κ val 0 u * factor κ val 1 u * (K u).2 ((), i) +
      ∑ y : w.Wire V × T.Node, (e i y + factor κ val 1 y.1 * p.Q y.1 (K y.1).1 y.2 i) *
        common p (fun v => (K (.inl v)).1)
          (fun y => a y + factor κ val 0 (.inr y.1) * p.P (.inr y.1) (K (.inr y.1)).1 y.2 ()) y := by
  subst hK
  have last (y) : Form.eval val (κ.2 y) = out y := (runs.out y).symm
  have gate (γ) : val (.inr γ) = Form.eval val (κ.1 γ 0) * Form.eval val (κ.1 γ 1) := runs.gate γ
  -- Evaluate each form. At an item, the active selection table cancels against the output of the program.
  rw [forms, rest, Fintype.sum_prod_type (α₁ := V × V) (α₂ := F2 × F2)]
  simp only [map_add, map_smul, map_sum _ _ (Finset.univ : Finset (V × V)), map_sum _ _ (Finset.univ : Finset w.Gate),
    map_sum _ _ (Finset.univ : Finset (Item T V)), map_sum _ _ (Finset.univ : Finset (w.Gate × T.Node)),
    eval_select runs, Form.eval_unit_none, Form.eval_unit_some, smul_eq_mul, last, live, add_add_cancel_right, gate]
  -- What remains is the right side with its products multiplied out.
  simp only [fill, Pads.diag, factor, common, Fintype.sum_prod_type (α₂ := T.Node), Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.one_apply, add_mul, mul_add, Finset.sum_mul, Finset.sum_add_distrib]
  simp only [mul_one, mul_assoc, mul_comm, mul_left_comm]
  abel

omit p [Fintype I] in
/-- The left factor of a wire is blind to the window of the wire. -/
theorem factor_left_mem (u) : factor κ val 0 u ∈ Bl ((wireRows T w D S).common (.inr u)) := by
  cases u
  exacts [one_mem_Bl, runs.eval_mem (runs.left _)]

omit p [Fintype I] in
/-- The right factor of a wire is a constant, so it is blind to every set. -/
theorem factor_right_mem (u) (W : Finset X) : factor κ val 1 u ∈ Bl W := by
  cases u
  exacts [one_mem_Bl, Bl.mono (runs.eval_mem (runs.right _)) W.subset_univ]

omit p [Fintype I] in
/-- A mask of a pad, multiplied by the two factors of a wire, is absorbed by the masks of a row. -/
theorem factor_mul_mask_mem (u) {ζ : Table X} (h : ζ ∈ T.mask D) :
    factor κ val 0 u * factor κ val 1 u * ζ ∈ ⨆ m, Bl ((wireRows T w D S).mask m) := by
  refine (?_ : scale _ (T.mask D) ≤ _) (mul_mem_scale _ h)
  rw [scale, PadTree.mask, Submodule.map_iSup]
  refine iSup_le fun f => le_iSup_of_le (f, w.wireItem u) ?_
  rintro _ ⟨ζ, h, rfl⟩
  rw [LinearMap.mulLeft_apply, mul_comm]
  exact Bl.mul_inter h (Bl.mul (factor_left_mem runs u) (factor_right_mem runs u _))

/-! ## The columns of the forms -/

omit runs p [Fintype X] [DecidableEq X] [Fintype V] [Fintype I] in
/-- The coefficients of a single wire are constants. -/
private theorem unit_mem (u u' : Option (w.Wire V)) : (Form.unit u : Form X _) u' ∈ Bl D := by
  rw [Form.unit_apply]
  split_ifs
  exacts [one_mem_Bl, zero_mem _]

omit runs p [Fintype X] [DecidableEq X] [Fintype I] in
/-- The coefficients of an indicator are constants, so they are blind to every set. -/
theorem indicator_mem (x u) : indicator w x u ∈ Bl D := by
  simp only [indicator, Form.lift, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  refine sum_mem fun o _ => Bl.mul ?_ (unit_mem _ _)
  obtain ⟨a, e⟩ := Form.exists_ind_eq (X := X) x.1 x.2 o
  exact e ▸ Submodule.smul_mem _ _ one_mem_Bl

/-- If the given tables are blind to the base, then so are all coefficients of `rest`. -/
theorem rest_mem {e a C} (he : ∀ i y, e i y ∈ Bl D) (ha : ∀ y, a y ∈ Bl D) (hC : ∀ y b, C y b ∈ Bl D) (g i u) :
    rest p κ e a C g i u ∈ Bl D := by
  simp only [rest, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact add_mem (sum_mem fun y _ => Bl.mul (he _ _) (add_mem (sum_mem fun b _ => Bl.mul (hC _ _) (indicator_mem _ _))
      (Bl.mono ((runs.last y).mem u) (subset_itemWin _))))
    (sum_mem fun y _ => add_mem (add_mem (Bl.mul (Bl.mul (ha _) (he _ _)) (unit_mem _ _))
      (Bl.mul (Bl.mul (he _ _) (left_mem p _ _ _)) (Bl.mono ((runs.left _).mem u) (subset_itemWin _))))
      (Bl.mul (Bl.mul (ha _) (right_mem p _ _ _ _)) (Bl.mono ((runs.right _).mem u) (subset_itemWin _))))

/-- A gate reads only gates of smaller rank. So the coefficient of `rest` at a gate depends on the tables and coins of
another gate only if that one has a larger rank. -/
theorem rest_congr {e e' a a' g g'} (C) (γ : w.Gate) (input : ∀ i v h, e i (.inl v, h) = e' i (.inl v, h))
    (later : ∀ γ', w.rank γ < w.rank γ' → g γ' = g' γ' ∧ ∀ h, a (γ', h) = a' (γ', h) ∧
      ∀ i, e i (.inr γ', h) = e' i (.inr γ', h)) (i : I) :
    rest p κ e a C g i (some (.inr γ)) = rest p κ e' a' C g' i (some (.inr γ)) := by
  simp only [rest, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, input]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  by_cases lt : w.rank γ < w.rank y.1
  · obtain ⟨h₁, h₂⟩ := later _ lt
    rw [h₁, (h₂ y.2).1, (h₂ y.2).2]
  · have zero {f : w.Form X V} {o} (h : f.On (itemWin T D fun v => S (.inl v)) o (w.rank y.1)) :
        f (some (.inr γ)) = 0 := by_contra fun ne => lt (ENat.natCast_lt_natCast.1 (h.gate γ ne).2)
    simp [zero (runs.left _), zero (runs.right _), Form.unit_apply]

omit runs in
/-- Let `q` hold the pad coins of the opposite values and of the gates. The column at a wire is then its pad, up to the
change of origin at the input wires, plus the contribution of all other terms. -/
theorem forms_plant (μ e a k) (q : w.Wire V → PadCoin I T D) (d) (u : w.Wire V) (i : I) :
    forms p μ e a (plant (fun v => q (.inl v)) (oppositeAt c) k) (fun γ => q (.inr γ)) d i (some u) =
      Sum.elim (center (Table X) c fun v => fill p (.inl v) (q (.inl v))) (fun γ => fill p (.inr γ) (q (.inr γ))) u i +
      (∑ x with x.2 ≠ oppositeAt c x.1, fill p (.inl x.1) (k x) i • indicator w x + rest p d.1 e a
        (fun y b => p.P (.inl y.1) (plant (fun v => q (.inl v)) (oppositeAt c) k (y.1, b)).1 y.2 () + d.2 y b)
        (fun γ => q (.inr γ)) i) (some u) := by
  -- Separate the pads of the opposite values from those of the other values.
  have split : ∑ x, fill p (.inl x.1) (plant (fun v => q (.inl v)) (oppositeAt c) k x) i • indicator w x =
      ∑ v, fill p (.inl v) (q (.inl v)) i • indicator w (v, oppositeAt c v) +
        ∑ x with x.2 ≠ oppositeAt c x.1, fill p (.inl x.1) (k x) i • indicator w x := by
    rw [← Finset.sum_filter_add_sum_filter_not _ fun x : (V × V) × F2 × F2 => x.2 = oppositeAt c x.1]
    refine congrArg₂ (· + ·) ?_
      (Finset.sum_congr rfl fun x hx => by rw [plant, ite_eq_right (Finset.mem_filter.1 hx).2])
    simp [Finset.sum_filter, Fintype.sum_prod_type (α₁ := V × V), plant]
  -- These pads reach the input wires through the change of origin, and the pad of a gate occurs only at that gate.
  have alone : (∑ v, fill p (.inl v) (q (.inl v)) i • indicator w (v, oppositeAt c v) +
      ∑ γ, fill p (.inr γ) (q (.inr γ)) i • Form.unit (some (.inr γ)) : Form X (w.Wire V)) (some u) =
      Sum.elim (center (Table X) c fun v => fill p (.inl v) (q (.inl v)))
        (fun γ => fill p (.inr γ) (q (.inr γ))) u i := by
    cases u with
    | inl v =>
      have input (x) : indicator w x (some (.inl v)) = Form.ind x.1 x.2 (some v) :=
        Form.lift_apply Sum.inl_injective _ (some v)
      simp [← sum_opposite_eq_center, input, Form.unit_apply, mul_comm]
    | inr γ =>
      have gate (x) : indicator w x (some (.inr γ)) = 0 := Form.lift_apply_of_notMem _ (by simp)
      simp [gate, Form.unit_apply]
  rw [forms, split, ← alone]
  simp only [Pi.add_apply, Pi.smul_apply, Form.unit_apply, reduceCtorEq, ite_false, smul_zero]
  abel

end Print

end Pke.IndependentFactors
