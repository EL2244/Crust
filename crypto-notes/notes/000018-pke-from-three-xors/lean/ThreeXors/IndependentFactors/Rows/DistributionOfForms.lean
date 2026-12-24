import ThreeXors.IndependentFactors.Rows.AffineFormsOfReduction
import ThreeXors.IndependentFactors.Rows.EmbeddingIntoColumns
import ThreeXors.IndependentFactors.Rows.HybridOverColumns

/-! # The distribution of the forms for rows

The second half of the proof of Proposition 20.15, which establishes (20.3): the columns of Θ look uniform and
independent of its value, and the value is distributed as the rows without their terms at the columns (`ideal`).

After a translation of the uniform tables, the value no longer depends on the pad coins of the gates or of the opposite
values. We fix all other coins, and those pads then mask the columns by Lemma 20.14. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Print

open Pke.Keys Classical

variable {X V I : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype I] {T : PadTree X} {w : Wiring (Item T V)}
  {D : Finset X} {S : w.Wire V → T.Node → Finset X} {Z s s' n : ℕ} {ε : ℝ}
  (p : Pads T (fun _ : w.Wire V => D) S Unit I Z s ε)

variable (S D) in
/-- The keyed common factors of the gates, which are simply uniform tables. -/
abbrev Common : Type := ∀ y : w.Gate × T.Node, Bl ((wireRows T w D S).common (.inl (.inr y.1, y.2)))

variable (S D I) in
/-- For each row, its masks and its own factors other than those at the columns. -/
abbrev Own : Type :=
  (I → ∀ m, Bl ((wireRows T w D S).mask m)) × (I → ∀ y, Bl ((wireRows T w D S).own (.inl y)))

variable (S D) in
/-- The inactive selection tables. Of the four tables of an item, the one at the active value is ignored. -/
abbrev Idle : Type := ∀ y, F2 × F2 → Bl (itemWin T D (fun v => S (.inl v)) y)

variable (w D I) in
/-- All pad coins: one for each of the four values of each pair of hidden bits, and one for each gate. -/
abbrev AllKeys : Type := ((V × V) × F2 × F2 → PadCoin I T D) × (w.Gate → PadCoin I T D)

/-- The random variable Y of the paper: the rows without their terms at the columns. -/
def sample (x : ((V × V → T.Key) × Common D S) × Own I D S) (i : I) : Table X :=
  ∑ m, (x.2.1 i m : Table X) + ∑ y, (x.2.2 i y : Table X) * common p x.1.1 (fun y => x.1.2 y) y

/-- The forms Θ as a function of the coins of the reduction. -/
noncomputable def coinForms (x : (Common D S × Own I D S) × AllKeys I w D) :
    w.Coef X V × (Item T V → F2 × F2 → Table X) → I → Form X (w.Wire V) :=
  forms p (fun i => ∑ m, x.1.2.1 i m) (fun i y => x.1.2.2 i y) (fun y => x.1.1 y) x.2.1 x.2.2

omit [Fintype V] in
/-- The keyed common factors are blind to their windows in the scheme. -/
theorem common_mem (key : V × V → T.Key) (a : Common D S) (y) :
    common p key (fun y => a y) y ∈ Bl ((wireRows T w D S).common (.inl y)) := by
  obtain ⟨v | γ, h⟩ := y
  exacts [Bl.mono (p.P_mem _ _ _ _) Finset.inter_subset_right, (a (γ, h)).2]

omit [Fintype V] p in
/-- The common factors of the gates are blind to the base. -/
theorem common_mem_base (a : Common D S) (y) : (a y : Table X) ∈ Bl D :=
  Bl.mono (a y).2 (Finset.subset_inter (subset_itemWin _) Finset.subset_union_left)

/-- The rows are blind to the base. -/
theorem sample_mem (x i) : sample p x i ∈ Bl D :=
  add_mem (sum_mem fun m _ => Bl.mono (x.2.1 i m).2 (Finset.subset_inter Finset.subset_union_left (subset_itemWin _)))
    (sum_mem fun y _ => Bl.mul (Bl.mono (x.2.2 i y).2 Finset.subset_union_left) (Bl.mono (common_mem p _ _ y)
      (Finset.subset_inter (subset_itemWin _) Finset.subset_union_left)))

variable {κ : w.Coef X V} {c : V → F2} {val : w.Wire V → Table X} {out : Item T V → Table X}
  (runs : Wiring.Runs (itemWin T D fun v => S (.inl v)) κ c val out)
include runs

/-- The pad coins that enter the value of Θ: those of the active values and of the gates. -/
private def liveKeys (c : V → F2) (k : AllKeys I w D) : w.Wire V → PadCoin I T D :=
  Sum.elim (fun v => k.1 (v, liveAt c v)) k.2

/-- The tables that the pads add to the selection tables, the common factors, the masks and the own factors lie in the
spaces of these. So they form a translation `δ` of the uniform coins. -/
private theorem exists_translation_by_pads : ∃ δ : AllKeys I w D → Idle D S × Common D S × Own I D S, ∀ k,
    (∀ y b, (δ k).1 y b = p.P (.inl y.1) (k.1 (y.1, b)).1 y.2 ()) ∧
    (∀ y, (δ k).2.1 y = factor κ val 0 (.inr y.1) * p.P (.inr y.1) (k.2 y.1).1 y.2 ()) ∧
    (∀ i, ∑ m, ((δ k).2.2.1 i m : Table X) =
      ∑ u, factor κ val 0 u * factor κ val 1 u * (liveKeys c k u).2 ((), i)) ∧
    ∀ i y, (δ k).2.2.2 i y = factor κ val 1 y.1 * p.Q y.1 (liveKeys c k y.1).1 y.2 i := by
  have mask (k : AllKeys I w D) (i : I) : ∃ μ : ∀ m, Bl ((wireRows T w D S).mask m), ∑ m, (μ m : Table X) =
      ∑ u, factor κ val 0 u * factor κ val 1 u * (liveKeys c k u).2 ((), i) :=
    (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) _ _).1
      (by
        simp only [Finset.mem_univ, iSup_pos]
        exact sum_mem fun u _ => factor_mul_mask_mem runs u ((liveKeys c k u).2 ((), i)).2)
  choose μ hμ using mask
  exact ⟨fun k => (fun y b => ⟨_, p.P_mem (.inl y.1) (k.1 (y.1, b)).1 y.2 ()⟩,
    fun y => ⟨_, Bl.mul_inter (factor_left_mem runs (.inr y.1)) (p.P_mem (.inr y.1) (k.2 y.1).1 y.2 ())⟩, μ k,
    fun i y => ⟨_, Bl.mul (factor_right_mem runs y.1 _) (p.Q_mem y.1 (liveKeys c k y.1).1 y.2 i)⟩),
    fun k => ⟨fun _ _ => rfl, fun _ => rfl, hμ k, fun _ _ => rfl⟩⟩

omit runs p in
/-- Replaces the pad coins of the opposite values and of the gates by the fresh coins `x.2`. -/
private noncomputable def redraw (c : V → F2)
    (x : ((V × V) × F2 × F2 → PadCoin I T D) × (w.Wire V → PadCoin I T D)) : AllKeys I w D :=
  (plant (fun v => x.2 (.inl v)) (oppositeAt c) x.1, fun γ => x.2 (.inr γ))

omit runs p in
/-- Redrawing some of the pad coins leaves them uniform. -/
private theorem law_redraw : law (redraw (I := I) (w := w) (D := D) c) = unif _ := by
  let coins : (((V × V → PadCoin I T D) × ((V × V) × F2 × F2 → PadCoin I T D)) × (w.Gate → PadCoin I T D)) ≃
      ((V × V) × F2 × F2 → PadCoin I T D) × (w.Wire V → PadCoin I T D) :=
    ⟨fun x => (x.1.2, Sum.elim x.1.1 x.2), fun x => ((fun v => x.2 (.inl v), x.1), fun γ => x.2 (.inr γ)),
      fun _ => rfl, fun x => Prod.ext rfl (Sum.elim_comp_inl_inr x.2)⟩
  exact (law_equiv coins _).symm.trans (law_pair_unif (law_plant (oppositeAt c)) fun _ => law_id)

variable (S D I) in
/-- The coins that are fixed while the columns are masked: the uniform tables, and the pad coins of the input wires
before the opposite ones are redrawn. -/
private abbrev Fixed : Type := (Idle D S × Common D S × Own I D S) × ((V × V) × F2 × F2 → PadCoin I T D)

omit runs in
/-- The value of Θ, which depends on the fixed coins alone. -/
private def point (c : V → F2) (x : Fixed I D S) : I → Table X :=
  sample p ((fun v => (x.2 (v, liveAt c v)).1, x.1.2.1), x.1.2.2)

omit runs in
/-- The value of Θ is distributed as the rows without their terms at the columns. -/
private theorem law_point : law (point p c) = law (sample p) := by
  have keys : (law fun (k : (V × V) × F2 × F2 → PadCoin I T D) v => (k (v, liveAt c v)).1) = unif _ :=
    (law_comp (law_restrict (e := fun v => (v, liveAt c v)) fun _ _ h => (Prod.mk.inj h).1)
      fun (k : V × V → PadCoin I T D) v => (k v).1).trans (law_pi_unif fun _ => law_fst fun k => k)
  let order : ((Common D S × Own I D S) × (V × V → T.Key)) ≃ ((V × V → T.Key) × Common D S) × Own I D S :=
    ⟨fun x => ((x.2, x.1.1), x.1.2), fun x => ((x.1.2, x.2), x.1.1), fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv order,
    ← law_comp (law_pair_unif (law_snd (Ξ := Idle D S) fun x : Common D S × Own I D S => x) fun _ => keys)]
  rfl

variable (κ c val out) in
omit runs in
/-- The columns without the pads that mask them, t in the paper. They depend only on the fixed coins and on the pad
coins `g` of the gates. -/
private noncomputable def other (x : Fixed I D S) (g : w.Gate → PadCoin I T D) (u : w.Wire V) (i : I) : Table X :=
  (∑ v with v.2 ≠ oppositeAt c v.1, fill p (.inl v.1) (x.2 v) i • indicator w v + rest p κ
    (fun i y => x.1.2.2.2 i y + factor κ val 1 y.1 * p.Q y.1 (liveKeys c (x.2, g) y.1).1 y.2 i)
    (fun y => x.1.2.1 y + factor κ val 0 (.inr y.1) * p.P (.inr y.1) (g y.1).1 y.2 ())
    (plantPair (·.1) c (fun y => p.P (.inl y.1) (x.2 (y.1, liveAt c y.1)).1 y.2 () + out y) fun y b => x.1.1 y b)
    g i) (some u)

/-- The unmasked columns are blind to the base. -/
private theorem other_mem (x g u i) : other p κ c val out x g u i ∈ Bl D := by
  refine add_mem ?_ (rest_mem p runs
    (fun i y => add_mem (Bl.mono (x.1.2.2.2 i y).2 Finset.subset_union_left)
      (Bl.mul (factor_right_mem runs _ _) (right_mem p _ _ _ _)))
    (fun y => add_mem (common_mem_base _ y) (Bl.mul (Bl.mono (factor_left_mem runs _) (subset_itemWin _))
      (left_mem p _ _ _))) (fun y b => ?_) _ i _)
  · rw [Finset.sum_apply]
    exact sum_mem fun x _ => Bl.mul (fill_mem p _ _ _) (indicator_mem _ _)
  · unfold plantPair
    split_ifs
    exacts [add_mem (left_mem p _ _ _) (Bl.mono (runs.out_mem y) Finset.subset_union_left),
      Bl.mono (x.1.1 y b).2 Finset.subset_union_left]

/-- The unmasked column of a gate depends only on the pad coins of gates of larger rank. -/
private theorem other_congr (x) {g g'} (γ) (h : ∀ γ', w.rank γ < w.rank γ' → g γ' = g' γ') :
    other p κ c val out x g (.inr γ) = other p κ c val out x g' (.inr γ) := funext fun i => by
  simp only [other, Pi.add_apply, add_right_inj]
  refine rest_congr p runs _ γ (fun _ _ _ => ?_) (fun γ' lt => ?_) i
  · simp only [liveKeys, Sum.elim_inl]
  · simp only [liveKeys, Sum.elim_inr, h γ' lt, implies_true, and_self]

/-- The columns and the value of Θ, as a function of all coins, when the inactive selection tables are uniform. -/
private noncomputable def view (κ : w.Coef X V) (c : V → F2) (val : w.Wire V → Table X) (out : Item T V → Table X)
    (x : (Idle D S × Common D S × Own I D S) × AllKeys I w D) : (w.Wire V → I → Table X) × (I → Table X) :=
  Form.view val (coinForms p (x.1.2, x.2) (κ, plantPair (·.1) c out fun y b => x.1.1 y b))

/-- After the translation and the redrawing, the columns are fresh pads plus `other`, and the value does not depend on
these pads. -/
private theorem exists_view_eq : ∃ δ : AllKeys I w D → Idle D S × Common D S × Own I D S, ∀ (x : Fixed I D S) q,
    view p κ c val out (x.1 + δ (redraw c (x.2, q)), redraw c (x.2, q)) =
      (Sum.elim (center (Table X) c fun v => fill p (.inl v) (q (.inl v))) (fun γ => fill p (.inr γ) (q (.inr γ))) +
        other p κ c val out x fun γ => q (.inr γ), point p c x) := by
  obtain ⟨δ, hδ⟩ := exists_translation_by_pads p runs
  refine ⟨δ, fun ⟨⟨t, a, μ, e⟩, k⟩ q => ?_⟩
  obtain ⟨δ_idle, δ_common, δ_mask, δ_own⟩ := hδ (redraw c (k, q))
  -- An active value is not opposite, so its pad coin is not redrawn.
  have live (v) : (redraw c (k, q)).1 (v, liveAt c v) = k (v, liveAt c v) :=
    ite_eq_right (by simp [liveAt, oppositeAt])
  have keys : liveKeys c (redraw c (k, q)) = liveKeys c (k, fun γ => q (.inr γ)) := by
    simp only [liveKeys, live]
    rfl
  refine Prod.ext (funext₂ fun u i => ?_) (funext fun i => ?_)
  -- The columns. The translation cancels the pads in the inactive tables, and `forms_plant` isolates the new pads.
  · have tables : (fun (y : Item T V) b => p.P (.inl y.1) ((redraw c (k, q)).1 (y.1, b)).1 y.2 () +
        plantPair (·.1) c out (fun y b => (t y b : Table X) + (δ (redraw c (k, q))).1 y b) y b) = plantPair (·.1) c
          (fun y => p.P (.inl y.1) (k (y.1, liveAt c y.1)).1 y.2 () + out y) fun y b => t y b := by
      funext y b
      by_cases h : b = liveAt c y.1
      · rw [h, live]
        simp only [plantPair, liveAt, ite_true]
      · simp only [plantPair, show ¬b = (c y.1.1, c y.1.2) from h, ite_false, δ_idle,
          add_comm (t y b : Table X), add_add_cancel_left]
    simp only [view, Form.view, coinForms, Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,
      δ_common, δ_own, keys]
    refine (forms_plant p _ _ _ k q _ u i).trans (congrArg₂ (· + ·) rfl ?_)
    exact congrArg (fun C => _ + rest p κ _ _ C _ i (some u)) tables
  -- The value. The translation cancels everything that the pads add in `eval_forms`.
  · refine (eval_forms p runs _ _ _ _ _ (fun _ => ite_eq_left rfl) (K := liveKeys c (redraw c (k, q))) rfl i).trans ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib,
      δ_common, δ_mask, δ_own, add_add_cancel_right]
    simp only [liveKeys, Sum.elim_inl, Sum.elim_inr, live, add_add_cancel_right]
    rfl

/-- **Equation (20.3).** The columns and the value of Θ look like uniform columns next to an independent sample of the
rows. -/
theorem ideal (hn : len (w.Wire V → I → Table X) ≤ n) (hs : s' + n * (n + 1) ≤ s) :
    (law fun x : Idle D S × (Common D S × Own I D S) × AllKeys I w D =>
      Form.view val (coinForms p x.2 (κ, plantPair (·.1) c out fun y b => x.1 y b)))
      ≈[s', Fintype.card (w.Wire V) * ε]
      (unifOn (.pi Set.univ fun _ => .pi Set.univ fun _ => Bl D)).prod (law (sample p)) := by
  obtain ⟨δ, hδ⟩ := exists_view_eq p runs
  -- Translate the uniform tables and redraw the pad coins, which does not change the distribution.
  have change : law (view p κ c val out) = (unif (Fixed I D S)).bind fun x =>
      law fun q => view p κ c val out (x.1 + δ (redraw c (x.2, q)), redraw c (x.2, q)) := by
    rw [← law_comp_fst fun k => law_add_right (δ k), ← law_comp_snd fun _ => law_redraw (c := c),
      ← law_equiv (Equiv.prodAssoc ..), law_prod]
    rfl
  have target (μ : Law (w.Wire V → I → Table X)) :
      μ.prod (law (point p c)) = (unif _).bind fun x => μ.map fun cols => (cols, point p c x) :=
    (Law.bind_comm (unif _) μ fun x cols => .pure (cols, point p c x)).symm
  -- Fix all coins but the redrawn ones. The value is now a constant, and Lemma 20.14 applies to the columns.
  rw [← law_equiv (Equiv.prodAssoc ..), ← law_point p (c := c), target]
  refine (congrArg (· ≈[_, _] _) change).mpr (Indist.bind _ fun x => ?_)
  simp only [hδ]
  exact (indist_columns w.rank c (indist_fill p) (t := fun q => other p κ c val out x fun γ => q (.inr γ))
    (fun q u i _ => other_mem p runs x _ u i) (fun q q' v h => by rw [funext h])
    (fun q q' γ h => other_congr p runs x γ h) hn hs).map_proj (f := fun cols => (cols, point p c x)) (by fun_prop)

end Pke.IndependentFactors.Print
