import NoAdvice.Tools.Masks

/-! # The tables of a copy

Three XORs proves that pads realize a copy, and keeps the tables inside the proof. An algorithm has to compute them, so
here they are written as definitions. Nothing in this file concerns security or running time. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Classical

variable {X I Ta Nm Cl : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype Cl] {T : PadTree X} {P : Pairs X}

/-- Independent pads, whose sum is a single product up to a remainder. -/
def mergeMaps (m : Merge T I) {Z : ℕ} (u : Pads T m.α (fun i y => m.H ∪ m.G i y) Unit Unit Z 0 1) : m.Maps 0 1 := by
  let P (k : ∀ i, T.Key × T.mask (m.α i)) (x : I × T.Node) := u.P x.1 (k x.1).1 x.2 ()
  let Q (k : ∀ i, T.Key × T.mask (m.α i)) (x : I × T.Node) := u.Q x.1 (k x.1).1 x.2 ()
  have hP (k x) : P k x ∈ Bl (m.α x.1 ∪ T.lam x.2 \ (m.H ∪ m.G x.1 x.2)) := u.P_mem _ _ _ _
  have hQ (k x) : Q k x ∈ Bl (m.α x.1 ∪ T.lam x.2 ∩ (m.H ∪ m.G x.1 x.2)) := u.Q_mem _ _ _ _
  refine {
    Key := ∀ i, T.Key × T.mask (m.α i)
    z k i := (k i).2 + u.diag i (k i).1 () ()
    p k y := ∑ i, P k (i, y)
    q k y := ∑ i, Q k (i, y)
    free k := ∑ i, ((k i).2 : Table X) + ∑ x, ∑ x' with x ≠ x', P k x * Q k x'
    z_mem k i := add_mem (PadTree.mask_le _ (k i).2.2) (u.diag_mem _ _ _ _)
    p_mem k y := sum_mem fun i _ => Bl.mono (hP k (i, y)) (Finset.union_subset_union (m.D_subset i)
      (Finset.sdiff_subset_sdiff le_rfl (Finset.union_subset_union_right (m.G_subset i y))))
    q_mem k y := sum_mem fun i _ => Bl.mono (hQ k (i, y)) (Finset.union_subset_union (m.D_subset i)
      (Finset.inter_subset_inter_left Finset.subset_union_left))
    sum_q_mem k := sum_mem fun y _ => sum_mem fun i _ =>
      Submodule.mem_iSup_of_mem i (Bl.mono (hQ k (i, y)) Finset.subset_union_left)
    free_mem k := add_mem (Submodule.mem_sup_left (sum_mem fun i _ => ?_))
      (Submodule.mem_sup_right (sum_mem fun x _ => sum_mem fun x' hx => ?_))
    sum_z k := ?_
    hides := indist_one }
  · exact (iSup_mono fun f => Bl_antitone (Finset.union_subset_union_left (m.D_subset i)) : T.mask _ ≤ _) (k i).2.2
  · refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem x' (Submodule.mem_iSup_of_mem
      (Finset.mem_filter.1 hx).2 (Bl.mono (Bl.mul_inter (hP k x) (hQ k x')) fun c hc => ?_)))
    have := @m.D_subset x.1 c
    have := @m.D_subset x'.1 c
    have := @m.G_subset x'.1 x'.2 c
    have := @Finset.disjoint_left.1 m.disjoint c
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hc ⊢
    tauto
  · have split (x : I × T.Node) : ∑ x', P k x * Q k x' = P k x * Q k x + ∑ x' with x ≠ x', P k x * Q k x' := by
      rw [Finset.filter_ne]
      exact (Finset.add_sum_erase _ (fun x' => P k x * Q k x') (Finset.mem_univ x)).symm
    rw [← Fintype.sum_prod_type_right (P k), ← Fintype.sum_prod_type_right (Q k), Finset.sum_mul_sum]
    simp only [split, Finset.sum_add_distrib]
    rw [add_add_add_comm, Table.add_self, add_zero, Fintype.sum_prod_type]
    rfl

/-- Both factors are posted under merged pads, and the factors of the pads form the new product. -/
def planMaps (π : Plan P T Cl Ta Nm) (u : ∀ o, (π.left o).Maps 0 1) (v : ∀ o, (π.right o).Maps 0 1) :
    π.copy.Maps 0 1 := by
  have z_mem (o k) : ∑ i, (u o).z k i ∈ P.leftSpace o :=
    sum_mem fun i _ => Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem i.2 ((u o).z_mem k i))
  have out (o : P.O) (a : Fin 2) (y y') :
      pairWin T (π.D o) ((π.target o).marked (π.ta o) (π.org o)) (y, y') 0 ⊆
        π.D o ∪ (T.lam y ∩ T.lam y') \ ((π.target o).marked (π.ta o) (π.org o) 1 ∪ (π.target o).E a.succ) :=
    Finset.union_subset_union_right (Finset.subset_sdiff.2 ⟨Finset.inter_subset_left,
      (π.marked_subset o a).mono_left Finset.inter_subset_right⟩)
  refine {
    Key o := (u o).Key × (v o).Key
    pad o k := Sum.elim ((u o).z k.1) ((v o).z k.2)
    out o k c := ![(u o).p k.1 c.1 * (v o).p k.2 c.2, (u o).q k.1 c.1 * (v o).q k.2 c.2]
    rest o k b po := π.board.foreign po o (.inl (π.cls o)) * b + (u o).free k.1 * ∑ j, (v o).z k.2 j +
      (π.board.foreign po o (.inr (π.cls o)) * ∑ i, (u o).z k.1 i +
        (∑ y, (u o).p k.1 y) * (v o).free k.2 * ∑ y, (u o).q k.1 y)
    cof o k b := Sum.elim (fun c => if c = π.cls o then b else 0)
      fun c => if c = π.cls o then ∑ i, (u o).z k.1 i else 0
    pad_mem o k := by rintro (i | j); exacts [(u o).z_mem _ i, (v o).z_mem _ j]
    out_mem o k := fun (y, y') a => ?_
    rest_mem o k b hb po hpo := add_mem (Submodule.mem_sup_left (add_mem ?_ ?_))
      (Submodule.mem_sup_right (add_mem ?_ ?_))
    cof_mem o k b hb := ?_
    rest_posts o k b := (((Board.tableAffine_foreign ..).mul_const _).add (.const _)).add
      (((Board.tableAffine_foreign ..).mul_const _).add (.const _))
    rest_right o k po := ((TableAffine.id.const_mul _).add (.const _)).add (.const _)
    cof_right o k := .pi ?_
    identity o k d po h := ?_
    hides _ := indist_one }
  · fin_cases a
    · exact Bl.mul (Bl.mono ((u o).p_mem _ _) ((out o 0 y y').trans (Finset.union_subset_union_right
        (Finset.sdiff_subset_sdiff Finset.inter_subset_left subset_rfl)))) (Bl.mono ((v o).p_mem _ _)
        ((out o 1 y y').trans
        (Finset.union_subset_union_right (Finset.sdiff_subset_sdiff Finset.inter_subset_right subset_rfl))))
    · exact Bl.mul (Bl.mono ((u o).q_mem _ _) (Finset.union_subset_union_right
        (Finset.inter_subset_inter_right Finset.inter_subset_left))) (Bl.mono ((v o).q_mem _ _)
        (Finset.union_subset_union_right (Finset.inter_subset_inter_right Finset.inter_subset_right)))
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Board.Valid.foreign_mem hpo _ _)) hb
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_right ((u o).free_mem _))
      (sum_mem fun j _ => Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem j.2 ((v o).z_mem _ j)))
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Board.Valid.foreign_mem hpo _ _)) (z_mem o _)
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mul_mem_mul
      (sum_mem fun y _ => Submodule.mem_iSup_of_mem y (Bl.mono ((u o).p_mem _ y) (π.first_subset o y)))
      ((v o).free_mem _))) (P.iSup_fiber_left o ▸ (u o).sum_q_mem _)
  · rintro (c | c) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [hb, zero_mem _, z_mem o _, zero_mem _]
  · rintro (c | c) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [.id, .const _, .const _, .const _]
  · have left : π.board.total po (.inl (π.cls o)) =
        ∑ i, (u o).z k.1 i + P.left d o + π.board.foreign po o (.inl (π.cls o)) := by
      rw [P.left_eq, ← Finset.sum_add_distrib]
      exact (π.total_inl po o).trans (congrArg (· + _) (Finset.sum_congr rfl fun i _ => h (.inl i)))
    have right : π.board.total po (.inr (π.cls o)) =
        ∑ j, (v o).z k.2 j + P.right d o + π.board.foreign po o (.inr (π.cls o)) := by
      rw [P.right_eq, ← Finset.sum_add_distrib]
      exact (π.total_inr po o).trans (congrArg (· + _) (Finset.sum_congr rfl fun i _ => h (.inr i)))
    have hu := (u o).sum_z k.1
    have hv := (v o).sum_z k.2
    have sum (f g : T.Node → Table X) : ∑ c : π.copy.Comp, f c.1 * g c.2 = (∑ y, f y) * ∑ y, g y :=
      (Fintype.sum_prod_type' fun y y' => f y * g y').trans (Finset.sum_mul_sum ..).symm
    have letters (f : Cl ⊕ Cl → Table X) (a b : Table X) : ∑ l : π.copy.L, f l * Sum.elim
        (fun c => if c = π.cls o then a else 0) (fun c => if c = π.cls o then b else 0) l =
          f (.inl (π.cls o)) * a + f (.inr (π.cls o)) * b := (Fintype.sum_sum_type _).trans (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sum]
    refine .trans ?_ (congrArg _ (letters (π.board.total po) _ _).symm)
    rw [left, right, hu, hv]
    grind

/-- The new products of one copy are copied again. -/
def compMaps {σ : Copy P} {w : P.O → σ.Comp → Fin 2 → Finset X} {σ' : Copy (.ofComps P.O σ.Comp w)} (μ : σ.Maps 0 1)
    (μ' : σ'.Maps 0 1) (hw : ∀ o c a, w o c a ⊆ σ.out o c a) : (σ.comp σ').Maps 0 1 := by
  let data (o) (k : μ.Key o) := Pairs.dataOn w (· = o) fun _ => μ.out o k
  have valid (o k) : (Pairs.ofComps P.O σ.Comp w).Valid (data o k) :=
    Pairs.valid_dataOn (by rintro _ rfl c a; exact Bl.mono (μ.out_mem _ k c a) (hw _ c a))
  have right (o k) := Pairs.sum_mem_rightSpace fun c => Bl.mono (μ.out_mem o k c 1) (hw o c 1)
  have inl : TableAffine X fun (po : (σ.comp σ').Posts) o i => po o (.inl i) :=
    .pi fun o => .pi fun i => (TableAffine.id.apply o).apply _
  have inr : TableAffine X fun (po : (σ.comp σ').Posts) o i => po o (.inr i) :=
    .pi fun o => .pi fun i => (TableAffine.id.apply o).apply _
  refine {
    Key o := μ.Key o × μ'.Key o
    pad o k := Sum.elim (μ.pad o k.1) (μ'.post o k.2 (data o k.1))
    out o k := μ'.out o k.2
    rest o k b po := μ.rest o k.1 b (fun o i => po o (.inl i)) +
      μ'.rest o k.2 (∑ c, μ.out o k.1 c 1) fun o i => po o (.inr i)
    cof o k b := Sum.elim (μ.cof o k.1 b) (μ'.cof o k.2 (∑ c, μ.out o k.1 c 1))
    pad_mem o k := by rintro (i | j); exacts [μ.pad_mem o _ i, μ'.post_mem o _ (valid o _) j]
    out_mem o k := μ'.out_mem o _
    rest_mem o k b hb po hpo := Submodule.add_mem_sup (μ.rest_mem o _ b hb _ fun o i => hpo o (.inl i))
      (μ'.rest_mem o _ _ (right o _) _ fun o i => hpo o (.inr i))
    cof_mem o k b hb := by rintro (l | l); exacts [μ.cof_mem o _ b hb l, μ'.cof_mem o _ _ (right o _) l]
    rest_posts o k b := ((μ.rest_posts ..).comp inl).add ((μ'.rest_posts ..).comp inr)
    rest_right o k po := (μ.rest_right ..).add (.const _)
    cof_right o k := .pi (by rintro (l | l); exacts [(μ.cof_right o k.1).apply l, .const _])
    identity o k d po h := ?_
    hides _ := indist_one }
  have first := μ.identity o k.1 d (fun o i => po o (.inl i)) fun i => h (.inl i)
  have second := μ'.identity o k.2 (data o k.1) (fun o i => po o (.inr i)) fun i => (h (.inr i)).trans (add_zero _)
  rw [Pairs.left_dataOn (p := (· = o)) rfl, Pairs.right_dataOn (p := (· = o)) rfl] at second
  have total (l) : (σ.comp σ').total po l =
      l.elim (σ.total fun o i => po o (.inl i)) (σ'.total fun o i => po o (.inr i)) := by
    cases l <;> refine Finset.sum_congr rfl fun o _ => ?_ <;> rw [Finset.sum_filter, Finset.sum_filter] <;>
      exact (Fintype.sum_sum_type _).trans (by simp [Copy.comp])
  refine .trans ?_ (congrArg _ (Fintype.sum_sum_type _).symm)
  simp only [total, Sum.elim_inl, Sum.elim_inr]
  rw [first, second]
  abel

end NoAdvice
