import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies

/-! # Copies from pads

Lemma 21.10 (`Plan.holds`). Post the two factors of a product ab under pads z₁ and z₂, and merge each pad into one
product. Then ab ≡ z₁z₂ ≡ (p₁p₂)(q₁q₂), and the new factors depend only on the keys of the pads. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X Ta Nm Cl : Type} [DecidableEq X] {P : Pairs X} {T : PadTree X}

omit [DecidableEq X] in
/-- The space of a left factor, indexed by the type of the components of its origin. -/
theorem Pairs.iSup_fiber_left (o : P.O) : (⨆ i : {i // P.orgA i = o}, Bl (P.α i)) = P.leftSpace o := iSup_subtype

omit [DecidableEq X] in
/-- A left factor, as a sum over the type of the components of its origin. -/
theorem Pairs.left_eq (d : P.Data) (o : P.O) : P.left d o = ∑ i : {i // P.orgA i = o}, d.1 i :=
  Finset.sum_subtype _ (by simp) _

omit [DecidableEq X] in
/-- A right factor, as a sum over the type of the components of its origin. -/
theorem Pairs.right_eq (d : P.Data) (o : P.O) : P.right d o = ∑ j : {j // P.orgB j = o}, d.2 j :=
  Finset.sum_subtype _ (by simp) _

namespace Plan
variable (π : Plan P T Cl Ta Nm)

/-- The set E₂ lies outside all cuts of the left pads, so their left factors lie in the space `first`. -/
theorem first_subset (o : P.O) (y : T.Node) :
    π.D o ∪ T.lam y ∩ (π.target o).E 2 ⊆ π.D o ∪ T.lam y \ ((π.left o).H ∪ (π.left o).E) := fun c hc => by
  have := @Finset.disjoint_left.1 (π.right o).disjoint c
  have := @Finset.disjoint_left.1 ((π.target o).disjoint_E (show (1 : Fin 3) ≠ 2 by decide)) c
  simp only [left, right, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at *
  tauto

/-- The set M⁰ is disjoint from all cuts of the pads, which is why the new left factor is blind to it. -/
theorem marked_subset (o : P.O) (a : Fin 2) : Disjoint ((π.target o).marked (π.ta o) (π.org o) 0)
    ((π.target o).marked (π.ta o) (π.org o) 1 ∪ (π.target o).E a.succ) := Finset.disjoint_left.2 fun c hc => by
  have := @Finset.disjoint_left.1 ((π.target o).disjoint_plus_minus (π.ta o)) c
  have := @Finset.disjoint_left.1 ((π.target o).disjoint_plus_E (π.ta o) 0) c
  have := @Finset.disjoint_left.1 ((π.target o).disjoint_minus_E (π.ta o) 0) c
  have := @Finset.disjoint_left.1 ((π.target o).disjoint_minus_E (π.ta o) a.succ) c
  have := @Finset.disjoint_left.1 ((π.target o).disjoint_E (Fin.succ_ne_zero a)) c
  have := @(π.target o).g_subset 0 (π.org o) c
  simp only [Target.marked, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_union, Finset.mem_sdiff] at *
  tauto

variable [Fintype Cl]

omit [DecidableEq X] in
/-- The left aggregate of a class consists of the left posts of one origin and the foreign part. -/
theorem total_inl (po : π.board.Posts) (o : P.O) : π.board.total po (.inl (π.cls o)) =
    ∑ i, po o (.inl i) + π.board.foreign po o (.inl (π.cls o)) := by
  rw [Board.total_eq po o, Finset.sum_filter]
  exact congrArg (· + _) ((Fintype.sum_sum_type _).trans (by simp [board]))

omit [DecidableEq X] in
/-- The right aggregate of a class consists of the right posts of one origin and the foreign part. -/
theorem total_inr (po : π.board.Posts) (o : P.O) : π.board.total po (.inr (π.cls o)) =
    ∑ j, po o (.inr j) + π.board.foreign po o (.inr (π.cls o)) := by
  rw [Board.total_eq po o, Finset.sum_filter]
  exact congrArg (· + _) ((Fintype.sum_sum_type _).trans (by simp [board]))

/-- The copy has as many posts as there are components. -/
theorem card_posts : Fintype.card (Σ o, π.copy.Post o) = Fintype.card P.A + Fintype.card P.B := by
  simp only [Fintype.card_sigma, Fintype.card_sum, Finset.sum_add_distrib]
  rw [← Fintype.card_sigma, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv P.orgA),
    Fintype.card_congr (Equiv.sigmaFiberEquiv P.orgB)]

variable [Fintype X]

/-- **Lemma 21.10.** Pads realize the copy of a plan. If an origin has at most `N` components on each side, then it uses
at most 2N pads. -/
theorem holds {idx size s N : ℕ} {ε : ℝ} (pad : T.Holds idx size s ε)
    (hA : ∀ o, Fintype.card {i // P.orgA i = o} ≤ N) (hB : ∀ o, Fintype.card {j // P.orgB j = o} ≤ N) :
    π.copy.Holds s (2 * N * ε) := by
  -- Take merged pads for the left and for the right components of each origin (Lemma 21.7).
  have u (o) := ((π.left o).nonempty_maps pad (hA o)).some
  have v (o) := ((π.right o).nonempty_maps pad (hB o)).some
  have z_mem (o k) : ∑ i, (u o).z k i ∈ P.leftSpace o :=
    sum_mem fun i _ => Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem i.2 ((u o).z_mem k i))
  -- Apart from `D`, the window of the new left factor avoids the cuts of both families of pads.
  have out (o : P.O) (a : Fin 2) (y y') :
      pairWin T (π.D o) ((π.target o).marked (π.ta o) (π.org o)) (y, y') 0 ⊆
        π.D o ∪ (T.lam y ∩ T.lam y') \ ((π.target o).marked (π.ta o) (π.org o) 1 ∪ (π.target o).E a.succ) :=
    Finset.union_subset_union_right (Finset.subset_sdiff.2 ⟨Finset.inter_subset_left,
      (π.marked_subset o a).mono_left Finset.inter_subset_right⟩)
  refine ⟨{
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
    hides o := ?_ }⟩
  -- The new factors p₁p₂ and q₁q₂ are blind to their windows.
  · fin_cases a
    · exact Bl.mul (Bl.mono ((u o).p_mem _ _) ((out o 0 y y').trans (Finset.union_subset_union_right
        (Finset.sdiff_subset_sdiff Finset.inter_subset_left subset_rfl)))) (Bl.mono ((v o).p_mem _ _)
        ((out o 1 y y').trans
        (Finset.union_subset_union_right (Finset.sdiff_subset_sdiff Finset.inter_subset_right subset_rfl))))
    · exact Bl.mul (Bl.mono ((u o).q_mem _ _) (Finset.union_subset_union_right
        (Finset.inter_subset_inter_right Finset.inter_subset_left))) (Bl.mono ((v o).q_mem _ _)
        (Finset.union_subset_union_right (Finset.inter_subset_inter_right Finset.inter_subset_right)))
  -- The remainder is Φ₀b + r₁z₂ + Φ₁z₁ + p₁r₂q₁, where Φ₀, Φ₁ are the foreign parts of the two aggregates and r₁, r₂
  -- are the remainders of the merged pads. Each summand lies in its space.
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Board.Valid.foreign_mem hpo _ _)) hb
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_right ((u o).free_mem _))
      (sum_mem fun j _ => Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem j.2 ((v o).z_mem _ j)))
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Board.Valid.foreign_mem hpo _ _)) (z_mem o _)
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mul_mem_mul
      (sum_mem fun y _ => Submodule.mem_iSup_of_mem y (Bl.mono ((u o).p_mem _ y) (π.first_subset o y)))
      ((v o).free_mem _))) (P.iSup_fiber_left o ▸ (u o).sum_q_mem _)
  -- The cofactors b and z₁ lie in their spaces, and are affine in b.
  · rintro (c | c) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [hb, zero_mem _, z_mem o _, zero_mem _]
  · rintro (c | c) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [.id, .const _, .const _, .const _]
  -- The two aggregates are z₁ + a + Φ₀ and z₂ + b + Φ₁. With z = r + pq for both pads, the identity is a computation in
  -- characteristic 2.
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
  -- The left and the right pads are independent.
  · exact (indist_unifIn_sum (V := fun i => Bl (π.board.win o i)) (u o).hides fun _ => (v o).hides).mono le_rfl
      (by ring_nf; rfl)

end Plan

end Pke.IndependentFactors
