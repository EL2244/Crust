import ThreeXors.IndependentFactors.Shifts.Windows.InputSharingWindows

/-! # The remainders of the sharing

Lemma 26.60(c),(d) and the second half of Lemma 26.62. At the inputs, a pass leaves three further remainders: that of
the sharing, the cross terms between shares that are posted in one aggregate, and that of opening the roots of these
posts. All three are sums on preliminary triples (`inRest_preliminary`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable {S : Engine} {F G : Finset S.X}

theorem inPool_le_currentLit {u : S.Us} {o} (h : S.BatchHolder u.1 o) : S.InPool o ≤ S.CurrentLit u.1 :=
  fun _ => currentLit_of_batchHolder h

/-- Lemma 26.56 for a window that is large for some pool of current literals. -/
theorem remainderPair_of_inside {u : S.Us} (y y' : S.Tgs u) {own c} (h : Inside S.σ own c univ F)
    (le : own ≤ S.CurrentLit u.1) (hc : c ≤ S.p.nC + S.law.size + 21) (carrier : S.A.cset y.1.1 ∩ S.A.cset y'.1.1 ⊆ F)
    (last : S.Last u.1 G) : S.RemainderPair u.1 F G := by
  obtain ⟨θ, hθ, sub⟩ := h
  have := S.good.graded.core
  have := S.good.graded.wB_succ u.1.pass
  exact remainderPair_of_bins y.2 y'.2 (hθ.mono le le_rfl) (by omega)
    (union_subset carrier ((univ_inter _).ge.trans sub)) (last.mono subset_union_right)

/-- A core has room for a term of the generator and a term of the sharing. -/
theorem size_le_nC : S.law.size + 21 ≤ S.p.nC := by
  have := S.good.graded.core
  omega

variable (u : S.In) (ty : S.Ty)

/-- At the inputs, the normal form cuts along the name of the bin in the code of the sharing. -/
theorem normCut_eq (y) : S.normCut u.1.1 y = S.σ.coded true (S.shCode u.1.1.pass) (S.nm.tgt y) := ite_eq_left u.2

theorem shRight_eq (y n) : S.shRight u.1.1 ty y n =
    S.A.cset y.1 ∪ S.σ.meet (S.law.coreTerm (S.src (.nrm .inp u.1.1.pass, [])) ty n) ∩
      S.σ.coded true (S.shCode u.1.1.pass) (S.nm.tgt y) := by
  simp only [Ledger.shRight, normCut_eq, u.2]

/-- The cell of a type lies in the pool of the normal form's roots. -/
theorem inPool_nrm_cell :
    S.InPool (.cls (.nrm .inp u.1.1.pass, [])) (S.law.cell (S.src (.nrm .inp u.1.1.pass, [])) ty) :=
  .inl (S.law.own_cell ..)

/-- Left literals are current. -/
theorem isLeftLiteral_le_currentLit : S.IsLeftLiteral u.1.1.pass ty ≤ S.CurrentLit u.1.1 := by
  rintro l (rfl | ⟨colour, -, -, -, early⟩)
  · exact currentLit_of_batchHolder (batchHolder_nrm u) (inPool_nrm_cell u ty)
  · simp only [Ledger.CurrentLit, u.2]
    exact ⟨colour, early⟩

/-- A right window of the sharing contains a short term: a core of the generator, and a literal of the bin's name. -/
theorem inside_shRight (y n) : Inside S.σ (S.InPool (.cls (.nrm .inp u.1.1.pass, [])) ⊔ S.InPool (.sh u.1.1.pass))
    (S.law.size + 2) univ (S.shRight u.1.1 ty y n) := by
  rw [shRight_eq]
  exact (((S.law.coreTerm_fresh_own ..).mono (fun _ => .inl) le_rfl).inside.inter (inside_coded ..)
    (apart_of_batchHolder (batchHolder_nrm u) (batchHolder_sh u) nofun)).mono
    le_rfl le_rfl subset_rfl subset_union_right

/-- **Lemma 26.60(d).** A left and a right window of different bins give a remainder pair. They meet in the piece of the
two names. -/
theorem remainderPair_left_inter_right {y y' : S.Tgs u.1} (ne : y' ≠ y) (K n) (last : S.Last u.1.1 G) :
    S.RemainderPair u.1.1 (S.shLeft u.1.1 ty y'.1 K ∩ S.shRight u.1.1 ty y.1 n) G := by
  have size := size_le_nC (S := S)
  unfold Ledger.shLeft
  split_ifs with fresh
  swap
  -- Unless K consists of left literals, the left window is everything.
  · rw [univ_inter]
    exact remainderPair_of_inside y y (inside_shRight u ty y.1 n)
      (sup_le (inPool_le_currentLit (batchHolder_nrm u)) (inPool_le_currentLit (batchHolder_sh u))) (by omega)
      (inter_subset_left.trans subset_union_left) last
  -- Otherwise K, the core of the right window and the piece of the two names form a consistent term.
  have co := S.law.coreTerm_fresh (S.src (.nrm .inp u.1.1.pass, [])) ty n
  have term := fresh.union_of_not_clash (co.mono (fun _ => .inl) le_rfl) (fresh.not_clash co (by
    rintro l _ (rfl | h) rfl
    exacts [noClash_singleton _ _ (mem_singleton_self _) _ (mem_singleton_self _),
      apart_not_sharesSource _ _ h.2.1 (inPool_nrm_cell u ty)]))
  have apart : Apart (S.IsLeftLiteral u.1.1.pass ty) (S.InPool (.sh u.1.1.pass)) := by
    rintro l l' (rfl | h) e
    exacts [apart_of_batchHolder (batchHolder_nrm u) (batchHolder_sh u) nofun _ _ (inPool_nrm_cell u ty) e,
      apart_not_sharesSource _ _ h.2.2.1 e]
  -- This term lies in both windows, because the bins have different names.
  have names := (S.good.named.tgt _ u.1.2).ne y'.2 y.2 (Subtype.val_injective.ne ne)
  refine remainderPair_of_inside y' y
    ((term.inside.inter (inside_coded_inter false true _ names) apart).mono le_rfl le_rfl subset_rfl ?_)
    (sup_le (isLeftLiteral_le_currentLit u ty) (inPool_le_currentLit (batchHolder_sh u))) (by omega)
    (inter_subset_inter subset_union_left subset_union_left) last
  rw [shRight_eq, normCut_eq, System.compl_coded, System.meet_union, inter_inter_inter_comm]
  exact inter_subset_inter subset_union_right subset_union_right

/-- Lemma 26.60(c): so does a large window that contains the intersection of the carriers of two bins. -/
theorem remainderPair_of_large (y y' : S.Tgs u.1) (h : Inside S.σ ((S.stair u.1.1.pass).Own S.ht) 20 univ F)
    (carrier : S.A.cset y.1.1 ∩ S.A.cset y'.1.1 ⊆ F) (last : S.Last u.1.1 G) : S.RemainderPair u.1.1 F G :=
  remainderPair_of_inside y y' h (inPool_le_currentLit (batchHolder_stair u)) (by omega) carrier last

/-- It is enough that the window be large in a right window. -/
theorem remainderPair_of_large_in_right (y y' : S.Tgs u.1) {n}
    (h : Inside S.σ ((S.stair u.1.1.pass).Own S.ht) 20 (S.shRight u.1.1 ty y'.1 n) F)
    (carrier : S.A.cset y.1.1 ∩ S.A.cset y'.1.1 ⊆ F) (last : S.Last u.1.1 G) : S.RemainderPair u.1.1 F G := by
  have size := size_le_nC (S := S)
  refine remainderPair_of_inside y y' ((inside_shRight u ty y'.1 n).trans h ?_)
    (sup_le (sup_le (inPool_le_currentLit (batchHolder_nrm u)) (inPool_le_currentLit (batchHolder_sh u)))
      (inPool_le_currentLit (batchHolder_stair u))) (by omega) carrier last
  rintro l l' (e | e) e'
  exacts [apart_of_batchHolder (batchHolder_nrm u) (batchHolder_stair u) nofun l l' e e',
    apart_of_batchHolder (batchHolder_sh u) (batchHolder_stair u) nofun l l' e e']

/-- Opening a root of the post of a share gives regular multidegrees. -/
theorem regularDegree_of_opened_cp {t} (ht : t ∈ NodeClass.opened ((.cp u.1.1.pass, []) : S.Cl)) :
    S.RegularDegree u.1.1 t := by
  obtain ⟨ne, antichain, card, child⟩ := NodeClass.of_mem_opened ht
  have := S.good.graded.sN_succ u.1.1.pass
  refine ⟨ne, antichain, by omega, fun c hc => ?_⟩
  obtain ⟨ρ, rfl⟩ := child c hc
  simpa only [u.2, Setting.lastOpenedClass] using nextCl_child_open (u := u.1) ρ

end Engine

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey) (u : S.In)
open Engine

/-- The remainder of the sharing is a sum on preliminary triples. -/
theorem shRest_preliminary (ty y) : μ.shRest κ u ty y ∈ S.F.symbols.span (S.Preliminary u.1.1) := by
  have carried := share_carried u ty
  have covered := share_covered u ty
  refine Symbols.span_le_span (fun F G t h => ⟨F, G, ?_, subset_rfl, subset_rfl⟩) ((μ.maps u ty).rest_mem
    (share_stands u ty) (left_mem_shLeft u ty) (right_mem_shRight u ty) (κ u ty) y)
  -- The cases of (Remainder form). The first two have a left and a right window of different bins. In the other two,
  -- the window is large, or is large in a right window.
  cases h with
  | data ne ht ht' =>
    obtain rfl := ht'
    exact ⟨remainderPair_left_inter_right u ty ne _ _ (last_univ.mono (by simp)), .inl ht⟩
  | pad ne h ht ht' =>
    obtain rfl := ht'
    exact ⟨remainderPair_left_inter_right u ty ne _ _ ((covered.pad _ _ _ h).mono (by simp)),
      .inl (regularDegree_distinct_add_right u ty ht)⟩
  | right h ht ht' =>
    obtain rfl := ht'
    obtain ⟨short, last⟩ := covered.right _ _ _ _ _ h
    exact ⟨remainderPair_of_large_in_right u ty _ _ short (carried.right _ _ _ _ _ h) (last.mono (by simp)),
      .inl (regularDegree_distinct_add_right u ty ht)⟩
  | free h ht =>
    obtain ⟨short | ⟨_, short⟩, last⟩ := covered.free _ _ _ _ h
    exacts [⟨remainderPair_of_large u _ _ short (carried.free _ _ _ _ h) last,
        .inl (regularDegree_of_distinct u ty ht)⟩,
      ⟨remainderPair_of_large_in_right u ty _ _ short (carried.free _ _ _ _ h) last,
        .inl (regularDegree_of_distinct u ty ht)⟩]

/-- The first factor of a share, plus the opened roots of its post, lies on the windows of that factor and has regular
multidegrees. -/
theorem fst_add_rootsOpened_mem (ty o) : μ.fst κ u ty o + S.F.rootsOpened (S.cp u ty o) ∈ S.F.symbols.span fun F G t =>
    ∃ c, F = (S.share u.1 ty).fstF o.1 o.2 c ∧ G = (S.share u.1 ty).fstG o.1 o.2 c ∧ S.RegularDegree u.1.1 t := by
  refine add_mem (SetLike.le_def.1 (iSup_le fun c => Symbols.Mon_le_span fun t ht => ?_)
    ((μ.maps u ty).fst_mem (share_stands u ty o.1) (κ u ty o.1) o.2))
    (Symbols.span_le_span ?_ (S.F.rootsOpened_mem (S.cp u ty o)))
  · exact ⟨c, rfl, rfl, regularDegree_of_distinct u ty (Distinct₁.mono subset_rfl (by omega) ht)⟩
  · rintro _ _ t ⟨c, rfl, rfl, ht⟩
    exact ⟨_, _, ⟨c, rfl, rfl, regularDegree_of_opened_cp u ht⟩, subset_rfl, by grind⟩

/-- The second factor of a share, times the posts of the other shares in its aggregate, is a sum on preliminary
triples. -/
theorem foreign_shares_preliminary (ty o) :
    Post.foreign (S.cpGroup u) (μ.fst κ u ty + fun o => S.F.rootsOpened (S.cp u ty o)) o * C (μ.snd κ u ty o) ∈
      S.F.symbols.span (S.Preliminary u.1.1) := by
  have carried := share_carried u ty
  refine Post.foreign_mul_mem (μ.fst_add_rootsOpened_mem κ u ty)
    (Symbols.Mon_le_span_of (p := fun F G t => F = (S.share u.1 ty).snd o.1 o.2 ∧ G = ∅ ∧ t = 0) ⟨rfl, rfl, rfl⟩
      (Symbols.C_mem_Mon (Bl.mono ((μ.maps u ty).snd_mem o.1 _ o.2) (union_empty _).le))) ?_
  rintro o' ne group _ _ t _ _ _ ⟨c, rfl, rfl, ht⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨short, last⟩ := (share_covered u ty).cross o.1 o.2 o'.1 o'.2 c ne (congrArg Prod.fst group)
  exact ⟨_, _, ⟨remainderPair_of_large u o'.1 o.1 short (inter_subset_inter (carried.fst ..) (carried.snd ..)) last,
    .inl (by rwa [add_zero])⟩, subset_rfl, by grind⟩

/-- So is the remainder from opening the roots of the posts for one bin and bit. -/
theorem openRest_preliminary (e y) : S.F.openRest (S.cpSet u e) (S.cpNode u y) (fun x => C (μ.snd κ u x.1 (y, x.2.1))) ∈
    S.F.symbols.span (S.Preliminary u.1.1) := by
  have size := size_le_nC (S := S)
  refine Symbols.span_le_span ?_ ((alike_cp u e y).rest_mem fun x _ => μ.snd_mem κ u x.1 (y, x.2.1))
  rintro _ _ _ ⟨-, -, _, G, _, x, t, ht, ⟨θ, hθ, rfl, last, rfl⟩, hx, rfl, rfl, rfl⟩
  have inside := hθ.inside (σ := S.σ) |>.inter (hx.mono (fun _ => .inl) le_rfl).inside
    (apart_of_batchHolder (batchHolder_stair u) (batchHolder_cp u) nofun)
  refine ⟨_, _, ⟨remainderPair_of_inside y y (inside.mono le_rfl le_rfl subset_rfl ?_)
    (sup_le (inPool_le_currentLit (batchHolder_stair u)) (inPool_le_currentLit (batchHolder_cp u))) (by omega) ?_
    (last.mono subset_union_right), .inl (by rw [zero_add]; exact regularDegree_of_opened_cp u ht)⟩,
    subset_rfl, subset_rfl⟩
  exacts [inter_subset_inter subset_union_right subset_union_right,
    inter_subset_inter subset_union_left subset_union_left]

/-- **Lemma 26.62 at the inputs.** Together, the three remainders of a bin are a sum on preliminary triples. -/
theorem inRest_preliminary (y) : μ.inRest κ u y ∈ S.F.symbols.span (S.Preliminary u.1.1) :=
  add_mem (sum_mem fun ty _ =>
      add_mem (μ.shRest_preliminary κ u ty y) (sum_mem fun j _ => μ.foreign_shares_preliminary κ u ty (y, j)))
    (sum_mem fun e _ => μ.openRest_preliminary κ u e y)

end Print

end Pke.IndependentFactors.Shift
