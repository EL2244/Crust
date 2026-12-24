import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RealizationOfSharing
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderLiteralsAndGrids

/-! # The windows of the sharing at the inputs

Lemmas 26.60(a),(b) and 26.59(d). At the inputs, the product that the normal form gives for each bin is shared into two
sides. Its factors lie on the windows that the sharing expects. In return, the windows of the sharing contain the
carrier of the bin (`share_carried`) and are large (`share_covered`), and its symbols form regular multidegrees. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- Different root classes are incomparable. -/
theorem _root_.Pke.IndependentFactors.antichain_of_nodup {Rc Ty : Type} {t : Multiset (NodeClass Rc Ty)}
    (nodup : t.Nodup) (root : ∀ c ∈ t, c.2 = []) : Antichain t :=
  Multiset.Nodup.pairwise (fun c hc c' hc' ne r => ne (Prod.ext r.1 ((root c hc).trans (root c' hc').symm))) nodup

/-- A right term of the normal form consists of nodes and literals from the pools of the renamings. -/
theorem _root_.Pke.IndependentFactors.CutLaw.Norming.own_of_mem_rightTerm {Nd X Src Ty Cmp Pos Dbt Tg : Type}
    {C : Codes} [Fintype X] [DecidableEq X] {σ : System Nd C X} {L : CutLaw σ Src Ty Cmp} {Cell : Pos → Type} {m : ℕ}
    {R : ∀ j, L.Renaming (Cell j) m} [Fintype Pos] {ν : CutLaw.Norming R Dbt Tg} {τ g l} (h : l ∈ ν.rightTerm τ g) :
    (∃ n, l = .node n) ∨ ∃ j, (R j).Own l := by
  obtain ⟨j, -, h⟩ := mem_biUnion.1 h
  revert h
  cases τ.1 j with
  | none => exact fun h => absurd h (notMem_empty l)
  | some ty =>
    exact fun h => (mem_insert.1 h).elim (fun e => .inr ⟨j, _, .inr (by rw [e]; rfl)⟩)
      fun h => ((L.coreTerm_fresh_own ..).mem l h).imp_right fun e => ⟨j, _, .inl e⟩

namespace Engine
variable {S : Engine}

/-- The pools of different holders of a batch do not conflict. -/
theorem apart_of_batchHolder {u : S.Us} {o o'} (h : S.BatchHolder u.1 o) (h' : S.BatchHolder u.1 o') (ne : o ≠ o') :
    Apart (S.InPool o) (S.InPool o') :=
  S.good.painted.apart ne (by simp [col_of_batchHolder h]) (by simp [col_of_batchHolder h'])

variable (u : S.In) (ty : S.Ty)

theorem batchHolder_nrm : S.BatchHolder u.1.1 (.cls (.nrm .inp u.1.1.pass, [])) := .inl (.inl (by rw [u.2]))

theorem batchHolder_sh : S.BatchHolder u.1.1 (.sh u.1.1.pass) := .inr (.inr ⟨u.2, .inl rfl⟩)

theorem batchHolder_stair : S.BatchHolder u.1.1 (.stair u.1.1.pass) := .inr (.inr ⟨u.2, .inr (.inl rfl)⟩)

theorem batchHolder_cp : S.BatchHolder u.1.1 (.cls (.cp u.1.1.pass, [])) := .inr (.inr ⟨u.2, .inr (.inr rfl)⟩)

/-- The literals of the renamings are left literals. -/
theorem isLeftLiteral_of_ren {j l} (h : (S.ren u.1 j).Own l) : S.IsLeftLiteral u.1.1.pass ty l := by
  obtain ⟨o, owner, ne, e⟩ := normHolder_of_ren j h
  obtain ⟨colour, early⟩ := currentLit_of_batchHolder (.inl owner) e
  have miss {o'} (h' : S.BatchHolder u.1.1 o') (ne : o ≠ o') : ¬S.SharesSource o' l :=
    not_sharesSource ne (by simp [col_of_batchHolder (.inl owner)]) (by simp [col_of_batchHolder h']) e
  simp only [u.2] at ne colour early
  refine .inr ⟨colour, miss (batchHolder_nrm u) ne, miss (batchHolder_sh u) ?_,
    miss (batchHolder_stair u) ?_, early⟩ <;> rintro rfl <;> simp [Ledger.NormHolder] at owner

/-- A left term of the normal form is a short term of left literals. -/
theorem fresh_leftTerm (h) : Fresh (S.IsLeftLiteral u.1.1.pass ty) S.p.nC ((S.normSets u.1).leftTerm ty h) := by
  have fresh :=
    ((S.normSets_good u.1).leftTerm_union_fresh (fun j => (S.ren u.1 j).distinct) ty h h.2.2).subset subset_union_left
  have length := u.1.2.length_le S.good.graded
  have core := S.good.graded.core
  refine ⟨fresh.noClash, fresh.card_le.trans ?_, fun l hl => (mem_union.1 hl).elim (fun hl => ?_) fun hl => ?_⟩
  · rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (by omega)).trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans core))
  · exact ((S.law.coreTerm_fresh ..).mem l hl).imp_right fun e =>
      .inl (e.trans (congrArg (fun h => S.law.cell (S.src (.nrm h u.1.1.pass, [])) ty) u.2))
  · exact (CutLaw.Norming.own_of_mem_rightTerm hl).imp_right fun ⟨_, e⟩ => isLeftLiteral_of_ren u ty e

/-- **Lemma 26.60(a).** The left factor of the normal form lies on the left windows of the sharing. Its multidegrees
become regular when the class of the right factor is added. -/
theorem left_mem_shLeft (y : S.Tgs u.1) : (S.norm u.1).left y ty ∈
    ⨆ K, S.F.symbols.Mon (S.shLeft u.1.1 ty y.1 K) univ
      {t | S.RegularDegree u.1.1 (t + (S.norm u.1).binRightDegree ty)} := by
  refine Symbols.span_le ?_ ((S.norm u.1).left_mem y ty)
  rintro _ _ _ ⟨h, rfl, rfl, rfl⟩
  have fresh := fresh_leftTerm u ty h
  refine le_iSup_of_le ⟨_, fresh.card_le⟩ (Symbols.Mon_mono (ite_eq_left fresh).le (by grind) ?_)
  exact Set.singleton_subset_iff.2 (regularDegree_of_small ((S.norm u.1).small_left_add_right ty h.1))

/-- The right factor lies on the right windows of the sharing. -/
theorem right_mem_shRight (y : S.Tgs u.1) : (S.norm u.1).right y ty ∈
    ⨆ n, S.F.symbols.Mon (S.shRight u.1.1 ty y.1 n) univ {(S.norm u.1).binRightDegree ty} := by
  refine Symbols.span_le ?_ ((S.norm u.1).right_mem y ty)
  rintro _ _ _ ⟨n, rfl, rfl, rfl⟩
  exact le_iSup_of_le n le_rfl

/-- Lemma 26.60(b): the windows of the sharing for a bin contain the carrier of that bin. -/
theorem share_carried : (S.share u.1 ty).Carried fun y => S.A.cset y.1.1 := by
  refine Stair.carried_share _ _ _ _ _ _ _ (fun y K => ?_) fun _ _ => subset_union_left
  unfold Ledger.shLeft
  split_ifs
  exacts [subset_union_left, subset_univ _]

/-- The windows of the sharing are large, by Theorem 23.35. The setting is well colored and its names are injective, so
that theorem applies. -/
theorem share_covered : (S.share u.1 ty).Covered ((S.stair u.1.1.pass).outKind S.ht)
    (Inside S.σ ((S.stair u.1.1.pass).Own S.ht) 20) (S.Last u.1.1) := by
  have last : S.Last u.1.1 = Inside S.σ (· = (S.stair u.1.1.pass).step 0) 9 univ := by
    funext W
    simp only [Ledger.Last, u.2, true_and]
  have pass := u.1.2.pass
  rw [last]
  exact Stair.covered_share _ _ _ _ _ _ _ (S.good.painted.top _ pass) (S.good.painted.distinct _ pass)
    (S.good.painted.cells _ pass)
    (fun x x' e => Subtype.val_injective.prodMap Function.injective_id (S.good.named.top _ u.1.2 x.1.2 x'.1.2 e))
    fun x x' e => Subtype.val_injective.prodMap Function.injective_id (S.good.named.out _ u.1.2 x.1.2 x'.1.2 e)

/-- The roots that stand for the symbols of the sharing have their windows and classes. -/
theorem share_stands (y : S.Tgs u.1) :
    S.F.symbols.Stands ((S.share u.1 ty).sym y) fun i => S.sym (.shr u.1.1 ty y.1 i, []) := by
  intro i
  have root : S.IsRoot (.shr u.1.1 ty y.1 i) := Ledger.IsBase.isRoot ⟨u.1.2, u.2, y.2⟩
  have cl : ((S.share u.1 ty).sym y).cl i = S.F.cl (⟨_, root⟩, []) := Stair.share_cl ..
  simp only [cl, Ledger.sym, dite_eq_left root]
  exact Symbols.Mon_mono subset_union_left (by simp) subset_rfl (S.F.symbols.X_mem_Mon (⟨_, root⟩, []))

/-- Lemma 26.60(b): the roots under which the shares of one bin and bit are posted are alike, so they can be opened
together at the cut of the noise product. -/
theorem alike_cp (e : F2) (y : S.Tgs u.1) :
    S.F.Alike (S.cpSet u e) (S.cpNode u y) (.cp u.1.1.pass, []) (S.productCut u.1.1 y.1) (S.A.cset y.1.1) where
  cl _ _ := rfl
  cut _ _ := rfl
  subset x _ := ((share_carried u x.1).fst y x.2.1 x.2.2).trans subset_union_left
  name x _ x' _ e := by
    have := S.good.named.node ((S.isRoot_cp u x.1 y x.2.1 x.2.2).isNamed_nil nofun)
      ((S.isRoot_cp u x'.1 y x'.2.1 x'.2.2).isNamed_nil nofun) e
    simpa [Prod.ext_iff] using this

/-- The symbols of the sharing have root classes that are created in this pass. -/
theorem exists_of_mem_cls {c} (hc : c ∈ (S.share u.1 ty).cls) : ∃ r, r.1 ≤ S.ht + 1 ∧ c = (.shr u.1.1.pass r, []) :=
  let ⟨r, hr, e⟩ := Stair.share_cls _ _ _ _ _ _ _ hc
  ⟨r, hr, e.symm⟩

/-- So a multidegree without repetitions in these classes is an antichain. -/
theorem antichain_of_distinct {t d} (ht : t ∈ Distinct₁ (S.share u.1 ty).cls d) : Antichain t :=
  antichain_of_nodup ht.2.1 fun c hc => by
    obtain ⟨r, -, rfl⟩ := exists_of_mem_cls u ty (ht.2.2.2 c hc)
    rfl

theorem nextCl_of_mem_cls {c} (hc : c ∈ (S.share u.1 ty).cls) : S.NextCl u.1.1 c := by
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_cls u ty hc
  exact nextCl_shr u.2 hr

/-- **Lemma 26.59(d).** One, two or three different classes of the sharing form a regular multidegree. -/
theorem regularDegree_of_distinct {t} (ht : t ∈ Distinct₁ (S.share u.1 ty).cls 3) : S.RegularDegree u.1.1 t where
  ne_zero := ht.1
  antichain := antichain_of_distinct u ty ht
  card_le := by
    have := S.good.graded.sN_succ u.1.1.pass
    have := ht.2.2.1
    omega
  next c hc := nextCl_of_mem_cls u ty (ht.2.2.2 c hc)

/-- So do one or two of them together with the class of the normal form's right factor. -/
theorem regularDegree_distinct_add_right {t} (ht : t ∈ Distinct₁ (S.share u.1 ty).cls 2) :
    S.RegularDegree u.1.1 (t + (S.norm u.1).binRightDegree ty) where
  ne_zero e := ht.1 (add_eq_zero.1 e).1
  antichain := antichain_add.2 ⟨antichain_of_distinct u ty ht, antichain_singleton _, fun c hc c' hc' r => by
    obtain ⟨_, -, rfl⟩ := exists_of_mem_cls u ty (ht.2.2.2 c hc)
    obtain rfl := Multiset.mem_singleton.1 hc'
    exact nomatch r.1⟩
  card_le := by
    have := S.good.graded.sN_succ u.1.1.pass
    have := ht.2.2.1
    rw [Multiset.card_add, Forest.Norm.binRightDegree, Multiset.card_singleton]
    omega
  next c hc := (Multiset.mem_add.1 hc).elim (fun hc => nextCl_of_mem_cls u ty (ht.2.2.2 c hc))
    fun hc => Multiset.mem_singleton.1 hc ▸ nextCl_child_nrm _

end Engine

/-- The second factor of a share is a table. It is blind to the carrier of its bin, a short term of the sharing and a
base-large set. -/
theorem Print.snd_mem {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey) (u : S.In) (ty) (o) :
    (C (μ.snd κ u ty o) : S.P) ∈ S.F.symbols.span fun W G t => ∃ θ, Fresh ((S.stair u.1.1.pass).Own S.ht) 20 θ ∧
      W = S.A.cset o.1.1.1 ∪ S.σ.meet θ ∧ S.Last u.1.1 G ∧ t = 0 := by
  obtain ⟨⟨θ, hθ, sub⟩, last⟩ := (Engine.share_covered u ty).snd o.1 o.2
  have carrier := (Engine.share_carried u ty).snd o.1 o.2
  exact Symbols.Mon_le_span_of ⟨θ, hθ, rfl, last, rfl⟩ (Symbols.C_mem_Mon (Bl.mono ((μ.maps u ty).snd_mem o.1 _ o.2)
    (union_subset (union_subset carrier ((univ_inter _).ge.trans sub)) subset_rfl)))

end Pke.IndependentFactors.Shift
