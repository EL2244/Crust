import ThreeXors.IndependentFactors.Shifts.Windows.InputSharingWindows

/-! # The windows of the posted factors

Lemma 26.61. In the last step of a pass, both factors of each product are posted under the roots that will be planted.
For this they must lie on the windows of those roots, the key windows (`posted_left_mem`, `posted_right_mem`). At the
gates the factors come from the normal form, and at the inputs from the opening that follows the sharing. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- Away from the inputs, the roots of the normal form are the last to be opened. -/
theorem Setting.lastOpenedClass_of_ne {T : Setting} {h : Fam T.R} (ne : h ≠ .inp) (i : ℕ) :
    T.lastOpenedClass h i = .nrm h i := by
  cases h <;> first | rfl | exact (ne rfl).elim

/-- A node has no source, so it is not late. -/
theorem Setting.Painted.not_late_node {T : Setting} (P : T.Painted) (h ν) : ¬T.Late h (.node ν) := by
  rintro ⟨o, col, -, l, e, eq⟩
  obtain ⟨a, col⟩ := Option.ne_none_iff_exists'.1 col
  have := P.colour o a l col e
  rw [Palette.litColor, ← eq] at this
  exact nomatch this

namespace Engine
variable (S : Engine) (u : S.Us)

/-- The planted roots of a bin lie on its key windows. -/
theorem keys_mem (ty e a y) : S.keys u ty e a y ∈ S.F.symbols.span fun W G t =>
    S.KeyWin u.1 ty a y.1 W ∧ G = univ ∧ t = {S.plantedClass u.1 a} := by
  refine sum_mem fun K _ => ?_
  unfold Ledger.sym
  split_ifs with h
  · exact Symbols.Mon_le_span_of ⟨⟨K.1, K.2, S.F.win_root ⟨_, h⟩⟩, rfl, rfl⟩ (Symbols.X_mem_Mon (S := S.F.symbols) _)
  · exact zero_mem _

variable {S u} {ty : S.Ty} {K : S.LitSet} {y : Tg S.toSetting}

/-- A core of current literals is a key core. -/
private theorem isKey_of_fresh {a} (core : S.w.IsCore S.me (S.plane u.1 ty) a K) {c}
    (new : Fresh (S.CurrentLit u.1) c K) : S.IsKey (S.plane u.1 ty) a K :=
  ⟨core, fun zero l hl => (new.mem l hl).elim (fun ⟨_, e⟩ => e ▸ S.good.painted.not_late_node _ _) (·.2 zero)⟩

/-- A core of the generator, which consists of the cell of a type and a few nodes, is a key core of side 1. -/
private theorem isKey_co (m) :
    S.IsKey (S.plane u.1 ty) true (S.law.coreTerm (S.src (S.lastOpenedClass u.1.chain u.1.pass, [])) ty m) :=
  isKey_of_fresh ((S.law.coreTerm_fresh ..).mono (fun _ e => .inl (e.trans (S.good.named.cell _ _ u.2).symm))
      (S.good.graded.core.trans' (by omega)))
    ((S.law.coreTerm_fresh_own ..).mono
      (fun _ e => currentLit_of_batchHolder batchHolder_lastOpenedClass (.inl e)) le_rfl)

/-- A short term from the holders of the batch is a key core of side 0, if it contains the cell of the type and avoids
the code of the noise products. -/
private theorem isKey_left
    (h : Fresh (fun l => ∃ o, S.BatchHolder u.1 o ∧ o ≠ .pl u.1.chain u.1.pass ∧ S.InPool o l) S.p.nC K)
    (cell : S.law.cell (S.src (S.lastOpenedClass u.1.chain u.1.pass, [])) ty ∈ K) :
    S.IsKey (S.plane u.1 ty) false K := by
  refine isKey_of_fresh ⟨h.noClash, h.card_le, fun l hl => (h.mem l hl).imp_right fun ⟨o, own, ne, e⟩ =>
    .inr ⟨rfl, (currentLit_of_batchHolder own e).1, fun code => ?_, ?_⟩⟩
    (h.mono (fun _ ⟨_, own, _, e⟩ => currentLit_of_batchHolder own e) le_rfl)
  · exact not_sharesSource ne (by simp [col_of_batchHolder own])
      (by simp [col_of_batchHolder (u := u) (.inr (.inl rfl))]) e ⟨l, code, rfl⟩
  · exact S.good.named.cell _ _ u.2 ▸ h.noClash l hl _ cell

/-- A key window is the carrier of the bin, together with one side of the noise product's cut inside the core. -/
private theorem keyWindow_eq (a : Bool) : S.A.untaggedWindow ⟨S.name u.1 ty y, a, K, .empty⟩ =
    S.A.cset y.1 ∪ S.σ.meet K ∩ (bif a then S.productCut u.1 y else (S.productCut u.1 y)ᶜ) := by
  rw [Ledger.productCut, System.compl_coded, S.A.enc₂_congr (S.name u.1 S.nm.ty₀ y) (S.name u.1 ty y) rfl rfl]
  cases a <;> rfl

/-- The windows of the right factors of the last opening are key windows. -/
private theorem keyWin_right (m) : S.KeyWin u.1 ty true y (S.A.cset y.1 ∪
    S.σ.meet (S.law.coreTerm (S.src (S.lastOpenedClass u.1.chain u.1.pass, [])) ty m) ∩ S.productCut u.1 y) :=
  ⟨_, isKey_co m, (keyWindow_eq true).symm⟩

/-- Away from the inputs, the normal form cuts along the halves of the noise product. -/
private theorem normCut_of_ne (ne : u.1.chain ≠ .inp) : S.normCut u.1 y = S.productCut u.1 y := ite_eq_right ne

/-- At the gates, the left factor of the normal form lies on key windows. -/
private theorem normLeft_mem_keyWin (ne : u.1.chain ≠ .inp) (ty y) :
    (S.norm u).left y ty ∈ S.F.symbols.span fun W G t =>
      S.KeyWin u.1 ty false y.1 W ∧ S.Last u.1 G ∧ S.RegularDegree u.1 (t + {S.rightFactorClass u.1 ty}) := by
  refine Symbols.span_le_span ?_ ((S.norm u).left_mem y ty)
  rintro _ _ _ ⟨h, rfl, rfl, rfl⟩
  have fresh :=
    ((S.normSets_good u).leftTerm_union_fresh (fun j => (S.ren u j).distinct) ty h h.2.2).subset subset_union_left
  -- A left term is a key core: it comes from the normal-form holders, is short, and contains the cell.
  refine ⟨_, univ, ⟨⟨(S.normSets u).leftTerm ty h, isKey_left (fresh.mono (fun _ e => ?_) ?_) ?_, ?_⟩, last_univ, ?_⟩,
    subset_rfl, subset_rfl⟩
  · obtain ⟨o, own, e⟩ := normHolder_of_own e
    exact ⟨o, .inl own, by grind [Ledger.NormHolder], e⟩
  · have := Nat.mul_le_mul_right (S.law.size + 2) (Nat.add_le_add_right (u.2.length_le S.good.graded) 2)
    have := S.good.graded.core
    rw [Fintype.card_fin]
    omega
  · rw [Setting.lastOpenedClass_of_ne ne]
    exact mem_union_left _ (mem_insert_self ..)
  -- Its window is the key window of that core, and its multidegree is regular by Lemma 26.59(b).
  · rw [keyWindow_eq, Bool.cond_false, ← normCut_of_ne ne]
    rfl
  · rw [Ledger.rightFactorClass, Setting.lastOpenedClass_of_ne ne]
    exact regularDegree_of_small ((S.norm u).small_left_add_right ty h.1)

/-- So does the right factor. -/
private theorem normRight_mem_keyWin (ne : u.1.chain ≠ .inp) (ty y) :
    (S.norm u).right y ty ∈ S.F.symbols.span fun W G t =>
      S.KeyWin u.1 ty true y.1 W ∧ G = univ ∧ t = {S.rightFactorClass u.1 ty} := by
  refine Symbols.span_le_span ?_ ((S.norm u).right_mem y ty)
  rintro _ _ _ ⟨m, rfl, rfl, rfl⟩
  have win := keyWin_right (u := u) (ty := ty) (y := y.1) m
  rw [Setting.lastOpenedClass_of_ne ne, ← normCut_of_ne ne] at win
  exact ⟨_, _, ⟨win, rfl, by rw [Ledger.rightFactorClass, Setting.lastOpenedClass_of_ne ne]; rfl⟩,
    subset_rfl, subset_rfl⟩

/-- The two factors of a product of the last opening have a regular multidegree. -/
private theorem regularDegree_last_opening (ty) : S.RegularDegree u.1
    ({NodeClass.child (S.lastOpenedClass u.1.chain u.1.pass, []) (some (ty, 0))} + {S.rightFactorClass u.1 ty}) :=
  let ⟨ne, anti, card, child⟩ :=
    NodeClass.of_mem_opened (c := (S.lastOpenedClass u.1.chain u.1.pass, [])) (.inr ⟨ty, rfl⟩)
  ⟨ne, anti, card.trans (by have := S.good.graded.sN_succ u.1.pass; omega),
    fun c hc => let ⟨ρ, e⟩ := child c hc; e ▸ nextCl_child_open ρ⟩

/-- At the inputs, the left factor lies on key windows, whose cores unite a term of the sharing with a core of the
generator. This holds for any second factors `b` of the shares that are blind to their windows. -/
theorem inOut_left_mem_keyWin {b : S.Snd} (hb : ∀ u ty o, b u ty o ∈ Bl ((S.share u.1 ty).snd o.1 o.2))
    (u : S.In) (ty e y) :
    inOut b u ty e false y ∈ S.F.symbols.span fun W G t =>
      S.KeyWin u.1.1 ty false y.1 W ∧ S.Last u.1.1 G ∧ S.RegularDegree u.1.1 (t + {S.rightFactorClass u.1.1 ty}) := by
  have cls : S.lastOpenedClass u.1.1.chain u.1.1.pass = .cp u.1.1.pass := by rw [u.2]; rfl
  have stair : S.BatchHolder u.1.1 (.stair u.1.1.pass) := .inr (.inr ⟨u.2, .inr (.inl rfl)⟩)
  have cp : S.BatchHolder u.1.1 (.cls (.cp u.1.1.pass, [])) := .inr (.inr ⟨u.2, .inr (.inr rfl)⟩)
  -- Each monomial is the second factor of a share times a left child of a root of its post.
  refine Symbols.span_le_span ?_ ((alike_cp u e y).left_mem
    (p := fun x W G t => W = (S.share u.1 x.1).snd y x.2.1 ∧ G = ∅ ∧ t = 0) (fun x _ =>
      Symbols.Mon_le_span_of ⟨rfl, rfl, rfl⟩ (Symbols.C_mem_Mon (Bl.mono (hb u x.1 (y, x.2.1)) (union_empty _).le))) ty)
  rintro _ _ _ ⟨x, -, _, _, _, m, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  -- The window of the second factor is base-large, and contains the carrier and a short term θ of the sharing.
  obtain ⟨⟨θ, hθ, short⟩, last⟩ := (share_covered u x.1).snd y x.2.1
  have carried := (share_carried u x.1).snd y x.2.1
  -- Together with the core of the child, θ forms a key core, whose key window lies in that of the monomial.
  have fresh := hθ.union (S.law.coreTerm_fresh_own (S.src (.cp u.1.1.pass, [])) ty m)
    ((S.good.painted.apart (o := .stair _) (o' := .cls _) nofun (by simp [col_of_batchHolder stair])
      (by simp [col_of_batchHolder cp])).mono le_rfl fun _ => .inl)
  refine ⟨_, _, ⟨⟨_, isKey_left (fresh.mono ?_ (S.good.graded.core.trans' (by omega))) ?_, rfl⟩, last, ?_⟩, ?_, ?_⟩
  · rintro l (e | e)
    exacts [⟨_, stair, nofun, e⟩, ⟨_, cp, nofun, .inl e⟩]
  · exact cls ▸ mem_union_right _ (mem_insert_self ..)
  · rw [zero_add, ← cls]
    exact regularDegree_last_opening ty
  all_goals
    rw [keyWindow_eq, System.meet_union, Bool.cond_false, show S.F.src = S.src from rfl]
    grind

/-- So does the right factor at the inputs. -/
theorem inOut_right_mem_keyWin (b : S.Snd) (u : S.In) (ty e y) : inOut b u ty e true y ∈ S.F.symbols.span fun W G t =>
    S.KeyWin u.1.1 ty true y.1 W ∧ G = univ ∧ t = {S.rightFactorClass u.1.1 ty} := by
  have cls : S.lastOpenedClass u.1.1.chain u.1.1.pass = .cp u.1.1.pass := by rw [u.2]; rfl
  refine Symbols.span_le_span ?_ ((alike_cp u e y).right_mem ty)
  rintro _ _ _ ⟨m, rfl, rfl, rfl⟩
  exact ⟨_, _, ⟨cls ▸ keyWin_right m, rfl, by rw [Ledger.rightFactorClass, cls]⟩, subset_rfl, subset_rfl⟩

end Engine

namespace Print
open Engine
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey) (u : S.Us)

/-- **Lemma 26.61, side 0.** The posted left factor lies on key windows, and its coefficients are blind to a base-large
set. Its multidegrees become regular when the class of the right factor is added. -/
theorem posted_left_mem (ty e y) : μ.out κ u ty e false y ∈ S.F.symbols.span fun W G t =>
    S.KeyWin u.1 ty false y.1 W ∧ S.Last u.1 G ∧ S.RegularDegree u.1 (t + {S.rightFactorClass u.1 ty}) := by
  unfold out
  split_ifs with h
  exacts [inOut_left_mem_keyWin (fun u ty _ => (μ.maps u ty).snd_mem _ _ _) ⟨u, h⟩ ty e y,
    normLeft_mem_keyWin h ty y, zero_mem _]

/-- **Lemma 26.61, side 1.** The posted right factor is a sum of vertices of one class, on key windows. -/
theorem posted_right_mem (ty e y) : μ.out κ u ty e true y ∈ S.F.symbols.span fun W G t =>
    S.KeyWin u.1 ty true y.1 W ∧ G = univ ∧ t = {S.rightFactorClass u.1 ty} := by
  unfold out
  split_ifs with h
  exacts [inOut_right_mem_keyWin _ ⟨u, h⟩ ty e y, normRight_mem_keyWin h ty y, zero_mem _]

end Print

end Pke.IndependentFactors.Shift
