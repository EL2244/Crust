import ThreeXors.IndependentFactors.Shifts.Reduction.NoiseProductsOfBatches
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderWindowsAndClasses

/-! # Recognizing remainder pairs and regular multidegrees

The general lemmas of Section 26.11, which the other files apply to each part of the remainder of a batch. The codes of
a batch have only current literals (Lemma 26.30). There are two ways to recognize a remainder pair: from the carriers of
two bins (`remainderPair_of_bins`, Lemma 26.56), and from the headers of two unknown terms (`remainderPair_of_headers`,
Lemma 26.57). And the gadgets leave regular or rooted multidegrees (Lemma 26.59). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable {S : Engine} {u : S.Us}

section Literals
variable {o o' : Owner S.R S.Ty} {l : Lit S.Nd S.C}

/-- Lemma 26.10(b): a literal of one holder shares no source with another. -/
theorem not_sharesSource (ne : o ≠ o') (h : S.col o ≠ none) (h' : S.col o' ≠ none) (e : S.InPool o l) :
    ¬S.SharesSource o' l :=
  fun ⟨l', e', eq⟩ => S.good.painted.source_ne o o' l l' ne h h' e e' eq

/-- Lemma 26.10(a): a literal that shares no source with a holder conflicts with none of its literals. -/
theorem apart_not_sharesSource : Apart (fun l => ¬S.SharesSource o l) (S.InPool o) :=
  apart_of_source fun _ l' e e' eq => e ⟨l', e', eq⟩

/-- Lemma 26.30(a): the holders of a batch have the color of its track and pass. -/
theorem col_of_batchHolder (h : S.BatchHolder u.1 o) : S.col o = some (u.1.chain, max u.1.pass 1) := by
  have le := u.2.pass
  obtain (rfl | ⟨c, hc, rfl⟩ | ⟨j, hj, p, e⟩) | rfl | ⟨inp, rfl | rfl | rfl⟩ := h
  · exact u.2.color_normalForm
  · exact u.2.kind.colN c hc
  · exact u.2.color_of_renames S.good.graded (List.getElem?_eq_getElem hj) (.inr ⟨p, e⟩)
  · exact Owner.holderColor_pl le
  all_goals rw [inp]
  exacts [Owner.holderColor_sh le, Owner.holderColor_stair le, Owner.holderColor_cls_cp S.one_le_R le]

/-- Lemma 26.30(b): a class that is a holder of the batch is old at the next pass, and at pass 0 it does not lie below
the copy of a frame. -/
theorem old_of_batchHolder {c : S.Cl} (h : S.BatchHolder u.1 (.cls c)) :
    c.1.Old u.1.chain (u.1.pass + 1) ∧ (u.1.pass = 0 → c.1 ≠ .copy u.1.chain) := by
  obtain (e | ⟨c, hc, e⟩ | ⟨j, -, p, e | e⟩) | e | ⟨-, e | e | e⟩ := h <;> cases e
  · exact ⟨fun _ => Nat.lt_succ_self _, fun _ => nofun⟩
  · exact ⟨(u.2.kind.old_of_mem hc).mono (Nat.le_succ _), fun zero => u.2.kind.zero zero c (by simp [hc])⟩
  · exact ⟨fun _ => Nat.lt_succ_self _, fun _ => nofun⟩
  · exact ⟨fun _ => Nat.lt_succ_self _, fun _ => nofun⟩

/-- **Lemma 26.30(c).** The literals of the holders of a batch are current. -/
theorem currentLit_of_batchHolder (h : S.BatchHolder u.1 o) (e : S.InPool o l) : S.CurrentLit u.1 l := by
  refine ⟨S.good.painted.colour o _ l (col_of_batchHolder h) e, fun zero ⟨o', col, late, hits⟩ => ?_⟩
  -- At pass 0, a late literal would share a source with a holder of pass 1 or with the copy of a frame. No holder of
  -- the batch is one of these.
  refine not_sharesSource (fun same => ?_) (by simp [col_of_batchHolder h]) col e hits
  subst same
  cases o with
  | cls c =>
    obtain ⟨old, ne⟩ := old_of_batchHolder h
    rw [zero] at old
    exact late.elim (· old) fun e => ne zero (by cases e; rfl)
  | _ =>
    simp only [Ledger.BatchHolder, Ledger.NormHolder, Owner.FirstUsedAt] at h late
    grind

/-- The pool of a renaming belongs to normal-form holders other than the class of the normal form's own roots. -/
theorem normHolder_of_ren (j : S.Pos u) (h : (S.ren u j).Own l) :
    ∃ o, S.NormHolder u.1 o ∧ o ≠ .cls (.nrm u.1.chain u.1.pass, []) ∧ S.InPool o l := by
  obtain ⟨o, rfl | ⟨p, ho⟩, e⟩ :=
    Ledger.exists_holder_of_renaming (u := u.1) (j := j) (c := u.1.kind.TN[j]) (D := S.win) h
  · exact ⟨_, .inr (.inl ⟨_, List.getElem_mem _, rfl⟩),
      fun same => (S.old_openClass u j).ne_nrm (congrArg Prod.fst (Owner.cls.inj same)), e⟩
  · exact ⟨o, .inr (.inr ⟨j, j.2, p, ho⟩), by obtain rfl | rfl := ho <;> nofun, e⟩

/-- The pool of the normal form belongs to the normal-form holders, as in Lemma 26.32. -/
theorem normHolder_of_own (h : (S.normSets u).Own l) : ∃ o, S.NormHolder u.1 o ∧ S.InPool o l :=
  h.elim (fun e => ⟨_, .inl rfl, .inl e⟩) fun ⟨j, e⟩ => (normHolder_of_ren j e).imp fun _ h => ⟨h.1, h.2.2⟩

/-- So its literals are current. -/
theorem own_le_currentLit : (S.normSets u).Own ≤ S.CurrentLit u.1 := fun _ h =>
  let ⟨_, h, e⟩ := normHolder_of_own h
  currentLit_of_batchHolder (.inl h) e

end Literals

section Grids
variable {y y' : Tg S.toSetting} {F G Z : Finset S.X} {θ : S.LitSet} {x x' : S.GridOf}

/-- In the passes 0 and 1, the filter of a header is a remainder grid. -/
private theorem hull_cut (le : u.1.pass ≤ 1) (cut : S.L.Cut S.me u.1.chain u.1.pass (S.wD u.1.chain u.1.pass) x)
    (fits : S.Fits u.1.id x) : S.Hull u.1 Z (x.set S.σ) x := by
  have := S.good.graded.wD_le_W u.1.chain (u.2.pass.trans (Nat.le_succ _))
  have := S.good.graded.wD_succ u.1.chain _ u.2.pass
  exact ⟨cut.valid.mono (by omega), fits, fun _ => cut.cutLen, fun _ => by omega,
    (Grid.set_drop_of_len_eq_zero cut.len_self).subset⟩

/-- **Lemma 26.55.** In the later passes, the merge of two carriers is a remainder grid inside both. -/
private theorem hull_merge {π π' m m'} (h : S.IsCar u.1 π m (.win x)) (h' : S.IsCar u.1 π' m' (.win x')) :
    S.Hull u.1 (x.set S.σ ∩ x'.set S.σ) ((x.drop u.1.chain).set S.σ) (x.merge x') := by
  obtain ⟨content, -, ⟨id, fits⟩, dep⟩ := h
  obtain ⟨content', -, ⟨_, fits'⟩, dep'⟩ := h'
  have := content.two_le
  refine ⟨(content.valid_merge content' fits fits' (.inl (dep.trans dep'.symm))).mono
    (two_mul (S.p.W ..) ▸ S.good.graded.wD_succ _ _ u.2.pass), ⟨id, fits.merge fits'⟩, fun _ => by omega,
    fun _ => ⟨content.contentLen.merge content'.contentLen, Grid.set_merge_subset (content.joins content')⟩, ?_⟩
  rw [Grid.drop_merge]
  exact Grid.set_merge_subset_left (content.contentLen.drop.full.joins content'.contentLen.drop.full)

private theorem _root_.Pke.IndependentFactors.Shift.Ledger.Hull.mono {S : Ledger} {u} {Z K K' : Finset S.X} {x}
    (h : S.Hull u Z K x) (e : K ⊆ K') : S.Hull u Z K' x := { h with cut := h.cut.trans e }

/-- The remainder grid for two bins: the empty grid at first, and later the merge of their carriers. -/
theorem exists_hull_of_bins (hy : S.IsTg u.1 y) (hy' : S.IsTg u.1 y') :
    ∃ x, S.Hull u.1 (S.A.cset y.1 ∩ S.A.cset y'.1) univ x := by
  obtain le | lt := le_or_gt u.1.pass 1
  · exact ⟨_, (hull_cut le Palette.cut_empty ⟨u.2.id, Palette.fits_empty⟩).mono (subset_univ _)⟩
  · obtain ⟨x, e⟩ := hy.car.exists_eq_grid lt
    obtain ⟨x', e'⟩ := hy'.car.exists_eq_grid lt
    rw [e, e']
    exact ⟨_, (hull_merge (e ▸ hy.car) (e' ▸ hy'.car)).mono (subset_univ _)⟩

/-- The remainder grid for the unknown term `d` and a carrier near `d'`: the filter of `d'` at first, and later the
merge of the two carriers. -/
theorem exists_hull_of_near (d d' : S.Dbt u) {Y} (h : S.Near d'.1.1 Y) :
    ∃ x, S.Hull u.1 (S.A.cset Y ∩ S.A.cset d.1.1.Y) (d'.1.1.ka.set S.σ) x := by
  have tg := d'.2.2 ▸ h.1
  obtain le | lt := le_or_gt u.1.pass 1
  · obtain ⟨cut, fits, -⟩ := d'.2.1.head.early (by rwa [d'.2.2])
    rw [d'.2.2] at cut fits
    exact ⟨_, hull_cut le cut fits⟩
  · have car := d.2.2 ▸ d.2.1.head.car
    obtain ⟨x, e⟩ := car.exists_eq_grid lt
    obtain ⟨x', e'⟩ := d'.2.1.head.car.exists_eq_grid (by rwa [d'.2.2])
    obtain ⟨z, rfl⟩ := tg.car.exists_eq_grid lt
    have near := h.2
    rw [e] at car ⊢
    rw [(d'.2.1.head.late x' e').1]
    simp only [e', d'.2.2] at near ⊢
    exact ⟨_, (hull_merge tg.car car).mono near.2⟩

/-- The whole set is base-large. -/
theorem last_univ : S.Last u.1 univ := ⟨∅, .empty, subset_univ _⟩

theorem _root_.Pke.IndependentFactors.Shift.Ledger.Last.mono {S : Ledger} {u} {W W' : Finset S.X} (h : S.Last u W)
    (e : W ⊆ W') : S.Last u W' :=
  Inside.mono h le_rfl le_rfl subset_rfl e

/-- **Lemma 26.56.** A window that contains the intersection of the carriers of two bins, and a short term of current
literals, forms a remainder pair if the window of the coefficient is base-large. -/
theorem remainderPair_of_bins (hy : S.IsTg u.1 y) (hy' : S.IsTg u.1 y') {c : ℕ} (hθ : Fresh (S.CurrentLit u.1) c θ)
    (hc : c ≤ S.wB (u.1.pass + 1)) (hF : S.A.cset y.1 ∩ S.A.cset y'.1 ∪ S.σ.meet θ ⊆ F) (hG : S.Last u.1 (F ∪ G)) :
    S.RemainderPair u.1 F G := by
  obtain ⟨x, hx⟩ := exists_hull_of_bins hy hy'
  -- The term that makes F ∪ G base-large serves as the mark term. Its grade is the present pass at the inputs, and 0
  -- elsewhere.
  obtain ⟨μ, hμ, sub⟩ := hG
  have := S.good.graded.wB_succ u.1.pass
  refine ⟨_, _, x, θ, 0, μ, if u.1.chain = .inp then max u.1.pass 1 else 0, hx, .inl rfl,
    hθ.mono (fun _ e => .inr (.inl e)) hc, ?_, hμ.mono ?_ (by omega), by rwa [univ_inter], sub⟩
  · split_ifs with e
    exacts [.inr ⟨e, by omega⟩, .inl rfl]
  · rintro _ ⟨e, rfl⟩
    exact ⟨_, u.2.pass, (ite_eq_left e).symm, rfl⟩

/-- Lemma 26.10(c): the marks of grade `g` have the color of the pass `g` at the inputs. -/
theorem litColor_of_markOf {g l} (h : S.MarkOf g l) : S.L.litColor l = some (S.me, .inp, g) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact S.good.painted.colour (.stair i) _ _ (Owner.holderColor_stair hi) (.inr ⟨0, rfl⟩)

/-- There are no marks of grade 0. -/
theorem not_markOf_zero {l} : ¬S.MarkOf 0 l := fun ⟨_, _, e, _⟩ => by omega

/-- The term β of a header is consistent with every term from the pool of the normal form, and their union consists of
remainder literals. -/
private theorem fresh_be_union {d : Head S.toSetting} (hd : S.IsHead d) (use : d.use = u.1) {c : ℕ}
    (hθ : Fresh (S.normSets u).Own c θ) : ∃ g, (g = 0 ∨ u.1.chain = .inp ∧ g < u.1.pass) ∧
      Fresh (S.RemainderLit u.1 g) (S.wB u.1.pass + c) (d.be ∪ θ) := by
  have own {g} : (S.normSets u).Own ≤ S.RemainderLit u.1 g := fun l e => .inr (.inl (own_le_currentLit l e))
  -- A literal of β that conflicts with θ would have the color of this pass.
  have clash {l l'} (e : (S.normSets u).Own l') (c : l.Clash l') :
      S.L.litColor l = some (S.me, u.1.chain, max u.1.pass 1) :=
    (Palette.litColor_eq_of_clash c).trans (own_le_currentLit l' e).1
  obtain le | lt := le_or_gt u.1.pass 1
  -- In the passes 0 and 1, an entry literal has a track above, or shares a source with no normal-form holder.
  · obtain ⟨-, -, be⟩ := hd.early (use ▸ le)
    rw [use] at be
    refine ⟨0, .inl rfl, (be.union hθ ?_).mono (sup_le ?_ own) le_rfl⟩
    · rintro l l' (⟨f, q, above, col⟩ | ⟨one, -, late, cls⟩) e c
      · obtain ⟨rfl, -⟩ : f = u.1.chain ∧ _ := by simpa [col] using clash e c
        exact Fam.not_above_self above
      · obtain ⟨o, ho, e⟩ := normHolder_of_own e
        have hit : S.SharesSource o l := ⟨l', e, source_eq_of_clash c⟩
        have col : S.col o ≠ none := by simp [col_of_batchHolder (.inl ho)]
        obtain rfl | ⟨c, hc, rfl⟩ | ⟨j, -, p, rfl | rfl⟩ := ho
        exacts [late _ col (by simp [Owner.FirstUsedAt, RC.Old, one]) hit, cls c hc hit,
          late _ col (by simp [Owner.FirstUsedAt, RC.Old, one]) hit, late _ col ⟨rfl, one⟩ hit]
    · rintro l (above | ⟨one, col, -⟩)
      exacts [.inl ⟨le, above⟩, .inr (.inl ⟨by simpa [one] using col, by simp [one]⟩)]
  -- Later, β consists of marks of an earlier pass.
  · obtain ⟨x, e⟩ := hd.car.exists_eq_grid (use ▸ lt)
    have mu := hd.mu
    have grade := u.2.kind.grade
    rw [use, ← (hd.late x e).2] at mu
    rw [max_eq_left lt] at grade
    refine ⟨_, grade, (mu.union hθ fun l l' mark e c => ?_).mono (sup_le (fun _ e => .inr (.inr e)) own) le_rfl⟩
    have : u.1.kind.grade = max u.1.pass 1 := by
      have := clash e c
      simp_all [litColor_of_markOf mark]
    omega

/-- **Lemma 26.57.** The criterion for the monomials that contain the datum or the roots of an unknown term `d'`, and so
inherit the filter and the terms of its header. -/
theorem remainderPair_of_headers (d d' : S.Dbt u) {Y} (h : S.Near d'.1.1 Y)
    (hθ : Fresh (S.normSets u).Own (Fintype.card (S.Pos u) * (3 * S.law.size + 6)) θ)
    (hF : S.A.cset Y ∩ S.A.cset d.1.1.Y ∪ S.beSet d'.1.1 ∩ S.σ.meet θ ⊆ F) (hG : S.muSet d'.1.1 ⊆ F ∪ G) :
    S.RemainderPair u.1 F G := by
  -- The next term is β ∪ θ, and the mark term stays that of d'.
  obtain ⟨x, hx⟩ := exists_hull_of_near d d' h
  obtain ⟨g, hg, fresh⟩ := fresh_be_union d'.2.1.head d'.2.2 hθ
  have := S.good.graded.wB_succ u.1.pass
  have := Nat.mul_le_mul_right (3 * S.law.size + 6) ((u.2.length_le S.good.graded).trans (Nat.le_add_right _ 1))
  rw [Fintype.card_fin] at fresh
  refine ⟨_, _, x, _, g, d'.1.1.mu, _, hx, hg, fresh.mono le_rfl (by omega),
    u.2.kind.grade.imp_right (.imp_right fun _ => by omega), (d'.2.2 ▸ d'.2.1.head.mu).mono le_rfl (by omega), ?_, hG⟩
  rwa [System.meet_union, ← inter_assoc]

end Grids

section Classes
variable {t : Multiset S.Cl} {c : S.Cl}

theorem max_pass_lt (lt : u.1.pass < S.R) : max u.1.pass 1 < S.R := max_lt lt (lt_of_lt_of_le (by omega) S.p.le_R)

/-- Lemma 26.59(a): the children of a class that is a holder of the batch are next-pass classes. -/
theorem nextCl_child (h : S.BatchHolder u.1 (.cls c)) (ρ) : S.NextCl u.1 (c.child ρ) :=
  ⟨(old_of_batchHolder h).1, fun lt => Owner.holderColor_child_of_lt (col_of_batchHolder h) (max_pass_lt lt) ρ,
    (old_of_batchHolder h).2⟩

/-- The classes that the normal form leaves are children of normal-form holders. -/
theorem exists_child_of_below (h : (S.norm u).Below c) : ∃ c' ρ, S.NormHolder u.1 (.cls c') ∧ c = c'.child ρ := by
  obtain ⟨ρ, rfl⟩ | ⟨j, _ | p, ρ, rfl⟩ := h
  exacts [⟨_, ρ, .inl rfl, rfl⟩, ⟨_, ρ, .inr (.inl ⟨_, List.getElem_mem j.2, rfl⟩), rfl⟩,
    ⟨_, ρ, .inr (.inr ⟨j, j.2, p, .inl rfl⟩), rfl⟩]

/-- **Lemma 26.59(b).** The small multidegrees of the normal form are regular. -/
theorem regularDegree_of_small (h : (S.norm u).Small t) : S.RegularDegree u.1 t where
  ne_zero := h.ne_zero
  antichain := h.antichain
  card_le := by
    have := h.card_le
    have := u.2.kind.length_le_sN S.good.graded
    have := S.good.graded.sN_succ u.1.pass
    rw [Fintype.card_fin] at *
    omega
  next c hc :=
    let ⟨_, ρ, own, e⟩ := exists_child_of_below (h.below c hc)
    e ▸ nextCl_child (.inl own) ρ

/-- The postponed classes of the format are incomparable with the normal-form holders. -/
theorem not_related_of_normHolder {c' : S.Cl} (hc : c ∈ u.1.kind.TM) (h : S.NormHolder u.1 (.cls c')) :
    ¬c.Related c' := by
  have old := u.2.kind.old c (by simp [hc])
  obtain e | ⟨c', hc', e⟩ | ⟨j, -, p, e | e⟩ := h <;> cases e
  exacts [fun r => old.ne_nrm r.1, (antichain_add.1 u.2.kind.antichain).2.2 c hc c' hc', fun r => old.ne_ren j p r.1]

/-- So a small multidegree stays regular when the postponed classes of a datum are added. -/
theorem regularDegree_add_small (h : (S.norm u).Small t) : S.RegularDegree u.1 (u.1.kind.TM + t) := by
  -- Classes are postponed only in the passes 0 and 1.
  obtain le | lt := le_or_gt u.1.pass 1
  swap
  · simpa [(u.2.kind.late lt).1] using regularDegree_of_small h
  refine ⟨by simp [h.ne_zero], antichain_add.2 ⟨(antichain_add.1 u.2.kind.antichain).1, h.antichain,
    fun c hc c' hc' r => ?_⟩, ?_,
    fun c hc => (Multiset.mem_add.1 hc).elim (fun hc => ?_) ((regularDegree_of_small h).next c)⟩
  -- They are incomparable with the normal-form holders, and so with their children.
  · obtain ⟨c', ρ, own, rfl⟩ := exists_child_of_below (h.below c' hc')
    exact not_related_of_normHolder hc own (r.of_below (d := 0) (d' := 1) ⟨rfl, List.prefix_rfl, rfl⟩
      ⟨rfl, List.prefix_append .., by simp [NodeClass.child]⟩)
  -- These passes open a single vertex, so t has at most three classes.
  · obtain ⟨card, c, one, -⟩ := u.2.kind.early le
    have := h.card_le
    have := S.good.graded.sN_succ u.1.pass
    rw [Fintype.card_fin, congrArg List.length one, List.length_singleton] at *
    rw [Multiset.card_add]
    omega
  -- The postponed classes have the color of pass 2, so they are next-pass classes.
  · have mem : c ∈ u.1.kind.TM + (u.1.kind.TN : Multiset _) := Multiset.mem_add.2 (.inl hc)
    exact ⟨(u.2.kind.old c mem).mono (Nat.le_succ _), fun _ => by rw [max_eq_right le]; exact u.2.kind.colM c hc,
      fun zero => u.2.kind.zero zero c mem⟩

/-- The class that is opened last in a pass is a holder of the batch. -/
theorem batchHolder_lastOpenedClass : S.BatchHolder u.1 (.cls (S.lastOpenedClass u.1.chain u.1.pass, [])) := by
  by_cases inp : u.1.chain = .inp
  · exact .inr (.inr ⟨inp, .inr (.inr (by rw [inp]; rfl))⟩)
  · exact .inl (.inl (by cases e : u.1.chain <;> first | rfl | exact absurd e inp))

theorem nextCl_child_open (ρ) : S.NextCl u.1 (NodeClass.child (S.lastOpenedClass u.1.chain u.1.pass, []) ρ) :=
  nextCl_child batchHolder_lastOpenedClass ρ

theorem nextCl_child_nrm (ρ) : S.NextCl u.1 (NodeClass.child (.nrm u.1.chain u.1.pass, []) ρ) :=
  nextCl_child (.inl (.inl rfl)) ρ

/-- The classes of the symbols of the sharing are next-pass classes. -/
theorem nextCl_shr (h : u.1.chain = .inp) {r : ℕ × DrawRole} (hr : r.1 ≤ S.ht + 1) :
    S.NextCl u.1 (.shr u.1.pass r, []) :=
  ⟨fun _ => Nat.lt_succ_self _, fun lt => Owner.holderColor_cls_eq_some.2 ⟨⟨lt.le, hr⟩,
    getElem?_colorsFrom_eq_some.2 ⟨max_pass_lt lt, by rw [h]; rfl⟩⟩, fun _ => nofun⟩

/-- The class of a planted root is a next-pass class at the gates, and that of an item at the inputs. -/
theorem plantedClass_next_or_item (a) :
    S.NextCl u.1 (S.plantedClass u.1 a) ∨ u.1.chain = .inp ∧ ∃ a', S.plantedClass u.1 a = (.item u.1.pass a', []) := by
  unfold Ledger.plantedClass
  split_ifs with inp
  · exact .inr ⟨inp, a, rfl⟩
  · exact .inl ⟨fun _ => Nat.lt_succ_self _, fun lt => Owner.holderColor_cls_eq_some.2 ⟨⟨lt.le, u.2.stage.ne_below _⟩,
      getElem?_colorsFrom_append.2 (.inl ⟨max_pass_lt lt, rfl⟩)⟩, fun _ => nofun⟩

/-- Two such classes with different root classes form a rooted multidegree. -/
theorem rootedDegree_pair {c' : S.Cl} (ne : c.1 ≠ c'.1)
    (h : S.NextCl u.1 c ∨ u.1.chain = .inp ∧ ∃ a, c = (.item u.1.pass a, []))
    (h' : S.NextCl u.1 c' ∨ u.1.chain = .inp ∧ ∃ a, c' = (.item u.1.pass a, [])) : S.RootedDegree u.1 ({c} + {c'}) :=
  ⟨by simp, by simp [antichain_cons, NodeClass.Related, ne], by simp, by simpa [-Bool.exists_bool] using ⟨h, h'⟩⟩

/-- Lemma 26.59(c): a planted left root times a right factor has a rooted multidegree. -/
theorem rootedDegree_planted_right (ty) :
    S.RootedDegree u.1 ({S.plantedClass u.1 false} + {S.rightFactorClass u.1 ty}) := by
  refine rootedDegree_pair ?_ (plantedClass_next_or_item _) (.inl (nextCl_child_open _))
  cases e : u.1.chain <;>
    simp [Ledger.plantedClass, Ledger.rightFactorClass, NodeClass.child, Setting.lastOpenedClass, e]

/-- So has a product of planted roots of the two sides. -/
theorem rootedDegree_planted_planted : S.RootedDegree u.1 ({S.plantedClass u.1 false} + {S.plantedClass u.1 true}) := by
  refine rootedDegree_pair ?_ (plantedClass_next_or_item _) (plantedClass_next_or_item _)
  simp only [Ledger.plantedClass]
  split_ifs <;> simp

end Classes

section Names

/-- An unknown of one pass is an unknown of the later passes. -/
theorem _root_.Pke.IndependentFactors.Shift.Ledger.IsPay.mono {S : Ledger} {h e i i' π} (hπ : S.IsPay h e i π)
    (le : i ≤ i') : S.IsPay h e i' π := by
  cases π
  exacts [hπ, ⟨hπ.1, hπ.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right le 2)), hπ.2.2⟩]

/-- Lemma 26.25: different bins of a batch have different chunk strings in the code of its noise products. -/
theorem enc₂_name_ne (ty) {y y'} (hy : S.IsTg u.1 y) (hy' : S.IsTg u.1 y') (ne : y ≠ y') :
    S.A.enc₂ (S.name u.1 ty y) ≠ S.A.enc₂ (S.name u.1 ty y') := fun e => by
  obtain ⟨-, car, pay⟩ := Name.mk.inj (S.A.enc₂_inj _ _ (isName_name ty hy) (isName_name ty hy') rfl e)
  have le := u.2.pass.trans (Nat.le_succ _)
  exact ne (Prod.ext car (S.good.named.pay ⟨_, _, _, le, u.2.stage, hy.pay⟩ ⟨_, _, _, le, u.2.stage, hy'.pay⟩ pay))

/-- The unknown of a bin is a next-pass unknown. -/
theorem nextUnknown_of_bin {y} (hy : S.IsTg u.1 y) : S.NextUnknown u.1 y.2 := ⟨hy.pay.mono (Nat.le_succ _), hy.tagged⟩

/-- So is that of an unknown term of the batch. -/
theorem nextUnknown_of_term (d : S.Dbt u) : S.NextUnknown u.1 d.1.1.pay :=
  (congrArg (S.NextUnknown · _) d.2.2).mp ⟨d.2.1.head.pay.mono (Nat.le_succ _), d.2.1.head.tagged⟩

end Names

end Engine

end Pke.IndependentFactors.Shift
