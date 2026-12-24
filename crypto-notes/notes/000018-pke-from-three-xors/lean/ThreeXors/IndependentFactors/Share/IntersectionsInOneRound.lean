import ThreeXors.IndependentFactors.Share.ConditionsOnWindows
import ThreeXors.IndependentFactors.Share.WindowsOfOneRound

/-! # The windows of one stage are large

Lemmas 20.27 and 20.29. Each window of a stage contains an intersection of a few sets: sets of nodes, a half of the
bipartition, and sets of names. The corresponding term is consistent if each of the five sources is used only once, and
`Uses` keeps track of that. The theorems `inside_…` are the lines (T1) to (T8) of the paper's table. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Fall

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} {F : Fall σ}
  {b : ℕ} {P : Pairs X} {nm : F.Name b P → C.Area → C.Chunk}

variable (F b) in
/-- `W` is large in `T` by a term of at most `c` literals that has the sign pattern `sg` and uses only the sources `S`
of stage `b`. The lemmas below build such a term one set at a time, like an admissible list in Section 20.5. -/
def Uses (sg : ℕ × Option (Fin 4) → Bool) (S : Finset (Option (Fin 4))) (c : ℕ) (T W : Finset X) : Prop :=
  Inside σ (F.Signed sg {i | i.1 = b ∧ i.2 ∈ S}) c T W

namespace Uses
variable {sg : ℕ × Option (Fin 4) → Bool} {S : Finset (Option (Fin 4))} {c c' : ℕ} {T W W' : Finset X}

section
omit [Fintype Nd]

/-- The empty list uses no source. -/
theorem start (sg) (T : Finset X) : F.Uses b sg ∅ 0 T T := .self T

/-- The set of a node costs one literal and uses no source. -/
theorem node (h : F.Uses b sg S c T W) (ν : Nd) : F.Uses b sg S (c + 1) T (W ∩ σ.la ν) := Inside.node h ν

/-- A finished list shows that the window is large for the pool of its sign pattern. -/
theorem signed (h : F.Uses b sg S c T W) (hW : W ⊆ W') (hc : c ≤ c' := by omega) :
    Inside σ (F.Signed sg {i | i.1 = b}) c' T W' :=
  h.mono (Signed.mono (fun _ hi => hi.1) fun _ _ => rfl) hc subset_rfl hW

/-- A term from a source that has not been used yet is consistent with the rest of the list. -/
theorem add (h : F.Uses b sg S c T W) (hd : F.Distinct (b + 1)) {r} (hr : r ∉ S) {own : Lit Nd C → Prop}
    (le : own ≤ F.Own {(b, r)}) {L : Finset (Lit Nd C)} (hL : Fresh own c' L) (hW : σ.meet L ⊆ W') :
    Inside σ (F.Signed sg {i | i.1 = b ∧ i.2 ∈ S} ⊔ own) (c + c') T (W ∩ W') :=
  Inside.inter h ⟨L, hL, inter_subset_right.trans hW⟩
    ((hd.apart (fun _ hi => hi.1.trans_lt b.lt_succ_self) (by simp) (by simpa)).mono signed_le_own le)

/-- An unused source can contribute one literal, with the sign that the pattern prescribes. -/
theorem lit (h : F.Uses b sg S c T W) (hd : F.Distinct (b + 1)) {r} (hr : r ∉ S) (a : C.Chunk)
    (hW : σ.meet {F.lit (b, r) (sg (b, r)) a} ⊆ W') : F.Uses b sg (insert r S) (c + 1) T (W ∩ W') :=
  (h.add hd hr (signed_le_own (sg := sg)) (.singleton ⟨_, rfl, a, rfl⟩) hW).mono
    (sup_le (Signed.mono (fun _ hi => ⟨hi.1, mem_insert_of_mem hi.2⟩) fun _ _ => rfl)
      (Signed.mono (by simp) fun _ _ => rfl)) le_rfl subset_rfl subset_rfl

/-- A half of the bipartition costs one literal and uses the bipartition. -/
theorem sign (h : F.Uses b sg S c T W) (hd : F.Distinct (b + 1)) (s : Bool)
    (hs : sg (b, none) = s := by simp [leftSign, rightSign]) (hr : none ∉ S := by decide) :
    F.Uses b sg (insert none S) (c + 1) T (W ∩ F.sign b s) :=
  hs ▸ h.lit hd hr (F.tag false) (System.meet_singleton _).subset

end

/-- A side of the set of a name costs one literal and uses its region code. -/
theorem named (h : F.Uses b sg S c T W) (hd : F.Distinct (b + 1)) (s : Bool) (r : Fin 4) (y : F.Name b P)
    (hs : sg (b, some r) = s := by simp [leftSign, rightSign]) (hr : some r ∉ S := by decide) :
    F.Uses b sg (insert (some r) S) (c + 1) T (W ∩ F.named b P nm s r y) :=
  hs ▸ h.lit hd hr _ (meet_reg_subset_coded _ (F.code b r) (nm y) F.area₀)

/-- A side of the cut of a pad of the reset costs two literals and uses region code 0. -/
theorem leg (h : F.Uses b sg S c T W) (hd : F.Distinct (b + 1)) (x : F.Pad P) (s : Bool)
    (hs : sg (b, some 0) = s := by simp [leftSign, rightSign]) (hr : some 0 ∉ S := by decide) :
    F.Uses b sg (insert (some 0) S) (c + 2) T (W ∩ F.leg b P nm x s) := by
  simpa only [Fall.leg, inter_assoc] using (h.node x.2.1).named (nm := nm) hd s 0 (.inl x) hs hr

/-- The nodes of a mask cost at most two literals. -/
theorem maskNodes (h : F.Uses b sg S c T W) (m : F.Mask b) : F.Uses b sg S (c + 2) T (W ∩ F.maskNodes b m) := by
  obtain ⟨f, _ | i⟩ := m
  · simpa [Fall.maskNodes] using (h.node f.1).node f.1
  · simpa [Fall.maskNodes, inter_assoc] using (h.node f.1).node i.2.1

/-- The sets of two different names in one region code cost two literals, from a region where the names differ. This
need not be the fixed region, so the term no longer has a sign pattern. -/
theorem pair (h : F.Uses b sg S c T W) (hd : F.Distinct (b + 1)) (s s' : Bool) (r : Fin 4) {y y' : F.Name b P}
    (ne : nm y ≠ nm y') (hW : W ∩ (F.named b P nm s r y ∩ F.named b P nm s' r y') ⊆ W')
    (hr : some r ∉ S := by decide) (hc : c + 2 ≤ c' := by omega) : Inside σ (F.Own {i | i.1 = b}) c' T W' :=
  let ⟨_, clash, sub⟩ := exists_pair_subset_coded (σ := σ) s s' (F.code b r) ne
  (h.add hd hr le_rfl ⟨clash, card_le_two, by simp [Own, source, src]⟩ sub).mono
    (sup_le (signed_le_own.trans (Own.mono fun _ hi => hi.1)) (Own.mono (by simp))) hc subset_rfl hW

end Uses

variable (hd : F.Distinct (b + 1))
include hd

/-- (T1) The window of a post of the step is large in the core. -/
theorem inside_shrunk (c : F.Comp P) :
    Inside σ (F.Signed (leftSign (b, none)) {i | i.1 = b}) 2 (F.core b P c) ((F.shrunk b P nm).α c) :=
  ((Uses.start _ _).leg hd c.1.1 false).signed (core_inter_leg_subset_shrunk c)

/-- (T2) The right windows after the reset are large. -/
theorem inside_right (x : F.Pad P) : Inside σ (F.Signed rightSign {i | i.1 = b}) 2 univ (F.right b P nm x) :=
  ((Uses.start _ _).leg (nm := nm) hd x true).signed (by rw [right_eq]; grind)

/-- (T3) The cross terms of the aggregate of the step have windows that are large in the core, because different
products of the reset have different names. -/
theorem inside_shrunk_inter_right (inj : Function.Injective nm) {c : F.Comp P} {x : F.Pad P} (ne : c.1.1 ≠ x) :
    Inside σ (F.Own {i | i.1 = b}) 4 (F.core b P c) ((F.shrunk b P nm).α c ∩ F.right b P nm x) := by
  have start := Uses.start (F := F) (b := b) rightSign (F.core b P c)
  refine ((start.node c.1.1.2.1).node x.2.1).pair hd false true 0 (inj.ne (Sum.inl_injective.ne ne)) ?_
  have := core_inter_leg_subset_shrunk (nm := nm) c
  simp only [right_eq, leg] at *
  grind

/-- (T4) The remainder of a branch lies on windows that are large in the core. -/
theorem inside_col_inter_leaf (g : F.Comp P × F2) (e w) (f : F.full.Leaf) :
    Inside σ (F.Own {i | i.1 = b}) 4 (F.core b P g.1) (((F.arrays b P nm).G g e).own (.inr w) ∩
      (((F.arrays b P nm).G g e).common (.inr w) ∪ F.full.leaf f)) := by
  refine (((((Uses.start (leftSign (b, some (2, e))) _).leg (nm := nm) hd g.1.1.1 e).sign hd true).node
    f.1).signed ?_).mono signed_le_own le_rfl subset_rfl subset_rfl
  have := core_inter_leg_subset (nm := nm) g.1 e
  have := la_subset_leaf f
  rw [own_col]
  grind

/-- (T5) The left window of a share is large in the core. -/
theorem inside_win_zero (z) : Inside σ (F.Signed (leftSign (b, some (F.kind b P z))) {i | i.1 = b}) 5
    (F.core b P (F.comp b P z)) (F.win b P nm z 0) := by
  -- The list starts with the side of the reset's cut that lies in the support (Lemma 20.28).
  have start (r) (g : F.Comp P × F2) (e) :=
    (Uses.start (leftSign (b, some (r, e))) (F.core b P g.1)).leg (nm := nm) hd g.1.1.1 e
  -- Then come a half of the support and the name of the share, in the region code of its type.
  rcases z with ⟨g, e, y | y⟩ | ⟨g, e, w, ν⟩ <;> have := core_inter_leg_subset (nm := nm) g.1 e
  · refine (((start 0 g e).sign hd false).named (nm := nm) hd true 1 (.inr (.inl (g, e, .inl y)))).signed ?_
    simp only [win, Matrix.cons_val_zero, own_row, rowKind, Sum.elim_inl, Fin.succ_zero_eq_one]
    grind
  · refine (((start 1 g e).sign hd false).named (nm := nm) hd true 2 (.inr (.inl (g, e, .inr y)))).signed ?_
    simp only [win, Matrix.cons_val_zero, own_row, rowKind, Sum.elim_inr, Fin.succ_one_eq_two]
    grind
  · refine ((((start 2 g e).sign hd true).node ν.1).named (nm := nm) hd false 3 (.inr (.inr (g, e, w, ν)))).signed ?_
    simp only [win, Matrix.cons_val_zero, own_col, opened_zero]
    grind

/-- (T7) For two different shares of one type, the left window of one meets the right window of the other in a set that
is large in the core. -/
theorem inside_cross (inj : Function.Injective nm) {z z'} (ne : z ≠ z') (eq : (F.kind b P z).1 = (F.kind b P z').1) :
    Inside σ (F.Own {i | i.1 = b}) 8 (F.core b P (F.comp b P z')) (F.win b P nm z' 0 ∩ F.win b P nm z 1) := by
  have ne := inj.ne (Sum.inr_injective.ne ne)
  -- The list starts with a half of the support of `z'`.
  have start (h) (g : F.Comp P × F2) (e : Bool) :=
    ((Uses.start (fun i => if i.2 = some 0 then e else h && i.2 = none) (F.core b P g.1)).leg (nm := nm) hd g.1.1.1
      e).sign hd h
  -- In each of the three types it ends with the two names, which lie in the same region code.
  rcases z with ⟨g, e, y | y⟩ | ⟨g, e, w, ν⟩ <;> rcases z' with ⟨g', e', y' | y'⟩ | ⟨g', e', w', ν'⟩ <;>
    simp only [kind, rowKind, Sum.elim_inl, Sum.elim_inr, Fin.reduceEq] at eq <;>
    have := core_inter_leg_subset (nm := nm) g'.1 e'
  -- Inputs.
  · refine ((start false g' e').node y.2.1).pair hd false true 1 ne ?_
    have := subset_common_input (nm := nm) g e y
    simp only [win, Matrix.cons_val_zero, Matrix.cons_val_one, own_row, rowKind, Sum.elim_inl, Fin.succ_zero_eq_one]
    grind
  -- Gates, whose common windows also avoid the cut of their item.
  · refine ((((start false g' e').node y.1.1.2.1).node y.2.1).named (nm := nm) hd false 1
      (.inr (.inl (g, e, .inl y.1.1)))).pair hd false true 2 ne ?_
    have := subset_common_gate (nm := nm) g e y
    simp only [win, Matrix.cons_val_zero, Matrix.cons_val_one, own_row, rowKind, Sum.elim_inr, Fin.succ_one_eq_two]
    grind
  -- Products of the pads of uniform common factors.
  · refine (((start true g' e').node ν.1).node ν'.1).pair hd true false 3 ne ?_
    simp only [win, Matrix.cons_val_zero, Matrix.cons_val_one, own_col, opened_zero, opened_one]
    grind

/-- Intersecting with the window of a keyed common factor costs at most five literals, which follow the right
pattern. -/
theorem uses_common (g e y) {c : ℕ} {T W : Finset X} (h : F.Uses b rightSign ∅ c T W) :
    ∃ S, F.Uses b rightSign S (c + 5) T (W ∩ ((F.arrays b P nm).G g e).common (.inl y)) := by
  rcases y with y | y
  · have := subset_common_input (nm := nm) g e y
    exact ⟨_, Inside.mono (((h.node y.2.1).sign hd false).named (nm := nm) hd false 1 (.inr (.inl (g, e, .inl y))))
      le_rfl (by omega) subset_rfl (by grind)⟩
  · have := subset_common_gate (nm := nm) g e y
    exact ⟨_, Inside.mono (((((h.node y.1.1.2.1).node y.2.1).sign hd false).named (nm := nm) hd false 1
      (.inr (.inl (g, e, .inl y.1.1)))).named (nm := nm) hd false 2 (.inr (.inl (g, e, .inr y))))
      le_rfl (by omega) subset_rfl (by grind)⟩

/-- (T6) The right window of a share is large. -/
theorem inside_win_one (z) : Inside σ (F.Signed rightSign {i | i.1 = b}) 5 univ (F.win b P nm z 1) := by
  rcases z with ⟨g, e, y⟩ | ⟨g, e, w, ν⟩
  · obtain ⟨_, h⟩ := uses_common (nm := nm) hd g e y (Uses.start _ univ)
    exact h.signed inter_subset_right
  · have start := Uses.start (F := F) (b := b) rightSign univ
    refine ((start.node ν.1).named (nm := nm) hd true 3 (.inr (.inr (g, e, w, ν)))).signed ?_
    simp only [win, Matrix.cons_val_zero, Matrix.cons_val_one, opened_one]
    grind

/-- (T8), the property that the recursion preserves. The two windows of a product that is left over have a large
intersection once `low b` is added to the left one. -/
theorem inside_next (i : ((F.Comp P × F2) ⊕ F.Keyed b P ⊕ F.Opened b P) × F.Mask b) (j : F.Name b P)
    (h : (F.next b P nm).orgA i = (F.next b P nm).orgB j) :
    Inside σ (F.Signed rightSign {i | i.1 = b}) 7 univ
      ((F.next b P nm).β j ∩ ((F.next b P nm).α i ∪ F.Λ.low b)) := by
  obtain ⟨z, m⟩ := i
  -- Start with the nodes of the mask. Their set lies in the window of the mask or in `low b`.
  have start := (Uses.start (F := F) (b := b) rightSign univ).maskNodes m
  have low := maskNodes_inter_low m
  rcases z with g | z <;> rcases j with x | z' <;> cases h
  -- A mask of the row F, times a right factor from the reset.
  · refine (start.leg (nm := nm) hd g.1.1.1 true).signed ?_
    have := maskNodes_subset (nm := nm) g true m
    change _ ⊆ F.right b P nm g.1.1.1 ∩ (((F.arrays b P nm).G g true).mask m ∪ _ ∪ _)
    rw [right_eq]
    grind
  rcases z with ⟨g, e, y⟩ | ⟨g, e, w, ν⟩ <;> have := maskNodes_subset (nm := nm) g (!e) m
  -- A mask of F⁺ or F⁻, times a keyed common factor.
  · obtain ⟨_, h⟩ := uses_common (nm := nm) hd g e y start
    refine h.signed ?_
    change _ ⊆ ((F.arrays b P nm).G g e).common (.inl y) ∩ (((F.arrays b P nm).G g (!e)).mask m ∪ _ ∪ _)
    grind
  -- A mask of F⁺ or F⁻, times a product of a pad. One more node takes care of the left factor of that product.
  · obtain ⟨μ, hμ⟩ := exists_node_subset_common (nm := nm) g e w
    refine (((start.node μ).node ν.1).named (nm := nm) hd true 3 (.inr (.inr (g, e, w, ν)))).signed ?_
    let y : F.Opened b P := (g, e, w, ν)
    change _ ⊆ (F.arrays b P nm).opened y 1 ∩
      ((((F.arrays b P nm).G g (!e)).mask m ∪ _) ∩ (F.arrays b P nm).opened y 0 ∪ _)
    rw [opened_zero, opened_one]
    grind

end Pke.IndependentFactors.Fall
