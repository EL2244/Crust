import ThreeXors.IndependentFactors.Shifts.Reduction.ValidErrorTerms

/-! # Colors, holders and roots

Elementary facts about color sequences (Lemma 26.6), holders of codes (Lemma 26.10) and valid roots (Lemma 26.24). A
colored vertex has depth less than 2R (`length_lt_two_mul`), and every open vertex of an unknown term has a name of its
own (`IsDebt.isNamed`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset

section Colors
variable {R s n i i' j : ℕ} {Ty : Type} {f h : Fam R} {a : Fam R × ℕ} {c : NodeClass (RC R) Ty}

@[simp] theorem length_colorsFrom (f : Fam R) (i : ℕ) : (colorsFrom f i).length = R + 1 - i := by simp [colorsFrom]

theorem getElem?_colorsFrom : (colorsFrom f i)[j]? = if i + j ≤ R then some (f, i + j) else none := by
  split_ifs with e
  · simp [colorsFrom, show j < R + 1 - i by omega]
  · simp [colorsFrom, show R + 1 - i ≤ j by omega]

theorem getElem?_colorsFrom_eq_some : (colorsFrom f i)[j]? = some a ↔ i + j ≤ R ∧ a = (f, i + j) := by
  rw [getElem?_colorsFrom]
  split_ifs with e <;> simp [e, eq_comm]

theorem getElem?_colorsFrom_append {l : List (Fam R × ℕ)} :
    (colorsFrom f i ++ l)[j]? = some a ↔ i + j ≤ R ∧ a = (f, i + j) ∨ R + 1 - i ≤ j ∧ l[j - (R + 1 - i)]? = some a := by
  rw [List.getElem?_append, length_colorsFrom]
  split_ifs with e
  · rw [getElem?_colorsFrom_eq_some, or_iff_left (by omega)]
  · rw [or_iff_right (by omega), and_iff_right (by omega)]

theorem classColor_child (c : NodeClass (RC R) Ty) (ρ : Role Ty) :
    classColor (c.child ρ) = c.1.run[c.2.length + 1]? := by
  simp [classColor, NodeClass.child]

theorem length_lt_of_classColor (e : classColor c = some a) : c.2.length < c.1.run.length :=
  (List.getElem?_eq_some_iff.1 e).1

theorem Owner.holderColor_cls_eq_some :
    (Owner.cls c).holderColor s n = some a ↔ c.1.Valid s n ∧ Shift.classColor c = some a := by
  simp [Owner.holderColor]

theorem Owner.holderColor_ren (hi : i ≤ R) (hj : j < s) (p : Bool) :
    (Owner.ren h i j p : Owner R Ty).holderColor s n = some (h, max i 1) := by simp [Owner.holderColor, hi, hj]

theorem Owner.holderColor_sh (hi : i ≤ R) : (Owner.sh i : Owner R Ty).holderColor s n = some (.inp, max i 1) := by
  simp [Owner.holderColor, hi]

theorem Owner.holderColor_stair (hi : i ≤ R) : (Owner.stair i : Owner R Ty).holderColor s n = some (.inp, max i 1) := by
  simp [Owner.holderColor, hi]

theorem Owner.holderColor_pl (hi : i ≤ R) : (Owner.pl h i : Owner R Ty).holderColor s n = some (h, max i 1) := by
  simp [Owner.holderColor, hi]

theorem Owner.holderColor_cls_ren (one : 1 ≤ R) (hi : i ≤ R) (hj : j < s) (p : Bool) :
    (Owner.cls (.ren h i j p, []) : Owner R Ty).holderColor s n = some (h, max i 1) :=
  holderColor_cls_eq_some.2 ⟨⟨hi, hj⟩, getElem?_colorsFrom_eq_some.2 ⟨by simp; omega, rfl⟩⟩

theorem Owner.holderColor_cls_nrm (one : 1 ≤ R) (hi : i ≤ R) :
    (Owner.cls (.nrm h i, []) : Owner R Ty).holderColor s n = some (h, max i 1) :=
  holderColor_cls_eq_some.2 ⟨hi, getElem?_colorsFrom_eq_some.2 ⟨by simp; omega, rfl⟩⟩

theorem Owner.holderColor_cls_cp (one : 1 ≤ R) (hi : i ≤ R) :
    (Owner.cls (.cp i, []) : Owner R Ty).holderColor s n = some (.inp, max i 1) :=
  holderColor_cls_eq_some.2 ⟨hi, getElem?_colorsFrom_eq_some.2 ⟨by simp; omega, rfl⟩⟩

/-- If a pass other than the last opens a vertex, then the next pass of the same track opens its children. -/
theorem classColor_child_of_lt (e : classColor c = some (h, i)) (lt : i < R) (ρ : Role Ty) :
    classColor (c.child ρ) = some (h, i + 1) := by
  rw [classColor_child]
  obtain ⟨r, β⟩ := c
  cases r <;> simp only [classColor, RC.run, getElem?_colorsFrom_append, getElem?_colorsFrom_eq_some, Prod.mk.injEq,
    List.getElem?_nil, reduceCtorEq] at e ⊢ <;> grind

theorem Owner.holderColor_child_of_lt (e : (Owner.cls c).holderColor s n = some (h, i)) (lt : i < R) (ρ : Role Ty) :
    (Owner.cls (c.child ρ)).holderColor s n = some (h, i + 1) :=
  let ⟨v, e⟩ := holderColor_cls_eq_some.1 e
  holderColor_cls_eq_some.2 ⟨v, Shift.classColor_child_of_lt e lt ρ⟩

/-- A colored vertex has depth less than 2R. -/
theorem length_lt_two_mul (e : classColor c = some a) : c.2.length < 2 * R := by
  refine (length_lt_of_classColor e).trans_le ?_
  cases c.1 <;> simp [RC.run] <;> omega

/-- In the tree of an item, the passes open only the leaves, at depth R - 1, and their descendants. -/
theorem le_length_of_classColor {b : Bool} (e : classColor c = some (h, i)) (item : c.1 = .item j b) (ne : h ≠ .item) :
    R - 1 ≤ c.2.length := by
  simp only [classColor, item, RC.run, getElem?_colorsFrom_append, Prod.mk.injEq] at e
  grind

theorem RC.Old.mono {r : RC R} (old : r.Old h i) (le : i ≤ i') : r.Old h i' := by
  cases r <;> simp only [Old] at old ⊢ <;> grind

theorem RC.Entry.old {r : RC R} (e : r.Entry) : r.Old h i := by
  cases r <;> simp_all [Old, Entry]

/-- An old class is not that of a renaming of the current pass. -/
theorem RC.Old.ne_ren {r : RC R} (old : r.Old h i) (j p) : r ≠ .ren h i j p := by
  rintro rfl
  exact (old rfl).false

/-- An old class is not that of the normal form of the current pass. -/
theorem RC.Old.ne_nrm {r : RC R} (old : r.Old h i) : r ≠ .nrm h i := by
  rintro rfl
  exact (old rfl).false

end Colors

variable {T : Setting}

theorem IsStage.ne_item {h : Fam T.R} {e : ℕ} (s : IsStage h e) : h ≠ .item := by
  rintro rfl
  exact s

/-- Induced terms go to a different track (Lemma 26.4). -/
theorem IsStage.ne_below {h : Fam T.R} {e : ℕ} (s : IsStage h e) (i : ℕ) : h ≠ (below h e i).1 := by
  cases h <;> simp only [below, IsStage] at s ⊢ <;> (try split_ifs) <;> simp

namespace Setting

theorem one_le_R (T : Setting) : 1 ≤ T.R := le_trans (by omega) T.p.le_R

namespace Painted
variable (P : T.Painted) {o o' : Owner T.R T.Ty}
include P

/-- The pools of different holders are non-conflicting. -/
theorem apart (ne : o ≠ o') (h : T.col o ≠ none) (h' : T.col o' ≠ none) : Apart (T.InPool o) (T.InPool o') :=
  apart_of_source fun l l' => P.source_ne o o' l l' ne h h'

/-- A literal has at most one holder. -/
theorem owner_eq {l} (h : T.col o ≠ none) (h' : T.col o' ≠ none) (e : T.InPool o l) (e' : T.InPool o' l) : o = o' :=
  by_contra fun ne => P.source_ne o o' l l ne h h' e e' rfl

/-- A region code has at most one holder. -/
theorem owner_eq_of_code {r : T.C.Region} (h : T.col o ≠ none) (h' : T.col o' ≠ none) (e : OfCode r ≤ T.InPool o)
    (e' : OfCode r ≤ T.InPool o') : o = o' :=
  P.owner_eq (l := .reg true r (BiasedNoise.r₀ T.C) ((T.stair 0).tag false)) h h' (e _ rfl) (e' _ rfl)

end Painted

namespace Graded
variable (G : T.Graded)
include G

/-- The bound on the number of open vertices grows with the pass. -/
theorem sN_mono : Monotone T.sN := monotone_nat_of_le_succ fun i => by have := G.sN_succ i; omega

/-- The bound on the two terms of a header grows with the pass. -/
theorem wB_mono : Monotone T.wB := monotone_nat_of_le_succ fun i => by have := G.wB_succ i; omega

theorem one_le_sN (i : ℕ) : 1 ≤ T.sN i := (Nat.one_le_two_pow.trans G.sN_zero).trans (G.sN_mono i.zero_le)

/-- The carrier of an unknown term is narrow enough to be the carrier of a bin. -/
theorem wD_le_W (h) {i : ℕ} (hi : i ≤ T.R + 1) : T.wD h i ≤ T.p.W h i :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (G.W_ge h i hi)

end Graded

end Setting

namespace Ledger
variable {S : Ledger} {r : Root S.toSetting} {n n' i : ℕ} {h : Fam S.R} {k : BatchFormat S.toSetting}
  {u : Use S.toSetting} {G G' : Root S.toSetting → Prop} {d : Debt S.toSetting} {ν : Node S.toSetting} {c : S.Cl}

theorem Before.mono (e : S.Before n r) (le : n ≤ n') : S.Before n' r := by
  induction le with
  | refl => exact e
  | step _ ih => exact .inl ih

theorem Before.isRoot (e : S.Before n r) (le : n ≤ S.R + 1) : S.IsRoot r := e.mono le

theorem IsBase.before (e : S.IsBase r) (n : ℕ) : S.Before n r := Before.mono (n := 0) e n.zero_le

theorem IsBase.isRoot (e : S.IsBase r) : S.IsRoot r := e.before _

theorem IsNew.isRoot (e : S.IsNew (S.Before n) n r) (le : n ≤ S.R) : S.IsRoot r :=
  Before.isRoot (n := n + 1) (.inr e) (Nat.succ_le_succ le)

/-- A root exists at the start of a pass if it is a base root or an earlier pass has added it. -/
theorem before_iff : S.Before n r ↔ S.IsBase r ∨ ∃ i < n, S.IsNew (S.Before i) i r := by
  induction n with
  | zero => simp [Before]
  | succ n ih => simp only [Before, ih, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- An unknown term has as many open vertices as its format prescribes. -/
theorem DebtIn.length (e : S.DebtIn G d) : d.2.length = d.1.use.kind.TN.length := by rw [← e.cl, List.length_map]

/-- The class of an open vertex is listed in the format. -/
theorem DebtIn.cl_mem (e : S.DebtIn G d) (hν : ν ∈ d.2) : ν.cl ∈ d.1.use.kind.TN := e.cl ▸ List.mem_map_of_mem hν

/-- Open vertex number j has class number j of the format. -/
theorem DebtIn.getElem?_openClass (e : S.DebtIn G d) {j : ℕ} (hν : d.2[j]? = some ν) :
    d.1.use.kind.TN[j]? = some ν.cl := by
  rw [← e.cl, List.getElem?_map, hν, Option.map_some]

/-- The classes of the open vertices are old. -/
theorem IsFormat.old_of_mem (e : S.IsFormat h i k) (hc : c ∈ k.TN) : c.1.Old h i := e.old c (by simp [hc])

/-- The classes of the open vertices have the color of the pass. -/
theorem IsFormat.classColor_eq (e : S.IsFormat h i k) (hc : c ∈ k.TN) : classColor c = some (h, max i 1) :=
  (Owner.holderColor_cls_eq_some.1 (e.colN c hc)).2

/-- The classes of the open vertices are pairwise incomparable. -/
theorem IsFormat.pairwise (e : S.IsFormat h i k) : k.TN.Pairwise (¬·.Related ·) :=
  antichain_coe.1 (antichain_add.1 e.antichain).2.1

/-- Every format has an open vertex. -/
theorem IsFormat.ne_nil (e : S.IsFormat h i k) : k.TN ≠ [] := by
  obtain le | lt := le_or_gt i 1
  · obtain ⟨-, c, e, -⟩ := e.early le
    simp [e]
  · exact (e.late lt).2.1

/-- A format has no more open vertices than its pass allows. -/
theorem IsFormat.length_le_sN (e : S.IsFormat h i k) (G : S.Graded) : k.TN.length ≤ S.sN i := by
  obtain le | lt := le_or_gt i 1
  · obtain ⟨-, c, e, -⟩ := e.early le
    simpa [e] using G.one_le_sN i
  · exact (e.late lt).2.2

/-- The number of open vertices is bounded uniformly over all batches. -/
theorem IsUse.length_le (e : S.IsUse u) (G : S.Graded) : u.kind.TN.length ≤ S.s :=
  (e.kind.length_le_sN G).trans (G.sN_mono e.pass)

theorem IsDebt.isRoot (e : S.IsDebt d) (hν : ν ∈ d.2) : S.IsRoot ν.1 :=
  (e.node ν hν).1.isRoot (e.head.use.pass.trans (Nat.le_succ _))

/-- A vertex that some pass opens is named. -/
theorem IsRoot.isNamed (e : S.IsRoot ν.1) (col : classColor ν.cl = some (h, i)) (ne : h ≠ .item) : S.IsNamed ν :=
  ⟨e, Nat.le_succ_of_le (by simpa [Node.cl] using (length_lt_two_mul col).le),
    fun _ _ item => by simpa [Node.cl] using le_length_of_classColor col item ne⟩

/-- Every root other than the root of an item is named. -/
theorem IsRoot.isNamed_nil (e : S.IsRoot r) (ne : ∀ i a, r.cls ≠ .item i a) : S.IsNamed (r, []) :=
  ⟨e, Nat.zero_le _, fun i a item => (ne i a item).elim⟩

/-- Every open vertex of an unknown term is named (Lemma 26.24(a)). -/
theorem IsDebt.isNamed (e : S.IsDebt d) (hν : ν ∈ d.2) : S.IsNamed ν :=
  (e.isRoot hν).isNamed (e.head.use.kind.classColor_eq (e.cl_mem hν)) e.head.use.stage.ne_item

/-- An open vertex that is a root has no prescribed cut (Lemma 26.24(b)). -/
theorem IsFormat.rootCut_eq_none (e : S.IsFormat h i k) (hr : Node.cl (r, []) ∈ k.TN) : S.rootCut r = none := by
  -- At the passes 0 and 1 it is an entry root. Later, a root with a cut and this color would not be old.
  obtain le | lt := le_or_gt i 1
  · obtain ⟨-, c, e, entry⟩ := e.early le
    obtain rfl : r.cls = c := by simpa [e, Node.cl] using hr
    cases r <;> first | rfl | exact entry.elim
  · have old := e.old_of_mem hr
    have col := e.classColor_eq hr
    cases r <;> first
      | rfl
      | simp only [Node.cl, Root.cls, RC.Old, Shift.classColor, RC.run, getElem?_colorsFrom_eq_some, Prod.mk.injEq,
          List.map_nil, List.length_nil] at old col
        grind

end Ledger

end Pke.IndependentFactors.Shift
