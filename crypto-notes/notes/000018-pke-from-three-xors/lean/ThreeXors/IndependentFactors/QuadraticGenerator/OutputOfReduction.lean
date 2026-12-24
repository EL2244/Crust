import ThreeXors.IndependentFactors.QuadraticGenerator.ProgramsWithNamedGates
import ThreeXors.IndependentFactors.QuadraticGenerator.ViewOfHiddenTables

/-! # The construction of the reduction

Steps (i) to (vi) of Section 21.6, and Lemma 21.23. The reduction draws in advance the new factors at each wire
(`wireTable`). It shares their product at each input wire, copies each side into a single product (`itemTable`), and
encrypts the factors of that product with the selection tables. What has to be added to each mask is then a form in the
wires (`form`). The coefficients of these forms, times the masks, are the unknown terms, which are copied into the new
factors drawn at the start.

The table sent to the distinguisher is `Print.table`. For fixed coins it is affine in the program and its selection
tables, and it does not involve the hidden bits. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad

open Pke.Keys Classical

section Forms
variable {X V Cm Jx : Type} [Fintype V]

/-- Step (iv): the form whose value is added to the value of a box. At an item it decrypts the active one of the four
ciphertexts `ct`. At a gate it is a new factor `p` times the left or right form of the gate. -/
noncomputable def form (p : Wire V Cm Jx → Cm → Fin 2 → Table X) (κ : Coef X V Cm Jx)
    (ct : Item V Cm → F2 × F2 → Table X) : Cell V Cm Jx → Form X (Wire V Cm Jx)
  | none => 0
  | some (.inl i) => κ.2 i + ∑ b, ct i b • Form.lift .inl (Form.ind i.1 b)
  | some (.inr (g, a, j)) => p (.inr g) j a • κ.1 g a

omit [Fintype V] in
/-- Step (v): the known table of an unknown term. Its summand `j` is the coefficient of the wire in the form of the
partner `j` of the box. For K_* the known table is 1 on the wire (v₀, v₀), which carries the hidden bit, and 0
elsewhere. -/
noncomputable def known (v₀ : V) (j₀ : Cm) (f : Cell V Cm Jx → Form X (Wire V Cm Jx))
    (d : Cell V Cm Jx × Wire V Cm Jx) (j : Cm) : Table X :=
  d.1.elim (if d.2 = .inl (v₀, v₀) ∧ j = j₀ then 1 else 0) fun m => f (Windows.partner m j) (some d.2)

/-- The unknown terms of a box of a gate on a gate whose rank is not smaller. Their known tables vanish, and they are
copied as 0 · 0, which keeps the hybrid argument free of cycles. -/
def Idle (rank : Gate V Cm Jx → ℕ) (d : Cell V Cm Jx × Wire V Cm Jx) : Prop :=
  ∃ g a j g', d = (some (.inr (g, a, j)), .inr g') ∧ rank g ≤ rank g'

end Forms

variable {X V Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx]

/-- What the reduction fixes in advance: realizations of the four constituents, and a few indices. -/
structure Print (T : Setting X V Cm Jx) (s : ℕ) (ε : ℝ) : Type 1 where
  /-- The opening of the boxes. -/
  ν : T.opening.Maps s ε
  /-- The copy of the unknown terms. -/
  μ : T.norm.Maps s ε
  /-- The sharing of the products at the input wires. -/
  σ : T.share.Maps (fun _ _ => True) s ε
  /-- The copy of the shares. -/
  χ : T.copy.Maps s ε
  /-- The ranks of the gates. -/
  rank : Gate V Cm Jx → ℕ
  /-- The hidden bit to be found. -/
  v₀ : V
  /-- Any index of a summand, at which the known table of K_* is placed. -/
  j₀ : Cm

namespace Print
variable {T : Setting X V Cm Jx} {s : ℕ} {ε : ℝ} (m : Print T s ε)

/-- A key for each box and a key for each unknown term. -/
abbrev Keys : Type := (∀ κ, m.ν.Key κ) × ∀ d, m.μ.Key d

/-- The coins of the reduction: those of the sharing, a key for the copy of each share, and the keys of the boxes and
unknown terms. -/
abbrev Coins : Type := (m.σ.Ω × ∀ o, m.χ.Key o) × m.Keys

/-- Step (i): the summands of the two new factors at the wire `x`, merged over its unknown terms. They depend on keys
only. -/
noncomputable def wireTable (k : ∀ d, m.μ.Key d) (x : Wire V Cm Jx) (j : Cm) (a : Fin 2) : Table X :=
  m.μ.merged Windows.owedWire k (some x) (T.normComp j) a

/-- Step (iii): the table to be encrypted at an item for the side `e` of the sharing. It is a summand of the new factors
merged over the shares of that side, and depends on keys only. -/
noncomputable def itemTable (k : ∀ o, m.χ.Key o) (i : Item V Cm) (e : F2) : Table X :=
  m.χ.merged T.target k (i.1, e) (T.copyComp i.2.2) i.2.1

/-- The data to be shared: the new factors at the input wires. -/
noncomputable def inputData (k : ∀ d, m.μ.Key d) : T.w.inputs.Data :=
  (fun i => m.wireTable k (.inl i.1) i.2 0, fun j => m.wireTable k (.inl j.1) j.2 1)

/-- The posts with which the shares `U` are copied. -/
noncomputable def sidePosts (k : ∀ o, m.χ.Key o) (U : T.share.J → Fin 2 → Table X) : T.copy.Posts :=
  fun o => m.χ.post o (k o) (fun j => U j 0, fun j => U j 1)

/-- The products to be copied: for each unknown term, its known table times its box opened at its wire. -/
noncomputable def debtData (f : Cell V Cm Jx → Form X (Wire V Cm Jx)) (k : ∀ κ, m.ν.Key κ) :
    (T.w.debts.pairs T.opening).Data :=
  T.w.debts.data m.ν (Idle m.rank) (known m.v₀ m.j₀ f) k

/-- The last three parts of the view: the masked table and the posts of each box, and the posts of the unknown terms. -/
noncomputable def masked (val : Wire V Cm Jx → Table X) (f : Cell V Cm Jx → Form X (Wire V Cm Jx)) (k : m.Keys) :
    (∀ κ, Table X × (T.opening.Post κ → Table X)) × T.norm.Posts :=
  (fun κ => (m.ν.value κ (k.1 κ) + Form.eval val (f κ), m.ν.post κ (k.1 κ)),
    fun d => m.μ.post d (k.2 d) (m.debtData f k.1))

/-- The forms of the boxes. The ciphertext for the value `b` of two hidden bits encrypts the side given by their
product. -/
noncomputable def forms (q : m.Coins) (z : Input X V Cm Jx) : Cell V Cm Jx → Form X (Wire V Cm Jx) :=
  form (m.wireTable q.2.2) z.1 fun i b => m.itemTable q.1.2 i (b.1 * b.2) + z.2 i b

/-- Step (ii): the two factors of each share. -/
noncomputable def prods (q : m.Coins) : T.share.J → Fin 2 → Table X := m.σ.prod q.1.1 (m.inputData q.2.2)

/-- The view of the reduction when the wires have the values `val`. Its aggregates do not depend on these values. -/
noncomputable def view (val : Wire V Cm Jx → Table X) (q : m.Coins) (z : Input X V Cm Jx) : T.View :=
  ((m.σ.pub q.1.1 (m.inputData q.2.2), m.sidePosts q.1.2 (m.prods q)), m.masked val (m.forms q z) q.2)

/-- The left or right mask K of a wire: the sum of the values of its boxes. -/
noncomputable def maskSum (k : ∀ κ, m.ν.Key κ) (x : Wire V Cm Jx) (a : Fin 2) : Table X :=
  ∑ j, m.ν.value _ (k (some (mask x a j)))

/-- Step (vi), the part of the identity that the reduction knows: the shares of side 0, the products of the two masks of
each wire, and the products of masks with the constant terms of forms. -/
noncomputable def knownTerms (q : m.Coins) (z : Input X V Cm Jx) : Table X :=
  ∑ o with T.share.side o = 0, m.prods q o 0 * m.prods q o 1 + ∑ x, m.maskSum q.2.1 x 0 * m.maskSum q.2.1 x 1 +
    ∑ x, ∑ a, m.maskSum q.2.1 x a * ∑ j, m.forms q z (some (mask x a.rev j)) none

/-- The table that the reduction sends to the distinguisher, for the guess `b`, the summand Y₀ = `u` and the cofactors
`ξ`. -/
noncomputable def table (b : F2) (u : Table X) (ξ : T.Letter → Table X) (q : m.Coins) (z : Input X V Cm Jx) :
    Table X :=
  m.knownTerms q z + u + ∑ l, Setting.letter (m.view 0 q z) l * ξ l + b • m.ν.value none (q.2.1 none)

/-- For fixed coins the forms are affine in the program and its selection tables. -/
private theorem isAffine_forms (q o u) : IsAffine fun z => m.forms q z o u := by
  obtain _ | i | ⟨g, a, j⟩ := o
  · exact .const _
  · simp only [forms, form, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact IsAffine.add (by fun_prop) (.sum _ fun b => .mul_table _ (by fun_prop))
  · exact .table_mul _ (by fun_prop)

/-- For fixed coins the products to be copied are affine in the program and its selection tables. -/
private theorem isAffine_debtData (q) : IsAffine fun z => m.debtData (m.forms q z) q.2.1 := by
  refine .prodMk (.pi fun ⟨⟨o, x⟩, j, _⟩ => ?_) (.const _)
  dsimp only
  split_ifs
  · exact .const _
  · cases o <;> dsimp only [known, Option.elim]
    exacts [.const _, .mul_table _ (m.isAffine_forms q _ _)]

/-- For fixed coins the output is affine in the program and its selection tables. They enter through the constant terms
of the forms and through the posts of the unknown terms. -/
theorem isAffine_table (b u ξ q) : IsAffine (m.table b u ξ q) := by
  have posts : IsAffine fun z d => m.μ.post d (q.2.2 d) (m.debtData (m.forms q z) q.2.1) :=
    .pi fun d => (m.μ.post_affine d (q.2.2 d)).isAffine.comp (m.isAffine_debtData q)
  have letter (l) : IsAffine fun z => Setting.letter (m.view 0 q z) l := by
    obtain l | l | l | l := l <;> dsimp only [Setting.letter, view, masked, Sum.elim_inl, Sum.elim_inr]
    exacts [.const _, by simpa only using (Board.tableAffine_total l).isAffine.comp posts, .const _, .const _]
  exact .add (.add (.add (.add (.const _) (.sum _ fun x => .sum _ fun a => .table_mul _
    (.sum _ fun j => m.isAffine_forms q _ _))) (.const _)) (.sum _ fun l => .mul_table _ (letter l))) (.const _)

/-! ## Windows -/

variable (good : T.Good)
include good

/-- The new factors at a wire are blind to their windows, by (New-windows). -/
theorem wireTable_mem (k x j a) : m.wireTable k x j a ∈ Bl (T.w.wire x j a) :=
  m.μ.merged_mem _ fun d e => let ⟨owed, e⟩ := Windows.owedWire_eq_some.1 e; e ▸ good.wire d j a owed

/-- The table to be encrypted at an item is blind to its window, by (New-windows). -/
theorem itemTable_mem (k i e) : m.itemTable k i e ∈ Bl (T.w.item i) :=
  m.χ.merged_mem _ fun o h => by
    obtain ⟨u, a, j⟩ := i
    obtain rfl : T.share.org o = u := congrArg Prod.fst h
    exact good.item o j a

/-- The data to be shared are valid. -/
theorem valid_inputData (k) : T.w.inputs.Valid (m.inputData k) :=
  ⟨fun _ => m.wireTable_mem good _ _ _ _, fun _ => m.wireTable_mem good _ _ _ _⟩

end Print

section Runs
variable {w : Windows X V Cm Jx} {rank : Gate V Cm Jx → ℕ} {κ : Coef X V Cm Jx} {c : V → F2}
  {val : Wire V Cm Jx → Table X} {out : Item V Cm → Table X} (runs : Runs w.item rank κ c val out)
  {p : Wire V Cm Jx → Cm → Fin 2 → Table X} {ct : Item V Cm → F2 × F2 → Table X}
include runs

omit [DecidableEq X] in
/-- The value of the form of an item is its active ciphertext plus the output of the program. -/
theorem Runs.eval_form_item (i) : Form.eval val (form p κ ct (some (.inl i))) = out i + ct i (liveAt c i.1) := by
  simp [form, Form.eval_lift, show val ∘ Sum.inl = inputValue c from funext runs.input, Form.eval_ind, runs.out_eq]

omit [DecidableEq X] in
/-- A gate is read only by the form of its own item and by the left forms of later gates of that item. -/
private theorem Runs.form_gate {o} {g} (h : form p κ ct (some o) (some (.inr g)) ≠ 0) :
    o = .inl g.1 ∨ ∃ g' j, o = .inr (g', 0, j) ∧ g.1 = g'.1 ∧ rank g < rank g' := by
  obtain i | ⟨g', a, j⟩ := o
  · have zero (b) : (Form.lift .inl (Form.ind i.1 b) : Form X (Wire V Cm Jx)) (some (.inr g)) = 0 :=
      Form.lift_apply_of_notMem _ (by simp)
    exact .inl (congrArg _ (runs.last_gate i g (by simpa [form, zero] using h)).symm)
  · have ne : κ.1 g' a (some (.inr g)) ≠ 0 := right_ne_zero_of_mul h
    obtain rfl : a = 0 := by_contra fun ha => ne (Fin.eq_one_of_ne_zero a ha ▸ runs.right_gate g' g)
    exact .inr ⟨g', j, rfl, runs.left_gate g' g ne⟩

omit [DecidableEq X] in
/-- Lemma 21.23: the known table of an idle term vanishes. -/
theorem Runs.known_idle (v₀ j₀) {d} (h : Idle rank d) (j) : known v₀ j₀ (form p κ ct) d j = 0 := by
  obtain ⟨g, a, j', g', rfl, le⟩ := h
  by_contra ne
  obtain e | ⟨_, _, e, -, lt⟩ := runs.form_gate (ct := ct) (o := .inr (g, a.rev, j)) ne
  · cases e
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj e)
    omega

omit [DecidableEq X] in
/-- Lemma 21.23: the known table of a term that is not owed vanishes. -/
theorem Runs.known_of_not_owed (v₀ j₀) {d} (h : ¬Windows.Owed d) (j) : known v₀ j₀ (form p κ ct) d j = 0 := by
  obtain ⟨_ | o, x⟩ := d
  · exact ite_eq_right fun e => h ⟨_, e.1⟩
  refine by_contra fun (ne : form p κ ct (Windows.partner o j) (some x) ≠ 0) => h (?_ : Windows.Owes o x)
  obtain ⟨u, a, _⟩ | ⟨g, a, _⟩ := o <;> obtain x | g' := x
  · trivial
  · obtain e | ⟨_, _, e, -⟩ := runs.form_gate ne
    · exact ⟨(congrArg (·.1) (Sum.inl.inj e)).symm, (congrArg (·.2.1) (Sum.inl.inj e)).symm⟩
    · cases e
  · by_contra ha
    obtain rfl := Fin.eq_one_of_ne_zero a ha
    exact ne ((congrArg (_ * ·) (runs.left_input g x)).trans (mul_zero _))
  · obtain e | ⟨_, _, e, same, -⟩ := runs.form_gate ne
    · cases e
    · obtain ⟨rfl, side⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact ⟨Fin.rev_eq_iff.1 (Prod.mk.inj side).1, same⟩

variable (hp : ∀ x j a, p x j a ∈ Bl (w.wire x j a)) (hct : ∀ i b, ct i b ∈ Bl (w.item i))
include hp hct

/-- Lemma 21.23: the coefficients of the form of a box are blind to the window of the box. -/
theorem Runs.form_mem (o u) : form p κ ct o u ∈ Bl (w.cell o) := by
  obtain _ | i | ⟨g, a, j⟩ := o
  · exact zero_mem _
  · simp only [form, Pi.add_apply, Finset.sum_apply, Form.lift, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply]
    refine add_mem (runs.last_mem i u) (sum_mem fun b _ => Bl.mul (hct i b) (sum_mem fun o _ => Bl.mul ?_ ?_))
    · obtain ⟨a, e⟩ := Form.exists_ind_eq (X := X) i.1 b o
      exact e ▸ Submodule.smul_mem _ _ one_mem_Bl
    · rw [Form.unit_apply]
      split_ifs
      exacts [one_mem_Bl, zero_mem _]
  · change p _ j a * _ ∈ Bl (ite _ _ _)
    split_ifs with h
    · rw [h, mul_comm]
      exact Bl.mul_inter (runs.left_mem g u) (hp _ j 0)
    · rw [Fin.eq_one_of_ne_zero a h]
      exact Bl.mul (hp _ j 1) (Bl.mono (runs.right_mem g u) (Finset.subset_univ _))

/-- Lemma 21.23: the value of the form of a box is blind to the window of the box, so the box can mask it. -/
theorem Runs.eval_form_mem (o) : Form.eval val (form p κ ct o) ∈ Bl (w.cell o) := by
  refine add_mem (runs.form_mem hp hct o _) (sum_mem ?_)
  rintro (u | g) -
  · exact Bl.mul (runs.form_mem hp hct o _) (runs.input u ▸ const_mem_Bl _)
  by_cases h : form p κ ct o (some (.inr g)) = 0
  · simp [h]
  refine Bl.mul (runs.form_mem hp hct o _) (Bl.mono (runs.gate_mem g) ?_)
  obtain _ | o := o
  · exact absurd rfl h
  obtain rfl | ⟨g', j, rfl, e, -⟩ := runs.form_gate h
  exacts [le_rfl, e ▸ Finset.inter_subset_left]

/-- Lemma 21.23: the summands of the known tables are blind to their windows. -/
theorem Runs.known_mem (v₀ j₀ d j) : known v₀ j₀ (form p κ ct) d j ∈ Bl (w.debts.win d j) := by
  obtain ⟨_ | o, x⟩ := d
  · change ite _ _ _ ∈ _
    split_ifs
    exacts [one_mem_Bl, zero_mem _]
  change form p κ ct (Windows.partner o j) (some x) ∈ Bl (ite _ _ _)
  split_ifs with owes
  · exact runs.form_mem hp hct _ _
  · exact (congrArg (· ∈ _) (runs.known_of_not_owed v₀ j₀ (d := (some o, x)) owes j)).mpr (zero_mem _)

end Runs

end Pke.IndependentFactors.Quad
