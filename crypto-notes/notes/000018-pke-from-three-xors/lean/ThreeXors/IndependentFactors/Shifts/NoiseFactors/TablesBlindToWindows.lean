import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesFromSeeds

/-! # The tables are blind to their windows

Lemma 25.13(a), (b) and (d). Every table of the noise factors is blind to its window, so the data of all gadgets are
valid. The aggregates are affine functions of the coefficients of the programs (`tableAffine_letter`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {X : Type} [Fintype X] [DecidableEq X] {T : Setting X} {s : ℕ} {ε : ℝ}

/-- The value at the tail of an edge is blind to the window of the site of the edge. -/
theorem Setting.Runs.tailVal_mem {c rv live tab val} (runs : Setting.Runs (T := T) c rv live tab val) (good : T.Good)
    (v : T.Pair) : Setting.tailVal val v ∈ Bl (T.tagWin v.1) := by
  unfold Setting.tailVal
  rcases e : T.next v.1 v.2 with _ | σ
  exacts [one_mem_Bl, Bl.mono (runs.val_mem σ) (good.next_win _ _ _ e)]

namespace Print
variable (m : Print T s ε)

/-- A link table is blind to its window. -/
theorem root_mem (k r) : m.root k r ∈ Bl (T.pWin r) := m.p_mem r _

/-- The value of a box is blind to its window. -/
theorem cell_mem (good : T.Good) (k κ) : m.cell k κ ∈ Bl (T.cellWin κ) := good.cell κ ▸ m.ν.value_mem κ _

/-- The new factors of (G3) are blind to the windows of their edge name. -/
theorem out₂_mem (good : T.Good) (k v lam a) : m.out₂ k v lam a ∈ Bl (T.hwin (.inl v) lam a) :=
  Bl.mono (m.μ₂.out_mem _ _ _ _) (good.second v lam a)

/-- The merged factors of (G5) are blind to the windows of their input name. -/
theorem out₃_mem (good : T.Good) (k u β lam a) : m.out₃ k u β lam a ∈ Bl (T.hwin (.inr u) lam a) :=
  m.μ₃.merged_mem _ fun j hj => (Prod.mk.inj hj).1 ▸ good.third j lam a

/-- The candidates are blind to the windows of their input name. -/
theorem item_mem (good : T.Good) (k u β lam a) : m.item k u β lam a ∈ Bl (T.hwin (.inr u) lam a) := by
  cases a
  exacts [m.root_mem k (.inr (u, lam, β)), m.out₃_mem good k u β lam true]

/-- The post of a link is blind to the window of the link. -/
theorem linkPost_mem (good : T.Good) (k r) : m.linkPost k r ∈ Bl (T.pWin r) := by
  refine add_mem (m.root_mem k r) ?_
  cases r
  exacts [m.out₂_mem good k _ _ _, m.out₃_mem good k _ _ _ _]

/-- The planted tables are blind to the windows of their names. On side 1 of an edge name this is the purpose of the
helper tag, which keeps that window inside the window of the site. -/
theorem hat_mem (good : T.Good) (k c) {val : T.Vals} (hval : ∀ v, Setting.tailVal val v ∈ Bl (T.tagWin v.1))
    (n lam a) : m.hat k c val n lam a ∈ Bl (T.hwin n lam a) := by
  rcases n with v | u
  · cases a
    exacts [Submodule.smul_mem _ _ (m.root_mem k (.inl (v, lam))),
      Bl.mul (Bl.mono (hval v) (good.hwin_tag v lam)) (m.out₂_mem good k _ _ _)]
  · exact m.item_mem good k _ _ _ _

/-- The known table of an unknown term is blind to its window. -/
theorem debtTable_mem (good : T.Good) (k) {tab : T.Tabs} (htab : ∀ σ e, tab σ e ∈ Bl (T.tagWin σ)) (d be) :
    m.debtTable k tab d be ∈ Bl (T.debts.win d be) := by
  rcases d with ⟨_ | _ | _ | _, e⟩ | _ | _ | _
  exacts [htab _ _, htab _ _, htab _ _, Bl.mul_inter (m.out₂_mem good k _ _ _) (htab _ _), m.root_mem k (.inl (_, _)),
    m.root_mem k (.inl (_, _)), one_mem_Bl]

/-- The data of (G2) are blind to their windows. -/
theorem valid_normData (good : T.Good) (k) {tab : T.Tabs} (htab : ∀ σ e, tab σ e ∈ Bl (T.tagWin σ)) :
    (T.debts.pairs T.opening).Valid (m.normData k tab) :=
  T.debts.valid_data m.ν (m.debtTable_mem good k htab) _

/-- The middle factors are blind to their windows. -/
theorem midTable_mem (good : T.Good) (k n c a) : m.midTable k n c a ∈ Bl (T.mid n c a) :=
  m.μ₁.merged_mem _ fun d hd => hd ▸ good.mid d c a

/-- The data of (G3) are blind to their windows. -/
theorem valid_pairData (good : T.Good) (k) : Pairs.Valid _ (m.pairData k) :=
  ⟨fun _ => m.midTable_mem good k _ _ _, fun _ => m.midTable_mem good k _ _ _⟩

/-- The data of (G4) are blind to their windows. -/
theorem valid_primData (good : T.Good) (k) : Pairs.Valid _ (m.primData k) :=
  ⟨fun _ => m.midTable_mem good k _ _ _, fun _ => m.midTable_mem good k _ _ _⟩

/-- The data of (G5) are blind to their windows. -/
theorem valid_sideData (good : T.Good) (k) : T.share.sides.Valid (m.sideData k) :=
  ⟨fun j => m.η.prod_mem _ _ (m.valid_primData good k) j 0, fun j => m.η.prod_mem _ _ (m.valid_primData good k) j 1⟩

/-- A known table contains at most one coefficient as a factor. -/
theorem tableAffine_debtTable (k d be) : TableAffine X fun tab => m.debtTable k tab d be := by
  have edge (σ e) : TableAffine X fun tab : T.Tabs => tab σ e := (TableAffine.id.apply σ).apply e
  rcases d with ⟨_ | _ | _ | _, e⟩ | _ | _ | _
  exacts [edge .., edge .., edge .., (edge ..).const_mul _, .const _, .const _, .const _]

/-- The data of (G2) depend on the coefficients only through the known tables in their left factors. -/
theorem tableAffine_normData (k) : TableAffine X (m.normData k) := by
  have left : TableAffine X fun tab => (m.normData k tab).1 := .pi fun i => by
    simpa [normData, Debts.data] using (m.tableAffine_debtTable k i.1 i.2.1).mul_const _
  convert ((TableAffine.linear (.inl _ _ _)).comp left).add (.const (0, (m.normData k 0).2)) using 2 with tab
  exact Prod.ext (add_zero _).symm (zero_add _).symm

/-- Lemma 25.13(d): for fixed keys the aggregates are affine in the coefficients. Only those of (G2) depend on them. -/
theorem tableAffine_letter (k) : TableAffine X (m.letter k) := by
  refine .pi ?_
  rintro (l | l | l)
  · exact .const _
  · exact (T.norm.tableAffine_total l).comp (.pi fun d => (m.μ₁.post_affine d _).comp (m.tableAffine_normData k))
  · exact .const _

end Print

end Pke.IndependentFactors.Lane
