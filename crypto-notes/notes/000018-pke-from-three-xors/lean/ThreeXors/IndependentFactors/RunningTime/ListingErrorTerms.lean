import ThreeXors.IndependentFactors.RunningTime.ListingShiftCandidates
import ThreeXors.IndependentFactors.RunningTime.ShiftValidityTests

/-! # Listing the valid objects

The valid items, leaves, wires, batches, bins, terminals, unknown terms and roots of the reduction (Definition 26.21)
can be listed in polynomial time. In each case we list a larger set (`ListingShiftCandidates`) and keep the members that
pass the test (`ShiftValidityTests`). Roots and unknown terms are listed together, by induction on the pass
(`fewBefore`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time.ULedger

open Finset Pke.Keys Noise Shift Unif

variable {α : Type} {e : α → Unif.Tree} {S : α → Ledger} [∀ a, (S a).toSetting.IsCoded] (h : ULedger e S)
  {n : α → ℕ} {u : ∀ a, Use (S a).toSetting}
include h

/-- The index of a junta is computable. -/
private theorem index : PTime (ext e fun a => Sel (S a).toSetting) fun q => (S q.1).juntaIndex q.2 :=
  h.weaken.pay (Payee.ptime_sel .var)

/-- The key cores of a noise factor can be listed. -/
theorem fewKey {π : ∀ a, Plane (S a).p} {b : α → Bool} (hπ : PTime e π) (hb : PTime e b) :
    UFew e fun a => (S a).IsKey (π a) (b a) :=
  (h.setting.world.few_isCore h.setting.me hπ hb).of_imp (by ptime) fun _ _ v => v.core
theorem fewItem : UFew e fun a => (S a).IsItem :=
  (h.setting.few_roughItem h.index).of_imp (by ptime) fun _ _ v => v.rough
theorem fewLeaf : UFew e fun a => (S a).IsLeaf := by
  refine ((h.fewItem.prod h.setting.few_paths_le_depth).sum
    ((h.setting.few_roughJunta.prod ((UFew.univ (.const Frame)).prod (h.setting.palette.few_grids h.setting.me))).sum
      (h.setting.B.sized.few_factorContents.prod
        (.univ (h.setting.bits.prod (h.setting.cores.prod (.const Bool))))))).of_range
    (f := fun _ => Sum.elim (fun x => .tree x.1 x.2) (Sum.elim (fun x => .fin x.1 x.2.1 x.2.2)
      fun x => .lane x.1 x.2.1 x.2.2.1 x.2.2.2)) (by ptime) (by ptime) ?_
  rintro a (⟨i, β⟩ | ⟨s, g, x⟩ | ⟨x, v, lam, z⟩) hl
  exacts [⟨.inl (i, β), ⟨hl.1, hl.2.trans_le (S a).d₀_le⟩, rfl⟩,
    ⟨.inr (.inl (s, g, x)), ⟨hl.1, trivial, hl.2.valid_wt⟩, rfl⟩, ⟨.inr (.inr (x, v, lam, z)), ⟨hl, trivial⟩, rfl⟩]
theorem fewWire : UFew e fun a => (S a).IsWire := by
  refine ((h.fewItem.prod h.setting.few_paths_le_depth).sum (h.fewLeaf.sum (h.fewLeaf.prod ((UFew.le h.setting.E).prod
    (.univ (h.setting.vecs.prod h.setting.slotWires)))))).of_range
    (f := fun _ => Sum.elim (fun x => .node x.1 x.2) (Sum.elim .leaf fun x => .slot x.1 x.2.2.1 x.2.1 x.2.2.2))
    (by ptime) (by ptime) ?_
  rintro a (⟨i, β⟩ | l | ⟨l, b, n, w⟩) hg
  exacts [⟨.inl (i, β), ⟨hg.1, hg.2.le.trans (S a).d₀_le⟩, rfl⟩, ⟨.inr (.inl l), hg, rfl⟩,
    ⟨.inr (.inr (l, n, b, w)), ⟨hg.1, hg.2.2, trivial⟩, rfl⟩]
theorem fewBatch : UFew e fun a => (S a).IsUse :=
  let ⟨c, hc⟩ := h.setting.bounded
  (h.setting.few_roughBatch c).of_imp (by ptime) fun a _ v => (hc a).elim fun _ => v.rough

/-- The bins of a batch can be listed. -/
theorem fewBin (hu : PTime e u) (le : ∀ a, (u a).pass ≤ (S a).R) : UFew e fun a => (S a).IsTg (u a) :=
  (h.setting.few_roughBin h.index).of_imp (h.weaken.isTg hu.weaken .var fun q => le q.1) fun a _ v =>
    v.rough (Nat.le_succ_of_le (le a))

/-- The terminals can be listed. Their definition quantifies over all grades, but it is enough to try the grades of the
two tags. -/
theorem fewFinal : UFew e fun a => (S a).IsFinal := by
  have up := h.setting.weaken (ι := fun a => Final (S a).toSetting)
  have := (up.wD (Final.ptime_chain .var) up.R.succ fun _ => le_rfl).1
  refine ((UFew.univ h.setting.consts.fam).prod ((UFew.le h.setting.L₀).prod ((h.setting.few_roughUnknown h.index).prod
    ((UFew.univ (.const Frame)).prod (h.setting.palette.few_grids h.setting.me))))).of_range
    (f := fun _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩) (by ptime) ?_ fun _ φ v =>
      ⟨(φ.chain, φ.level, φ.pay, φ.g, φ.x),
        ⟨trivial, v.stage.le, v.pay.rough le_rfl, trivial, v.content.1.valid_wt⟩, rfl⟩
  refine PDec.congr (p := fun q : Σ a, Final (S a).toSetting => let S := S q.1; let φ : Final S.toSetting := q.2
    IsStage φ.chain φ.level ∧ S.IsPay φ.chain φ.level (S.R + 1) φ.pay ∧
    (S.L.Content S.me φ.chain (S.R + 1) φ.x ∧ S.L.Valid S.me (S.wD φ.chain (S.R + 1)) φ.x) ∧
    ∃ id < S.L.nI, S.Fits id φ.x ∧ ∃ z, S.Tagged id (S.unknownTag φ.pay z).dep φ.pay) (by ptime) fun q =>
      ⟨fun ⟨v1, v2, v3, id, dep, fits, tag⟩ => ⟨v1, v2, v3, id, fits.1, fits, ?_⟩,
        fun ⟨v1, v2, v3, id, _, fits, _, tag⟩ => ⟨v1, v2, v3, id, _, fits, tag⟩⟩
  by_cases none : ∀ z, ((S q.1).unknownTag q.2.pay z).len .inp = 0
  · exact ⟨true, fun z => ⟨(tag z).1, .inl (none z)⟩⟩
  · obtain ⟨z, hz⟩ := not_forall.1 none
    exact ⟨z, (tag z).2.resolve_left hz ▸ tag⟩

/-- It is decidable whether each term in a root of a normal form is a short term from the pool of its position. -/
private theorem pdec_terms_in_pools {N : ∀ a, List (Node (S a).toSetting)}
    {k : ∀ a, List ((S a).LitSet × RComp (S a).toSetting)} (hu : PTime e u) (hN : PTime e N) (hk : PTime e k) :
    PDec e fun a => ∀ j (_ : j < (k a).length) (_ : j < (N a).length),
      Fresh ((S a).renamingSets (u a) j (Node.cl (N a)[j]) fun _ => ∅).Own (3 * (S a).law.size + 6) (k a)[j].1 :=
  PDec.congr (p := fun a => ∀ j : Fin (k a).length, ∀ _ : j.1 < (N a).length,
    Fresh ((S a).renamingSets (u a) j (Node.cl (N a)[j.1]) fun _ => ∅).Own (3 * (S a).law.size + 6) (k a)[j.1].1)
    (by ptime [UCutWindows.renamingOwn, renSrc, renCode]) fun _ => ⟨fun v j => v j j.2, fun v j hj => v ⟨j, hj⟩⟩

section
variable {G : ∀ a, Root (S a).toSetting → Prop} (hG : UFew e G) {k : ℕ} (low : ∀ a r, G a r → r.depth ≤ k)
include hG low

/-- Being an unknown term with open vertices under `G` is decidable, for a listed set `G` of roots that nest boundedly
many renamings. -/
theorem pdec_debtIn {d : ∀ a, Debt (S a).toSetting} (hd : PTime e d) : PDec e fun a => (S a).DebtIn (G a) (d a) :=
  PDec.congr (p := fun a => (S a).IsHead (d a).1 ∧ (d a).2.map Node.cl = (d a).1.use.kind.TN ∧
    ∀ ν ∈ (d a).2, G a ν.1 ∧ (S a).Admits (d a).1.use ν.1 ∧ (S a).A.cset (d a).1.Y ⊆ (S a).win ν)
    (.and (by ptime) (.and (by ptime) (.ballList hd.snd (.and' (hG.weaken.dec PTime.var.fst) (.and (by ptime)
      (.subset (by ptime) (h.weaken.restrict.win PTime.var.restrict ⟨k, fun q => low _ _ q.2⟩)))))))
    fun _ => ⟨fun v => ⟨v.1, v.2, v.3⟩, fun v => ⟨v.1, v.2.1, v.2.2⟩⟩

/-- These unknown terms can be listed. -/
theorem fewDebtIn : UFew e fun a => (S a).DebtIn (G a) :=
  let ⟨c, hc⟩ := h.setting.bounded
  (h.setting.few_roughTermIn c h.index hG).of_imp (h.weaken.pdec_debtIn hG.weaken (fun q => low q.1) .var) fun a _ v =>
    (hc a).elim fun _ hc => v.rough hc fun _ => id

/-- So can the roots that a pass adds for them. -/
theorem fewNew (hn : PTime e n) : UFew e fun a => (S a).IsNew (G a) (n a) := by
  obtain ⟨c, hc⟩ := h.setting.bounded
  refine (h.setting.few_roughNew c h.index hG hn).of_imp ?_ fun a _ v => (hc a).elim fun _ hc => v.rough hc fun _ => id
  have debts := h.fewDebtIn hG low
  unfold Ledger.IsNew
  pcases
  case h6 => exact .and (by ptime) (debts.weaken.weaken.restrict.bex (by ptime))
  case h7 =>
    refine .and (by ptime) (.and' (debts.weaken.weaken.restrict.dec (by ptime)) (.and (by ptime) (.and (by ptime)
      (.and (h.weaken.weaken.restrict.restrict.near (by ptime) (by ptime) fun q => q.2.head.use.pass)
        (.and (by ptime) (h.weaken.weaken.restrict.restrict.pdec_terms_in_pools (by ptime) (by ptime) (by ptime)))))))
  all_goals ptime
end

/-- The roots that exist before a fixed pass `k` can be listed, by induction on `k`. -/
theorem fewBefore (k : ℕ) : UFew e fun a => (S a).Before k := by
  induction k with
  | zero =>
    obtain ⟨c, hc⟩ := h.setting.bounded
    exact (h.setting.few_roughBase c h.index).of_imp (h.weaken.isBase .var) fun a _ v => (hc a).elim fun _ => v.rough
  | succ k ih => exact ih.or (h.fewNew ih (fun _ _ => Ledger.Before.depth_le) (.const k))

/-- The same for a pass that is computed from the input. -/
theorem fewBefore_of (hn : PTime e n) (le : ∀ a, n a ≤ (S a).R + 1) : UFew e fun a => (S a).Before (n a) :=
  let ⟨k, bd⟩ := h.setting.low (·.R + 1) le
  UFew.constCases (R := fun a (i : Fin (k + 1)) => (S a).Before i) (i := fun a => ⟨n a, Nat.lt_succ_of_le (bd a)⟩)
    (fun i => h.fewBefore i) hn

/-- The unknown terms of a batch can be listed. -/
theorem fewDebt (hu : PTime e u) (le : ∀ a, (u a).pass ≤ (S a).R) :
    UFew e fun a d => (S a).IsDebt d ∧ d.1.use = u a :=
  let ⟨_, bd⟩ := h.setting.low (·.R) le
  ((h.fewDebtIn (h.fewBefore_of (Use.ptime_pass hu) fun a => Nat.le_succ_of_le (le a)) fun a _ v =>
    v.depth_le.trans (bd a)).filter (Q := fun a d => d.1.use = u a) (by ptime)).congr fun _ _ =>
      and_congr_left fun eq => by rw [← eq, Ledger.IsDebt]

/-- The window of a valid root is computable. -/
theorem rootWin_of {r : ∀ a, Root (S a).toSetting} (hr : PTime e r) (good : ∀ a, (S a).IsRoot (r a)) :
    PTime e fun a => (S a).rootWin (r a) := h.rootWin hr (h.setting.low (·.R + 1) fun a => (good a).depth_le)

end Pke.IndependentFactors.Time.ULedger
