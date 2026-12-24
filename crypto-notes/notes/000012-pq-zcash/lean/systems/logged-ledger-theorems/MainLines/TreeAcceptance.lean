import MainLines.MainTheorem
/-! V on trees, Cut, the existence of a rule for needed items, the work factors without collisions, the bound on the chance that a run is not open. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys
variable {S : Sys} (L : List (S.Ask × S.Ans))
/-- V accepts a tree: the local tests hold at every occurrence. -/
def Acc : S.Occ → Prop
  | .mk rc cnt kid => S.Local L (.mk rc cnt kid) ∧ ∀ c j, Acc (kid c j)
theorem acc_placed {tops} (h : ∀ z ∈ tops, Acc L z.1) {o p} (pl : Placed tops o p) : Acc L o ∧ S.Local L o := by
  have : Acc L o := by
    induction pl with
    | top m => exact h _ m
    | kid c j _ ih => exact ih.2 c j
  exact ⟨this, by cases o; exact this.1⟩
/-- o' is o with any set of node slots cut, at any depths. -/
inductive Cut : S.Occ → S.Occ → Prop
  | mk {rc cnt kid cnt' kid'} : (∀ c, cnt' c = cnt c ∨ (cnt' c = none ∧ ¬ S.leaf rc.id)) →
      (∀ c j j', j.val = j'.val → Cut (kid c j) (kid' c j')) → Cut (.mk rc cnt kid) (.mk rc cnt' kid')
theorem Cut.rc {o o' : S.Occ} (h : Cut o o') : o'.rc = o.rc := by cases h; rfl
theorem Cut.acc {o o' : S.Occ} (h : Cut o o') : Acc L o → Acc L o' := by
  induction h with
  | @mk rc cnt kid cnt' kid' h1 h2 ih =>
    rintro ⟨⟨a1, a2, a3, a4⟩, k⟩
    have same : ∀ c, cnt' c = cnt c → (Occ.mk rc cnt' kid').content c = (Occ.mk rc cnt kid).content c := fun c e => by
      have : (List.ofFn fun j => (kid' c j).rc) = List.ofFn fun j => (kid c j).rc :=
        List.ext_getElem (by simp [e]) fun i _ _ => by simp only [List.getElem_ofFn]; exact (h2 c _ _ (by rfl)).rc
      simp only [Occ.content, this]
      exact congrArg (Option.map _) e
    refine ⟨⟨a1, a2, fun l => ⟨(same _ ((h1 _).resolve_right fun h => h.2 l)).trans (a3 l).1, fun c R hc =>
      (a3 l).2 c R ((same c ((h1 c).resolve_right fun h => h.2 l)).symm.trans hc)⟩, fun c R hR => ?_⟩,
      fun c j => ?_⟩
    · exact a4 c R ((same c ((h1 c).resolve_right fun h => by simp [Occ.content, h.1] at hR)).symm.trans hR)
    · have lt := j.2
      have e := (h1 c).resolve_right fun h => by simp [h.1] at lt
      exact ih c ⟨j, e ▸ lt⟩ j rfl (k _ _)

/-- A rule for the needed items always exists. -/
theorem need_exists (t : Tree S.Ask S.Ans) (H : t.Run) (P : S.Item → Prop) (hP : ∀ a, P a → S.Fresh (t.qlog H) a.rc) :
    ∃ N : Finset S.Item, (∀ a ∈ N, P a) ∧ (∀ a ∈ N, ∀ a' ∈ N, a.rc.q 0 = a'.rc.q 0 → a.c = a'.c → a = a') ∧
      ∀ a, P a → ∃ a' ∈ N, a'.rc.q 0 = a.rc.q 0 ∧ a'.c = a.c := by
  let pick : S.Qry → S.Sl → Option S.Item := fun q c => if h : ∃ a, P a ∧ a.rc.q 0 = q ∧ a.c = c then some h.choose else none
  have sp : ∀ q c a, pick q c = some a → P a ∧ a.rc.q 0 = q ∧ a.c = c := fun q c a h => by
    simp only [pick] at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec
  refine ⟨univ.biUnion fun x : t.Fork × S.Sl => (pick (t.qry x.1).1 x.2).toFinset, fun a h => ?_, fun a h a' h' e1 e2 => ?_,
    fun a h => ?_⟩
  · obtain ⟨x, -, h⟩ := mem_biUnion.mp h; exact (sp _ _ a (by simpa using h)).1
  · obtain ⟨x, -, h⟩ := mem_biUnion.mp h
    obtain ⟨x', -, h'⟩ := mem_biUnion.mp h'
    simp only [Option.mem_toFinset, Option.mem_def] at h h'
    rw [← (sp _ _ _ h).2.1, ← (sp _ _ _ h).2.2, e1, e2, (sp _ _ _ h').2.1, (sp _ _ _ h').2.2, h'] at h
    exact (Option.some.inj h).symm
  · obtain ⟨b, hb⟩ := hP a h
    obtain ⟨e, -, he⟩ := List.mem_map.mp hb
    have ex : ∃ a', P a' ∧ a'.rc.q 0 = a.rc.q 0 ∧ a'.c = a.c := ⟨a, h, rfl, rfl⟩
    refine ⟨ex.choose, mem_biUnion.mpr ⟨(e.1, a.c), mem_univ _, ?_⟩, ex.choose_spec.2⟩
    simp only [Option.mem_toFinset, Option.mem_def, (Prod.mk.inj he).1, pick, dif_pos ex]

namespace Main
variable (M : Main S) (ok : S.OK)
/-- Without collisions the work factors hold. -/
theorem work_of_inj {T N : ℝ} (hD : ∀ id i, Function.Injective (S.D id i)) (hh : Function.Injective S.h) (TW : 0 ≤ T / S.W') :
    M.Work T N := by
  have n1 : ∀ ω tp a, ¬ M.DevWin ω tp a := fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.1 (hD _ _ h.2)
  have n2 : ∀ ω tp a, ¬ M.ColWin ω tp a := fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h.1 (hh h.2)
  exact ⟨by simp only [ind_neg (n1 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    by simp only [ind_neg (n2 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    (Law.P_mono _ fun _ ⟨_, _, _, _, _, _, h⟩ => h.1 (hD _ _ h.2)).trans ((Law.P_false _).trans_le (mul_nonneg TW
      (add_nonneg zero_le_one (Law.E_nonneg _ fun _ => sum_nonneg fun _ _ => rc_nonneg _ _))))⟩
theorem not_open (Q T : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (hT : ∀ s, #(M.flds s) ≤ T) (QT : Q ≤ T) {κ : ℝ}
    (hκ : M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) ≤ κ) : M.law.P (¬ M.Open ·) ≤ κ + 1.5 * Q * T / Fintype.card S.Link :=
  (Law.P_mono _ fun H h => by unfold Open at h; tauto).trans ((Law.P_or _ _ _).trans (add_le_add hκ (M.clash_prob Q T hQ hT QT)))
end Main
end TapeTheorems.CompiledLine
