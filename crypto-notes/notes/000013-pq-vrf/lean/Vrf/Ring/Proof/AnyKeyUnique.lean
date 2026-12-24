import Vrf.Ring.Proof.AnyKeyExtract
import Vrf.Ring.Proof.AnyKeyReal
/-! # Theorem 1, part 1 -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y B α : Type}

theorem mean_mean_ne_top {Ω : Type} (μ : PMF Ω) (p : Ω → PMF α) (E : Ω → α → Prop) :
    (mean μ fun ω => mean (p ω) fun a => ind (E ω a)) ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one _ _
/-- An event that a coupling splits into three. -/
theorem split_three {Ω β : Type} (μ : PMF Ω) {p : Ω → PMF α} {q : Ω → PMF β} {E : Ω → α → Prop} {E₁ E₂ E₃ : Ω → β → Prop}
    (h : ∀ ω, Lift (fun a b => E ω a → E₁ ω b ∨ E₂ ω b ∨ E₃ ω b) (p ω) (q ω)) :
    (mean μ fun ω => mean (p ω) fun a => ind (E ω a)).toReal ≤ (mean μ fun ω => mean (q ω) fun b => ind (E₁ ω b)).toReal +
      (mean μ fun ω => mean (q ω) fun b => ind (E₂ ω b)).toReal + (mean μ fun ω => mean (q ω) fun b => ind (E₃ ω b)).toReal := by
  rw [← ENNReal.toReal_add (mean_mean_ne_top _ _ _) (mean_mean_ne_top _ _ _), ← ENNReal.toReal_add
    (ENNReal.add_ne_top.2 ⟨mean_mean_ne_top _ _ _, mean_mean_ne_top _ _ _⟩) (mean_mean_ne_top _ _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨mean_mean_ne_top _ _ _, mean_mean_ne_top _ _ _⟩,
    mean_mean_ne_top _ _ _⟩) ?_
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun ω _ => ((h ω).event fun _ _ => id).trans ((mean_ind_or_le ..).trans ?_)
  rw [add_assoc]
  exact add_le_add_right (mean_ind_or_le ..) _

namespace Scheme
variable (S : Scheme W K X M V) [Fintype Y] [Nonempty Y] (β : PMF B) (L : Labeller S.F) (A : S.Owner Y B)
/-- Some extracted key has a public key outside its ring. -/
def Strays (l : List (S.Sub × S.Found)) : Prop := ∃ e ∈ l, ∃ f ∈ e.2.2, f.2.2 ∉ S.T.keys e.1.ring
/-- The event of the game `stray` at the output of `strayR`. -/
def StrayWin (ω : W.Ω) (l : List (S.Sub × S.Found)) : Prop := ∃ g p v,
  l.findSome? (fun u => u.2.2.bind fun f => if f.2.2 ∉ S.T.keys u.1.ring then some (u.1.ring, f.2.1, f.2.2) else none)
    = some (g, p, v) ∧ v ∉ S.T.keys g ∧ (S.T.opens ((S.T.root g).val ω) p v).val ω
theorem stray_eq : stray S.T (S.strayR β A) =
    (mean W.μ fun ω => mean (S.joint L (S.extracted β A) ω) fun r => ind (S.StrayWin ω r.1)).toReal := by
  rw [← S.closed_eq L _ S.StrayWin, stray, strayR]
  exact congrArg _ (funext fun ω => Law.map_bind ..)
omit [Fintype Y] [Nonempty Y] in
theorem strayWin {ω : W.Ω} {l : List (S.Sub × S.Found)} (hv : ∀ e ∈ l, ∀ f ∈ e.2.2, S.Valid ω e.1 f) (h : S.Strays l) :
    S.StrayWin ω l := by
  obtain ⟨e, he, f, hf, out⟩ := h
  unfold StrayWin
  generalize hr : l.findSome? _ = r
  cases r with
  | none =>
    have := List.findSome?_eq_none_iff.1 hr e he
    simp [show e.2.2 = some f from hf, out] at this
  | some r =>
    obtain ⟨e', he', k⟩ := List.exists_of_findSome?_eq_some hr
    obtain ⟨f', hf', k⟩ := Option.bind_eq_some_iff.1 k
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
    obtain ⟨out', rfl⟩ := k
    exact ⟨_, _, _, rfl, out', (hv e' he' f' hf').2.1⟩

/-- One key is the label of a listed public key and of the value. -/
def Labelled (u : S.Sub) (lab : Option X × V → Option (Option K)) : Prop :=
  ∃ pk ∈ S.T.keys u.ring, ∃ k, lab (none, pk) = some (some k) ∧ lab (some u.x, u.v) = some (some k)
theorem not_good : S.owned β L A (fun _ l s => ∃ u ∈ l, ¬ S.Labelled u.1 s.2.2.2) ≤
    S.Γ.simExt S.env (S.extR β A) + stray S.T (S.strayR β A) + com L (S.comR β A) := by
  rw [owned_eq, extR, simExt_eq S L, stray_eq S β L, com_law]
  simp only [comR, mean_lawWith_map, lawWith_inside, mean_map]
  refine split_three _ fun ω => (S.extract_lift L ω β A).mono fun r hr r' _ ⟨lab, hv, found⟩ ⟨u, hu, bad⟩ => ?_
  obtain ⟨-, sv, sk⟩ := S.real_shown β L ω A r hr u hu
  refine (found u hu).imp_right fun ⟨e, he, eu, hf⟩ => ?_
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
  by_cases out : f.2.2 ∈ S.T.keys e.1.ring
  · right
    obtain ⟨v1, -, v2⟩ := hv e he f hf
    obtain ⟨l1, h1⟩ := Option.isSome_iff_exists.1 (sk _ (eu ▸ out))
    obtain ⟨l2, h2⟩ := Option.isSome_iff_exists.1 sv
    by_cases i : l1 = some f.1
    · refine ⟨((some e.1.x, e.1.v), f.1), List.mem_flatMap.2 ⟨e, he, by simp [hf]⟩, v2, l2, by rw [← lab, eu, h2], fun j => ?_⟩
      exact bad ⟨_, eu ▸ out, f.1, i ▸ h1, j ▸ h2⟩
    · exact ⟨((none, f.2.2), f.1), List.mem_flatMap.2 ⟨e, he, by simp [hf]⟩, v1, l1, by rw [← lab, h1], i⟩
  · exact .inl (S.strayWin hv ⟨e, he, f, hf, out⟩)

/-- The event of the game `coll` at the output of `collR`. -/
def CollWin (ω : W.Ω) (l : List (S.Sub × S.Found)) : Prop := ∃ a k k',
  ((l.filterMap (·.2.2)).product (l.filterMap (·.2.2))).findSome?
    (fun g => if g.1.1 ≠ g.2.1 ∧ g.1.2.2 = g.2.2.2 then some (none, g.1.1, g.2.1) else none) = some (a, k, k') ∧
  k ≠ k' ∧ (S.F k a).val ω = (S.F k' a).val ω
theorem coll_eq : coll S.F (S.collR β A) =
    (mean W.μ fun ω => mean (S.joint L (S.extracted β A) ω) fun r => ind (S.CollWin ω r.1)).toReal := by
  rw [← S.closed_eq L _ S.CollWin, coll, collR]
  exact congrArg _ (funext fun ω => Law.map_bind ..)
omit [Fintype Y] [Nonempty Y] in
theorem collWin {ω : W.Ω} {l : List (S.Sub × S.Found)} (hv : ∀ e ∈ l, ∀ f ∈ e.2.2, S.Valid ω e.1 f) {e e' f f'} (he : e ∈ l)
    (he' : e' ∈ l) (hf : e.2.2 = some f) (hf' : e'.2.2 = some f') (ne : f.1 ≠ f'.1) (eq : f.2.2 = f'.2.2) : S.CollWin ω l := by
  unfold CollWin
  generalize hr : List.findSome? _ _ = r
  cases r with
  | none =>
    have := List.findSome?_eq_none_iff.1 hr (f, f')
      (List.pair_mem_product.2 ⟨List.mem_filterMap.2 ⟨e, he, hf⟩, List.mem_filterMap.2 ⟨e', he', hf'⟩⟩)
    simp [ne, eq] at this
  | some r =>
    obtain ⟨⟨g, g'⟩, hg, k⟩ := List.exists_of_findSome?_eq_some hr
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
    obtain ⟨⟨ne, eq⟩, rfl⟩ := k
    obtain ⟨⟨a, ha, i⟩, ⟨b, hb, j⟩⟩ := (List.pair_mem_product.1 hg).imp List.mem_filterMap.1 List.mem_filterMap.1
    exact ⟨_, _, _, rfl, ne, (hv a ha g i).1.trans (eq.trans (hv b hb g' j).1.symm)⟩
end Scheme

theorem unique : Unique := by
  intro W K X M V Y B _ _ S β L A
  refine le_trans ?_ (S.not_good β L A)
  rw [Scheme.wrong, S.owned_eq, S.owned_eq]
  refine ENNReal.toReal_mono (mean_mean_ne_top _ _ _) (mean_mono _ fun ω _ => mean_ind_mono _ fun r hr ⟨u, hu, bad⟩ => ?_)
  exact ⟨u, hu, fun ⟨pk, hp, k, h1, h2⟩ => bad pk hp ⟨k, h1, S.real_fit β L ω A r hr _ k h2⟩⟩

theorem few : Few := by
  intro W K X M V Y B _ _ S β A
  rw [Scheme.surplus, S.owned_eq, Scheme.extR, S.simExt_eq S.blank, S.stray_eq β S.blank, S.coll_eq β S.blank]
  refine split_three _ fun ω => (S.extract_lift _ ω β A).mono fun r _ r' _ ⟨_, hv, found⟩ ⟨x, l, sub, hx, lt⟩ => ?_
  by_contra no
  simp only [not_or] at no
  obtain ⟨n1, n2, n3⟩ := no
  have : ∀ v : (l.map (·.1.v)).toFinset, ∃ e ∈ r'.1, ∃ f, e.2.2 = some f ∧ e.1.x = x ∧ e.1.v = v ∧
      f.2.2 ∈ (l.flatMap fun u => S.T.keys u.1.ring).toFinset := fun v => by
    obtain ⟨u, hu, ev⟩ := List.mem_map.1 (List.mem_toFinset.1 v.2)
    obtain ⟨e, he, eu, hf⟩ := (found u (sub hu)).resolve_left n1
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
    refine ⟨e, he, f, hf, eu ▸ hx u hu, eu ▸ ev, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu, ?_⟩)⟩
    by_contra out
    exact n2 (S.strayWin hv ⟨e, he, f, hf, eu ▸ out⟩)
  choose e he f hf ex ev mem using this
  refine lt.not_ge ?_
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun v => ⟨_, mem v⟩) fun v v' i => Subtype.ext ?_
  have k : (f v).1 = (f v').1 := by
    by_contra ne
    exact n3 (S.collWin hv (he v) (he v') (hf v) (hf v') ne (congrArg Subtype.val i))
  rw [← ev v, ← ev v', ← (hv _ (he v) _ (hf v)).2.2, ← (hv _ (he v') _ (hf v')).2.2, k, ex, ex]

end Vrf.Ring
