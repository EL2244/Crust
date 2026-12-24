import Vrf.Vole.Sound.Proof.Game
import Vrf.Vole.Rounds.Proof.Shares
/-! # One call wins the game on tables rarely -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Gadget Shape Rounds Function Fintype
open scoped ENNReal

theorem chance_unif {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : chance (unif α) E = portion E := by
  rw [chance_eq, mean_unif, portion, ENNReal.toReal_div, Nat.card_eq_fintype_card, Fintype.card_subtype, ENNReal.toReal_natCast]
  congr 1
  simp only [ind, Finset.sum_boole, ENNReal.toReal_natCast]
theorem chance_mono {α : Type} {p : PMF α} {E E' : α → Prop} (h : ∀ a ∈ p.support, E a → E' a) : chance p E ≤ chance p E' := by
  rw [chance_eq, chance_eq]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ h)
theorem chance_or {α : Type} (p : PMF α) (E E' : α → Prop) : chance p (fun a => E a ∨ E' a) ≤ chance p E + chance p E' := by
  simp only [chance_eq]
  rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩) (mean_ind_or_le _ _ _)
theorem chance_none {α : Type} {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, ¬ E a) : chance p E = 0 := by
  rw [chance_eq, (mean_ind_eq_zero _ _).2 h]; rfl
theorem chance_point {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (a : α) :
    chance (unif α) (· = a) = 1 / card α ∧ chance (unif (α × β)) (·.1 = a) = 1 / card α := by
  have : mean (unif α) (fun x => ind (x = a)) = (card α : ℝ≥0∞)⁻¹ := by rw [mean_ind_eq, unif_apply]
  simp [chance_eq, mean_unif_prod, this, mean_const]
section Reveal
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {T : Table V}
theorem mean_first {c : Z} (h : T c = none) (l : List Z) {F : Table V → ℝ≥0∞} {F' : V c → ℝ≥0∞}
    (e : ∀ v, mean (reveal ν l (update T c (some v))) F ≤ F' v) : mean (reveal ν (c :: l) T) F ≤ mean (ν c) F' := by
  rw [reveal_cons, ro_none ν h, mean_bind, mean_map]; exact mean_mono _ fun v _ => e v
theorem chance_first {c : Z} (h : T c = none) (l : List Z) (E : V c → Prop) :
    chance (reveal ν (c :: l) T) (fun T' => ∃ v, T' c = some v ∧ E v) ≤ chance (ν c) E := by
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_first h l fun v => mean_le _ fun T' m => ind_mono ?_)
  rintro ⟨w, a, b⟩
  rw [(mem_reveal m).1 c v (update_self ..)] at a; cases a; exact b
theorem chance_pair {c c' : Z} (n : c' ≠ c) (h : T c = none) (h' : T c' = none) (E : V c × V c' → Prop) :
    mean (reveal ν [c, c'] T) (fun T' => ind (∃ v v', T' c = some v ∧ T' c' = some v' ∧ E (v, v'))) ≤
      mean (ν c) fun v => mean (ν c') fun v' => ind (E (v, v')) := by
  refine mean_first h _ fun v => mean_first (by rwa [update_of_ne n]) _ fun v' => ?_
  rw [reveal_nil, mean_pure]
  refine ind_mono ?_
  rintro ⟨w, w', a, b, e⟩
  rw [update_of_ne n.symm, update_self] at a; rw [update_self] at b
  cases a; cases b; exact e
end Reveal

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {μ : Ending X}
def _root_.Vrf.Vole.Space.sizes (X : Space (S := S)) : Sizes := { X with covers := false }
/-- With one hash, each challenge has its share of the counters that pass. -/
theorem one_le {k} (e : Fin X.num ≃ Fin k × S.Chal) (A : Set (Point S)) (φ a a0) :
    portion (fun y : Fin X.den × S.Chal => y.1.val < X.num ∧ LuckyLast A φ a a0 ((Ending.one k e).chal y)) ≤
      max 2 (S.dm + 1) / card S.Chal * (X.num / X.den) := by
  have hk : X.num = k * card S.Chal := by simpa using card_congr e
  have c0 : (0 : ℝ) < card S.Chal := by exact_mod_cast card_pos
  by_cases h : (passLast A φ a a0).ncard ≤ max 2 (S.dm + 1)
  swap
  · rw [portion_eq, Math.frac_eq_zero fun y hy => h hy.2.2]; positivity
  rw [portion_eq]
  refine (Math.frac_fst fun y : Fin X.den => y.val < X.num ∧ LuckyLast A φ a a0 ((Ending.one k e).chal (y, 0))).trans_le
    ((frac_le_ncard (n := k * max 2 (S.dm + 1)) ?_).trans_eq ?_)
  · have := Set.ncard_le_ncard_of_injOn (s := {y : Fin X.den | y.val < X.num ∧ LuckyLast A φ a a0 ((Ending.one k e).chal (y, 0))})
      (fun y => if h : y.val < X.num then some (e ⟨y, h⟩) else none) (t := some '' (Set.univ ×ˢ passLast A φ a a0))
      (fun y hy => ⟨e ⟨y, hy.1⟩, ⟨trivial, (congrArg (· ∈ _) (dif_pos hy.1)).mp hy.2.1⟩, by rw [dif_pos hy.1]⟩) fun y hy y' hy' p => by
        simp only [dif_pos hy.1, dif_pos hy'.1, Option.some.injEq, e.apply_eq_iff_eq, Fin.mk.injEq] at p; exact Fin.ext p
    rw [Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this.trans (Nat.mul_le_mul_left _ h)
  · rw [hk, Fintype.card_fin]; push_cast; field_simp
/-- The points whose cells hold a challenge. -/
def isChal : Pt R X → Bool
  | .one _ | .second .. | .ask .. | .next .. | .chi _ | .third .. | .grind .. | .delta .. => true
  | _ => false
namespace Kit
variable (κ : Kit R X μ)
def Side : Pt R X → Prop | .label .. | .node .. => True | .leaf .. => ¬ κ.lc | _ => False
structure Fine (n δ γ : ℝ) : Prop where
  named : κ.Named
  side : ∀ σ f, ∀ z ∈ κ.extra σ f, κ.Side z
  few : ∀ T σ f, (κ.P T σ f).ncard ≤ n
  cap : ∀ T T', Grows T T' → κ.cap T' → κ.cap T
  still : ∀ T z, κ.Ready T → T z = none → chance (reveal Pt.law (κ.cell z) T) (fun T' => κ.cap T' ∧ ¬ κ.Still T T') ≤ δ
  (salts : κ.hs → 1 / card X.Salt ≤ γ) (digests : 1 / card X.D ≤ γ) (coms : κ.lc → 1 / card S.Com ≤ γ)
variable {κ} {n δ γ ε : ℝ} {D : R.Doom ε} {T : Tb R X}
theorem Side.cell {z} (h : κ.Side z) : κ.cell z = [z] := by cases z <;> first | rfl | exact h.elim
theorem Side.loose {z} (h : κ.Side z) : κ.links.Loose z := by
  cases z <;> first | exact h.elim | exact ⟨rfl, fun _ => rfl⟩ | exact ⟨rfl, fun _ => if_neg h⟩
theorem self (z) : z ∈ κ.cell z := by cases z <;> simp [cell]
namespace Fine
variable (k : κ.Fine n δ γ)
include k
theorem closed (z) : ∀ x ∈ κ.cell z, κ.cell x ⊆ κ.cell z := by
  intro x hx
  cases z with
  | first s σ f m =>
    rcases List.mem_append.1 hx with h | h
    · rw [(k.side _ _ _ h).cell]; simpa using hx
    · rw [List.mem_singleton.1 h]
  | _ => simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [cell]
theorem small (z) : ((κ.cell z).filter fun x => ¬ κ.links.Loose x).length ≤ 2 := by
  cases z with
  | first s σ f m =>
    rw [cell, List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by simpa using (k.side _ _ _ hx).loose]
    exact (List.length_filter_le ..).trans (by simp)
  | _ => exact (List.length_filter_le ..).trans (by simp [cell])
theorem spread (hγ : 0 ≤ γ) (z : Pt R X) (d) : chance (Pt.law z) (κ.head z · = some d) ≤ γ := by
  by_cases e : ∃ v, κ.head z v = some d
  swap
  · rw [chance_none fun v _ h => e ⟨v, h⟩]; exact hγ
  obtain ⟨v, e⟩ := e
  cases z with
  | salt s r =>
    by_cases h : κ.hs <;> simp only [head, h, if_true, if_false, reduceCtorEq, Option.some.injEq] at e ⊢
    subst e; simp only [Sum.inl.injEq]; exact (chance_point (β := Unit) v).1.le.trans (k.salts h)
  | leaf σ i j s =>
    by_cases h : κ.lc <;> simp only [head, h, if_true, if_false, reduceCtorEq, Option.some.injEq] at e ⊢
    subst e; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]; exact (chance_point v.1).2.le.trans (k.coms h)
  | first | second | next | third =>
    simp only [head, Option.some.injEq] at e ⊢
    subst e; simp only [Sum.inr.injEq, Sum.inl.injEq]; exact (chance_point (β := Unit) v).1.le.trans k.digests
  | _ => cases e
theorem cell_at {z z' : Pt R X} {v} (m : z' ∈ κ.cell z) (a : κ.At T D z' v) : ∃ l, κ.cell z = z' :: l := by
  cases z with
  | first s σ f m' =>
    rcases List.mem_append.1 m with h | h
    · have := k.side _ _ _ h; cases z' <;> first | exact a.elim | exact this.elim
    · cases List.mem_singleton.1 h; exact a.elim
  | _ => simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> first | exact ⟨_, rfl⟩ | exact a.elim
theorem cell_grind {z : Pt R X} {h i} (m : .grind h i ∈ κ.cell z) : κ.cell z = [.grind h i, .delta h i] := by
  cases z with
  | first s σ f m' =>
    rcases List.mem_append.1 m with h | h
    · exact (k.side _ _ _ h).elim
    · cases List.mem_singleton.1 h
  | _ => simp_all [cell]
variable (sh : Shares) (c : ¬ κ.links.Clash T)
include sh c
theorem at_rare (he : 0 ≤ roundErr S X.sizes n ε) (z : Pt R X) : chance (Pt.law z) (κ.At T D z) ≤ roundErr S X.sizes n ε := by
  by_cases e : ∃ v, κ.At T D z v
  swap
  · rw [chance_none fun v _ h => e ⟨v, h⟩]; exact he
  obtain ⟨v, e⟩ := e
  cases z with
  | one h =>
    obtain ⟨x, a, -⟩ := e
    have := (sh S R ε n D x.s x.m _ ∅ [] 0 0 0 X.sizes (k.few T x.σ x.f)).2.2.2.2.2
    refine le_trans (chance_mono ?_) ((chance_unif _).le.trans (le_trans ((le_max_left _ _).trans (le_max_left _ _)) this))
    rintro v - ⟨x', a', b⟩; cases a.unique k.named c a'; exact b
  | ask j h =>
    obtain ⟨r, y, l, -, a, -⟩ := e
    have := (sh S R ε n D y.s y.m _ (κ.A T y) l 0 0 0 X.sizes (k.few T y.σ y.f)).2.2.2.2.2
    refine le_trans (chance_mono ?_) ((chance_unif _).le.trans (le_trans ((le_max_right _ _).trans (le_max_left _ _)) this))
    rintro v - ⟨r', y', l', -, a', b⟩; obtain ⟨rfl, rfl, rfl⟩ := a.unique k.named c a'; exact b
  | chi h =>
    obtain ⟨y, l, a, -⟩ := e
    have := (sh S R ε n D y.s y.m _ (κ.A T y) l 0 0 0 X.sizes (k.few T y.σ y.f)).2.2.2.2.2
    refine le_trans (chance_mono ?_) ((chance_unif _).le.trans (le_trans ((le_max_left _ _).trans (le_max_right _ _)) this))
    rintro v - ⟨y', l', a', b⟩; obtain ⟨-, rfl, rfl⟩ := a.unique k.named c a'; exact b
  | _ => exact e.elim
theorem last_rare (he : 0 ≤ roundErr S X.sizes n ε) (D : R.Doom ε) (h : X.D) :
    chance (unif (Fin X.den × S.Chal)) (κ.AtLast T h) ≤ roundErr S X.sizes n ε := by
  by_cases e : ∃ v, κ.AtLast T h v
  swap
  · rw [chance_none fun v _ h => e ⟨v, h⟩]; exact he
  obtain ⟨v, -, y, h', l, χ, a, a0, b, d, e, -⟩ := e
  have := (sh S R ε n D y.s y.m _ (κ.A T y) l (R.batch y.s y.m l χ) a a0 X.sizes (k.few T y.σ y.f)).2.2.2.2.2
  refine le_trans (chance_mono (E' := fun v => v.1.val < X.num ∧ LuckyLast (κ.A T y) (R.batch y.s y.m l χ) a a0 (μ.chal v)) ?_)
    ((chance_unif _).le.trans ?_)
  · rintro v - ⟨p, y', h'', l', χ', a', a0', b', d', e', f⟩
    obtain ⟨rfl, rfl, rfl⟩ := e.unique c e'
    obtain ⟨-, rfl, rfl⟩ := b.unique k.named c b'
    cases d.unique d'
    exact ⟨p, f⟩
  · cases μ
    iterate 2 exact le_trans ((le_max_right _ _).trans (le_max_right _ _)) this
    all_goals exact (one_le ..).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem rare_at (he : 0 ≤ roundErr S X.sizes n ε) (z) (rd : κ.Ready T) (nw : ¬ (κ.game D).Won T) (hz : T z = none) :
    chance (reveal Pt.law (κ.cell z) T) (fun T' => (κ.game D).Won T' ∧ ¬ κ.links.Clash T' ∧
      κ.links.Quiet ((κ.cell z).toFinset.biUnion names) T T') ≤ (if isChal z then roundErr S X.sizes n ε else 0) + δ := by
  let E (T' : Tb R X) : Prop := (∃ z' ∈ κ.cell z, T z' = none ∧ ∃ v, T' z' = some v ∧ κ.At T D z' v) ∨
    ∃ h i, .grind h i ∈ κ.cell z ∧ T (.grind h i) = none ∧ ∃ v v', T' (.grind h i) = some v ∧ T' (.delta h i) = some v' ∧ κ.AtLast T h (v, v')
  refine le_trans (chance_mono (E' := fun T' => E T' ∨ κ.cap T' ∧ ¬ κ.Still T T') ?_)
    ((chance_or _ _ _).trans (add_le_add ?_ (k.still T z rd hz)))
  · rintro T' m ⟨⟨cp, lk⟩, -, q⟩
    by_cases s : κ.Still T T'
    swap
    · exact .inr ⟨cp, s⟩
    obtain ⟨g, -, out⟩ := mem_reveal m
    have nl : ¬ κ.Luck T D := fun l => nw ⟨k.cap _ _ g cp, l⟩
    have new : ∀ {x v}, T x = none → T' x = some v → x ∈ κ.cell z ∧ κ.links.Quiet (names x) T T' := fun {x v} a b =>
      have i : x ∈ κ.cell z := by_contra fun o => by rw [out x o, a] at b; cases b
      ⟨i, q.subset fun d hd => Finset.mem_biUnion.2 ⟨x, List.mem_toFinset.2 i, hd⟩⟩
    left
    rcases lk with ⟨x, v, a, b⟩ | ⟨h, i, v, v', a, a', b⟩
    · by_cases o : T x = none
      · exact .inl ⟨x, (new o a).1, o, v, a, b.back k.named rd s (new o a).2⟩
      · exact (nl (.inl ⟨x, v, old g o a, b.back k.named rd s (q.names o)⟩)).elim
    · by_cases o : T (.grind h i) = none
      · exact .inr ⟨h, i, (new o a).1, o, v, v', a, a', b.back k.named rd s (new o a).2⟩
      · exact (nl (.inr ⟨h, i, v, v', old g o a, old g (rd _ o _ (.tail _ (.head _))) a', b.back k.named rd s (q.names o)⟩)).elim
  show chance (reveal Pt.law (κ.cell z) T) E ≤ _
  split
  swap
  · refine (chance_none ?_).le
    rintro T' - (⟨x, m, -, v, -, b⟩ | ⟨h, i, m, -⟩)
    · obtain ⟨l, e⟩ := k.cell_at m b
      cases z <;> first | exact ‹¬ _› rfl | (cases e; exact b.elim) | skip
      rcases List.mem_append.1 m with h | h
      · have := k.side _ _ _ h; cases x <;> first | exact b.elim | exact this.elim
      · cases List.mem_singleton.1 h; exact b.elim
    · have e := k.cell_grind m
      cases z <;> first | exact ‹¬ _› rfl | cases e | skip
      rcases List.mem_append.1 m with h | h
      exacts [(k.side _ _ _ h).elim, nomatch List.mem_singleton.1 h]
  by_cases hg : ∃ h i, .grind h i ∈ κ.cell z ∧ T (.grind h i) = none
  · obtain ⟨h, i, m, o⟩ := hg
    have e := k.cell_grind m
    have o' : T (.delta h i) = none := by_contra fun o' => rd _ o' _ (.head _) o
    refine le_trans (chance_mono (E' := fun T' => ∃ v v', T' (.grind h i) = some v ∧ T' (.delta h i) = some v' ∧
      κ.AtLast T h (v, v')) ?_) (chance_le_of_mean he ?_)
    · rintro T' - (⟨x, m', -, v, -, b⟩ | ⟨h', i', m', -, b⟩)
      · obtain ⟨l, e'⟩ := k.cell_at m' b
        cases e.symm.trans e'; exact b.elim
      · cases e.symm.trans (k.cell_grind m'); exact b
    · rw [e]
      exact (chance_pair (by simp) o o' (κ.AtLast T h)).trans ((mean_unif_prod _).ge.trans
        (mean_le_of_chance (k.last_rare sh c he D h)))
  obtain ⟨x, l, e⟩ : ∃ x l, κ.cell z = x :: l := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (self z))
  by_cases o : T x = none
  · refine le_trans (chance_mono ?_) ((e ▸ chance_first o l (κ.At T D x)).trans (k.at_rare sh c he x))
    rintro T' - (⟨x', m', -, v, a, b⟩ | ⟨h', i', m', o', -⟩)
    · obtain ⟨l', e'⟩ := k.cell_at m' b
      cases e.symm.trans e'; exact ⟨v, a, b⟩
    · exact (hg ⟨_, _, m', o'⟩).elim
  · rw [chance_none]; · exact he
    rintro T' - (⟨x', m', o', v, a, b⟩ | ⟨h', i', m', o', -⟩)
    · obtain ⟨l', e'⟩ := k.cell_at m' b
      cases e.symm.trans e'; exact o o'
    · exact hg ⟨_, _, m', o'⟩
omit c in
theorem ok (hγ : 0 ≤ γ) (he : 0 ≤ roundErr S X.sizes n ε) : (κ.game D).Ok Pt.law (roundErr S X.sizes n ε + δ) γ 1 2 where
  spread := k.spread hγ
  few z := by cases z <;> simp [game, links, names]
  self := self
  closed := k.closed
  small := k.small
  start := by rintro ⟨-, ⟨_, _, a, -⟩ | ⟨_, _, _, _, a, -⟩⟩ <;> cases a
  rare T z rd c nw hz := (k.rare_at sh c he z rd nw hz).trans (add_le_add_left (by split; exacts [le_rfl, he]) _)
end Fine
end Kit
end Vrf.Vole.Sound
