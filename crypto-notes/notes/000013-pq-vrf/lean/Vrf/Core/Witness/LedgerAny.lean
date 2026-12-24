import Vrf.Core.Witness.Whole
import Vrf.Core.Statement.Ledger
/-! # The ledger: any ring, and gaps -/
noncomputable section
namespace Vrf.Core.Ledger
open Classical Common Function Pins Common.Hop
open Table (plant redraw mix merge keeps_whole Redraw redraw_join join lay)
open scoped ENNReal
set_option linter.unusedSectionVars false
section
variable {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] [Nonempty B] {_ : Fintype (A → B)}
theorem rare {T : A → B → Prop} {ε : ℝ≥0∞} (h : ∀ a, mean (unif B) (fun b => ind (T a b)) ≤ ε) :
    mean (unif (A → B)) (fun g => ind (∃ a, T a (g a))) ≤ Fintype.card A * ε := by
  refine (mean_ind_mono _ (E' := fun g => ∃ a ∈ (Finset.univ : Finset A), T a (g a)) fun g _ ⟨a, w⟩ => ⟨a, Finset.mem_univ _, w⟩).trans
    ((mean_ind_exists_le _ _ _).trans ((Finset.sum_le_sum (g := fun _ => ε) fun a _ => ?_).trans (by simp)))
  rw [redraw a]; simpa using h a
theorem meets (g' : A' → B) : mean (unif (A → B)) (fun g => ind (∃ a a', g a = g' a')) ≤
    Fintype.card A * (Fintype.card A' * (Fintype.card B : ℝ≥0∞)⁻¹) :=
  rare (T := fun _ b => ∃ a', b = g' a') fun _ =>
    (mean_ind_mono _ (E' := fun b => ∃ a ∈ (Finset.univ : Finset A'), b = g' a) fun g _ ⟨a, w⟩ => ⟨a, Finset.mem_univ _, w⟩).trans
      ((mean_ind_exists_le _ _ _).trans (by simp [mean_ind_eq]))
theorem twins : mean (unif (A → B)) (fun g => ind (¬ Injective g)) ≤ (Fintype.card A : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have one (u : A × A) : mean (unif (A → B)) (fun h => ind (h u.1 = h u.2 ∧ u.1 ≠ u.2)) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
    by_cases e : u.1 = u.2
    · simp [e]
    · rw [redraw u.1, mean_comm]
      refine mean_le _ fun h _ => (mean_ind_mono _ fun a _ i => ?_).trans ((mean_ind_eq _ (h u.2)).trans (unif_apply _)).le
      simpa [update_apply, Ne.symm e] using i.1
  refine (mean_ind_mono _ (E' := fun h => ∃ u ∈ (Finset.univ : Finset (A × A)), _) fun h _ a => ?_).trans
    ((mean_ind_exists_le _ _ _).trans ((Finset.sum_le_sum fun u _ => one u).trans (le_of_eq (by simp [sq]))))
  simp only [Injective, not_forall] at a; obtain ⟨k, k', e, n⟩ := a; exact ⟨(k, k'), Finset.mem_univ _, e, n⟩
end
variable {K C X M Y α β σ : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]

abbrev host (g : K → C) (f : K × X → Y) (z : Call K C X M Y) (L : Set (Line C X M Y)) := PMF.pure (step g f z L)
theorem env_law (p : Prog _ (Answer K C X M Y) Prop) : (env K C X M Y).law p True =
    mean (unif (K → C)) fun g => mean (unif (K × X → Y)) fun f => mean (lawWith (host g f) p ∅) fun r => ind r.1 := by
  rw [Env.law_true, ← mean_unif_prod fun ω : (K → C) × (K × X → Y) => mean (lawWith (host ω.1 ω.2) p ∅) fun r => ind r.1]
  refine (mean_map ..).trans (mean_congr _ fun ω _ => ?_)
  exact (congrArg (mean · _) (lawWith_abs (h := host ω.1 ω.2) (h' := (env K C X M Y).answer) (fun L => (ω, L))
    (fun _ _ => PMF.pure_map ..) p ∅).symm).trans (mean_map ..)
section
variable {g : K → C} {f : K × X → Y}
omit [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]
/-- Each line holds the output of a key of its ring. -/
def Sound (g : K → C) (f : K × X → Y) (L : Set (Line C X M Y)) : Prop := ∀ w ∈ L, ∃ k, g k ∈ w.1 ∧ w.2.2.2 = f (k, w.2.1)
theorem sound (p : Prog _ (Answer K C X M Y) α) {L} (h : Sound g f L) : ∀ r ∈ (lawWith (host g f) p L).support, Sound g f r.2 :=
  lawWith_inv (fun z L h r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rcases z with _ | _ | ⟨k, l, x, m⟩ | _ <;> try exact h
    simp only [step]; split_ifs with e
    exacts [fun w hw => hw.elim (fun u => u ▸ ⟨k, e, rfl⟩) (h w), h]) p h
def Sat (g : K → C) (f : K × X → Y) (P : α → Prop) (p : Prog _ (Answer K C X M Y) α) : Prop :=
  ∀ L, Sound g f L → ∀ r ∈ (lawWith (host g f) p L).support, P r.1
variable {P : α → Prop} {P' : β → Prop} {p : Prog _ (Answer K C X M Y) α}
theorem Sat.any (p : Prog _ (Answer K C X M Y) α) : Sat g f (fun _ => True) p := fun _ _ _ _ => trivial
theorem Sat.bind {k : α → Prog _ _ β} (h : Sat g f P p) (h' : ∀ a, P a → Sat g f P' (k a)) : Sat g f P' (p >>= k) := fun L s r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  exact h' _ (h L s x hx) _ (sound p s x hx) r hr
theorem Sat.pure {a : α} (e : P a) : Sat (M := M) g f P (pure a) := fun _ _ r hr => by rwa [mem_lawWith_pure.1 hr]
theorem Sat.map {k : α → β} (h : Sat g f P p) (h' : ∀ a, P a → P' (k a)) : Sat g f P' (k <$> p) := h.bind fun a u => .pure (h' a u)
theorem Sat.call {z : Call K C X M Y} {P : Answer K C X M Y z → Prop} (h : ∀ L, Sound g f L → P (step g f z L).1) :
    Sat g f P (ask z) := fun L s r hr => by
  rw [lawWith_call] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h L s
theorem Sat.each {n : ℕ} {k : Fin n → Prog _ (Answer K C X M Y) α} (h : ∀ i, Sat g f P (k i)) :
    Sat g f (fun v => ∀ i, P (v i)) (each n k) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a u => (ih fun i => h i.succ).bind fun v w => .pure (Fin.cases u w)
theorem Sat.none {l : List α} {k : α → Prog _ (Answer K C X M Y) Prop} (h : ∀ a, Sat g f Not (k a)) : Sat g f Not (anyOf l k) := by
  induction l with
  | nil => exact .pure id
  | cons a l ih => exact (h a).bind fun u hu => ih.bind fun w hw => .pure (not_or.2 ⟨hu, hw⟩)
theorem Sat.some {l : List α} {k : α → Prog _ (Answer K C X M Y) Prop} {a} (ha : a ∈ l) (h : Sat g f id (k a)) :
    Sat g f id (anyOf l k) := by
  induction ha with
  | head => exact h.bind fun u hu => (Sat.any _).bind fun w _ => .pure (.inl hu)
  | tail _ _ ih => exact (Sat.any _).bind fun u _ => ih.bind fun w hw => .pure (.inr hw)
theorem Sat.serve {Q : Type} {R : Q → Type} {I : σ → Prop} {H : (x : Q) → σ → Prog _ (Answer K C X M Y) (R x × σ)}
    (h : ∀ x s, I s → Sat g f (I ·.2) (H x s)) (p : Prog Q R α) {s} (hs : I s) : Sat g f (I ·.2) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact .pure hs
  | draw l k ih => exact (Sat.any (sample l)).bind fun b _ => ih b hs
  | ask x k ih => exact (h x s hs).bind fun r u => ih r.1 u
theorem first_sat (i : Injective g) (k x) {l} (hl : k ∈ l) : Sat g f (· = some (f (k, x))) (first K C X M Y (g k) x l) := by
  induction l with
  | nil => cases hl
  | cons k' l ih =>
    refine (Sat.call (P := (· = g k')) fun _ _ => rfl).bind fun u e => ?_
    subst e
    by_cases w : g k' = g k
    · rw [if_pos w, i w]; exact (Sat.call (P := (· = f (k, x))) fun _ _ => rfl).map fun _ e => congrArg _ e
    · rw [if_neg w]; exact ih ((List.mem_cons.1 hl).resolve_left fun u => w (u ▸ rfl))
end
variable {g : K → C} {f : K × X → Y}
theorem check_sat (c : (vrf K C X M Y).Claim) :
    Sat g f (fun v => ∀ y, v = some y → ∃ k, g k ∈ c.1 ∧ y = f (k, c.2.1)) ((vrf K C X M Y).check c) :=
  (Sat.call (z := .check c) (P := fun b : Bool => b → ∃ k, g k ∈ c.1 ∧ c.2.2.2 = f (k, c.2.1))
    fun _ s e => s c (of_decide_eq_true e)).map fun b h y e => by
      cases b
      · cases e
      · cases e; exact h rfl
theorem checks_sat (l : List (vrf K C X M Y).Claim) : Sat g f
    (fun v => ∀ y, some y ∈ v → ∃ c ∈ l, ∃ k, g k ∈ c.1 ∧ y = f (k, c.2.1)) (l.mapM (vrf K C X M Y).check) := by
  induction l with
  | nil => exact .pure fun _ h => nomatch h
  | cons c l ih =>
    rw [List.mapM_cons]
    exact (check_sat c).bind fun v hv => ih.bind fun w hw => .pure fun y h => (List.mem_cons.1 h).elim
      (fun e => ⟨c, .head _, hv y e.symm⟩) fun e => (hw y e).imp fun _ u => ⟨.tail _ u.1, u.2⟩
theorem le_bad {p : Prog _ (Answer K C X M Y) Prop} (B : (K → C) → (K × X → Y) → Prop) (H : ∀ g f, ¬ B g f → Sat g f Not p) :
    (env K C X M Y).law p True ≤ mean (unif (K → C)) fun g => mean (unif (K × X → Y)) fun f => ind (B g f) := by
  rw [env_law]
  refine mean_mono _ fun g _ => mean_mono _ fun f _ => mean_le _ fun r hr => ind_mono fun w => by_contra fun n => ?_
  exact H g f n ∅ (fun _ h => h.elim) r hr w
theorem le_clash {p : Prog _ (Answer K C X M Y) Prop} (H : ∀ g f, Injective g → Sat g f Not p) : (env K C X M Y).Pr p ≤ clash K C := by
  refine Env.pr_le_ofReal _ (by unfold clash; positivity) ((le_bad (fun g _ => ¬ Injective g) fun g f n => H g f (not_not.1 n)).trans ?_)
  simp only [mean_const]
  refine twins.trans (le_of_eq ?_)
  rw [clash, ENNReal.ofReal_div_of_pos (by simp [Fintype.card_pos])]; simp [div_eq_mul_inv]
def point : Call K C X M Y → K × X → Prop | .out k x, u | .prove k _ x _, u => u = (k, x) | _, _ => False
theorem late {T : X → Set Y} {ε : ℝ≥0∞} (hT : ∀ x, mean (unif Y) (fun y => ind (y ∈ T x)) ≤ ε) {p : Prog _ (Answer K C X M Y) α} {q : ℕ}
    (hp : Law.Calls (fun _ => true) p q) (O : K × X → Prop) (f₀ L) :
    mean (unif _) (fun f => mean (lawWith (host g (merge O f₀ f)) p L) fun r => ind (∃ w ∈ r.2, w.2.2.2 ∈ T w.2.1)) ≤
      ind ((∃ w ∈ L, w.2.2.2 ∈ T w.2.1) ∨ ∃ u, O u ∧ f₀ u ∈ T u.2) + q * ε := by
  induction p generalizing q O f₀ L with
  | ret a => exact mean_le _ fun _ _ => (mean_pure ..).le.trans ((ind_mono .inl).trans le_self_add)
  | draw d k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact mean_le _ fun a ha => ih a (hp a ha) O f₀ L
  | ask z k ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp.1
    let O' u := O u ∨ point z u
    have m (t s : K × X → Y) : merge O f₀ (merge O' t s) = merge O' (merge O f₀ t) s := funext fun x => by
      simp only [merge, O']; split_ifs <;> simp_all
    have e (t s : K × X → Y) : step g (merge O' t s) z L = step g t z L := by cases z <;> simp [step, merge, O', point]
    have b : mean (unif (K × X → Y)) (fun t => ind (∃ u, point z u ∧ t u ∈ T u.2)) ≤ ε := by
      rcases z with _ | ⟨j, x⟩ | ⟨j, _, x, _⟩ | _ <;> simp only [point, false_and, exists_false, ind_neg not_false, mean_const, zero_le, exists_eq_left]
      all_goals rw [redraw (j, x)]; simpa using hT x
    rw [mix O']
    simp only [lawWith, mean_bind, mean_pure, m, e]
    refine (mean_mono _ fun t _ => (ih _ (hp.2 _) O' (merge O f₀ t) _).trans (add_le_add_left ((ind_mono
      (p' := ((∃ w ∈ L, w.2.2.2 ∈ T w.2.1) ∨ ∃ u, O u ∧ f₀ u ∈ T u.2) ∨ ∃ u, point z u ∧ t u ∈ T u.2) ?_).trans (ind_or_le ..)) _)).trans ?_
    · have one (u) (h : O' u) (w : merge O f₀ t u ∈ T u.2) : (∃ u, O u ∧ f₀ u ∈ T u.2) ∨ ∃ u, point z u ∧ t u ∈ T u.2 := by
        by_cases o : O u
        · exact .inl ⟨u, o, by simpa [merge, o] using w⟩
        · exact .inr ⟨u, h.resolve_left o, by simpa [merge, o] using w⟩
      rintro (⟨w, hw, h⟩ | ⟨u, h, w⟩)
      · rcases z with _ | _ | ⟨j, l, x, m'⟩ | _ <;> try exact .inl (.inl ⟨w, hw, h⟩)
        simp only [step] at hw; split_ifs at hw
        · rcases hw with rfl | hw
          exacts [(one (j, x) (.inr rfl) h).imp_left .inr, .inl (.inl ⟨w, hw, h⟩)]
        · exact .inl (.inl ⟨w, hw, h⟩)
      · exact (one u h w).imp_left .inr
    · rw [mean_add_const, mean_add, mean_const]
      exact (add_le_add_left (add_le_add_right b _) _).trans (le_of_eq (by simp [add_mul]; ring))
theorem mass_le {T : Set Y} {ε : ℝ} (h : mass (unif Y) T ≤ ε) : mean (unif Y) (fun y => ind (y ∈ T)) ≤ .ofReal ε :=
  (mean_ind _ _).le.trans ((ENNReal.ofReal_toReal ((mean_ind (unif Y) _).symm ▸ mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal h))
theorem hits_le {T : X → Set Y} {ε : ℝ} (hT : ∀ x, mass (unif Y) (T x) ≤ ε) (e0 : 0 ≤ ε) {A} {q : ℕ}
    (hA : Law.Calls (fun _ => true) (A ()) q) : (vrf K C X M Y).hits (env K C X M Y) T A ≤ q * ε := by
  refine Env.pr_le_ofReal _ (by positivity) ((env_law _).le.trans (mean_le _ fun g _ => ?_))
  have := late (g := g) (fun x => mass_le (hT x)) hA (fun _ => False) (fun _ => Classical.arbitrary Y) ∅
  have e (f₀ f : K × X → Y) : merge (fun _ => False) f₀ f = f := funext fun _ => if_neg id
  simp only [e] at this
  refine (mean_mono _ fun f _ => (mean_lawWith_seq ..).le.trans (mean_mono _ fun r _ => mean_le _ fun v hv => ind_mono fun w => ?_)).trans
    (this.trans (le_of_eq (by rw [ENNReal.ofReal_mul (by positivity)]; simp [ind])))
  simp only [Ring.check, lawWith_seq, lawWith_map, lawWith_call, PMF.pure_bind, PMF.pure_map, step, lawWith_pure,
    PMF.mem_support_pure_iff] at hv
  rw [hv] at w
  obtain ⟨y, hy, w⟩ := w
  have d : r.1 ∈ r.2 := by_contra fun u => nomatch (if_neg fun d => u (@of_decide_eq_true _ (_) d)).symm.trans hy
  exact ⟨_, d, Option.some.inj ((if_pos (@decide_eq_true _ (_) d)).symm.trans hy) ▸ w⟩
theorem anyRing : AnyRing K C X M Y := by
  refine ⟨fun A => le_clash fun g f i => (Sat.any _).bind fun l _ => .none fun c => (check_sat c).bind fun v hv => ?_,
    fun A => le_clash fun g f i => (Sat.any _).bind fun l _ => (checks_sat l).bind fun v hv => .pure fun ⟨⟨x, hx⟩, w⟩ => w.not_ge ?_,
    fun T ε A e0 hT => ⟨Env.pr_le_ofReal _ (by positivity) ((le_bad (fun _ f => ∃ u, f u ∈ T u.2) fun g f n =>
      (Sat.any _).bind fun c _ => (check_sat c).bind fun v hv => .pure fun ⟨y, hy, w⟩ =>
        (hv y hy).elim fun k e => n ⟨(k, c.2.1), e.2 ▸ w⟩).trans (mean_le _ fun _ _ => ?_)), fun _ => hits_le hT e0⟩⟩
  · rcases v with _ | y
    · exact (Sat.any _).bind fun _ _ => .pure fun w => w.1 rfl
    · obtain ⟨k, hk, rfl⟩ := hv y rfl
      have : Sat g f id ((some (f (k, c.2.1)) = ·) <$> (truth K C X M Y).at' (g k) c.2.1) :=
        Sat.map (P := (· = some (f (k, c.2.1)))) (first_sat i k c.2.1 (Finset.mem_toList.2 (Finset.mem_univ _))) fun _ e => e.symm
      exact (Sat.some hk this).bind fun _ u => .pure fun w => w.2 u
  · refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_image_le (f := fun c => f (invFun g c, x)))
    obtain ⟨c, hc, k, hk, rfl⟩ := hv y (by simpa using hy)
    exact Finset.mem_image.2 ⟨g k, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, hk⟩), by rw [leftInverse_invFun i, hx c hc]⟩
  · refine (rare (T := fun (u : K × X) y => y ∈ T u.2) (ε := .ofReal ε) fun u => ?_).trans (le_of_eq ?_)
    · exact mass_le (hT u.2)
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; simp
theorem gaps_zero (n c A) : ((vrf K C X M Y).system n c).chance (env K C X M Y) (vrf K C X M Y).gaps A = 0 := by
  refine le_antisymm (Env.pr_le_ofReal _ le_rfl ((le_bad (fun _ _ => False) fun g f _ => ?_).trans (by simp))) (Env.pr_nonneg _ _)
  let I (s : ((vrf K C X M Y).system n c).State) := ∀ i, s.1 i = g (s.2.1 i)
  have kg : Sat g f (fun k => k.1 = g k.2) (vrf K C X M Y).keygen :=
    (Sat.any (sample _)).bind fun k _ => (Sat.call (P := (· = g k)) fun _ _ => rfl).bind fun _ e => .pure e
  refine Sat.bind (P := fun y => I y.2) (((Sat.each fun _ => kg).map (P' := fun y => I (y.1, y.2, [])) fun k u => u).map fun _ u => u)
    fun y hy => (Sat.serve (I := I) (fun x s hs => ?_) _ hy).bind fun r u L _ v hv => ?_
  · rcases x with x | e | (⟨i, l, x, m, a⟩ | i) | p
    · exact (Sat.any _).map fun _ _ => hs
    · exact (Sat.any _).map fun _ _ => hs
    · refine Sat.map (P := fun r => r.2 = s.2.1) ?_ fun r e i => e ▸ hs i
      dsimp only; split
      exacts [(Sat.any _).map fun _ _ => rfl, .pure rfl]
    · exact .pure hs
    · exact p.elim
  · obtain ⟨⟨i, l, x, m, a⟩, s⟩ := r
    simp only [System.game, Ring.gaps, lawWith_seq, lawWith_map, lawWith_call, PMF.pure_bind, PMF.pure_map, step, Option.elim,
      lawWith_pure, PMF.mem_support_pure_iff] at hv
    rw [hv]; rintro ⟨a, b⟩
    simp [← u i, a] at b
set_option exponentiation.threshold 600 in
theorem sizes : Sizes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [clash, guess, second, echo, Fintype.card_fin]) <;> push_cast <;> norm_num
theorem needs : Needs := fun C X M Y _ _ _ _ _ x m => by
  have (g : Unit → C) (f : Unit × X → Y) : mean (lawWith (host g f) ((((vrf Unit C X M Y).system 1 false).game (vrf Unit C X M Y).forges).run
      (fun pk => (fun y => ([pk 0], x, m, y)) <$> left (ask (.prove () [pk 0] x m))) ()) ∅) (fun r => ind r.1) = 1 := by
    refine (mean_bind ..).trans ((mean_congr _ fun k _ => ?_).trans (mean_const _ 1))
    refine (mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans
      ((mean_pure ..).trans ((mean_pure ..).trans (ind_pos ?_)))))))
    simp [step, System.acts]
  simp only [System.chance, Env.Pr, env_law, this, mean_const, ENNReal.toReal_one]
end Vrf.Core.Ledger
