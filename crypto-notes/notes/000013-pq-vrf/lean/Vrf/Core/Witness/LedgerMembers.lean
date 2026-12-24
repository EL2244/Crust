import Vrf.Core.Witness.LedgerGames
/-! # The ledger: forgery and framing -/
noncomputable section
namespace Vrf.Core.Ledger
open Classical Common Function Pins Common.Hop
open Table (plant redraw mix merge keeps_whole Redraw redraw_join join lay)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K C X M Y α β σ : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]
variable {n : ℕ} {cor : Bool}
section
variable (c : Fin n → C) (T : Fin n × X → Y) (g : K → C) (f : K × X → Y)
/-- Where the lines come from, if the keys of members that are not corrupted are tied to nothing. -/
def Traced (w : W K C X M Y n cor) : Prop :=
  (∀ v ∈ w.2.1, (∃ k, g k ∈ v.1 ∧ v.2.2.2 = f (k, v.2.1)) ∨
    ∃ i, (.corrupt i, true) ∈ System.acts w.1 ∧ c i ∈ v.1 ∧ v.2.2.2 = T (i, v.2.1)) ∧
  ∀ v ∈ w.2.2, ∃ i a, (.prove i v.1 v.2.1 v.2.2.1 a, true) ∈ System.acts w.1 ∧ v.2.2.2 = T (i, v.2.1)
theorem traced (s x) (w : W K C X M Y n cor) (h : Traced c T g f w) : Traced c T g f (world c T g f false s x w).2 := by
  rcases x with z | e | a | p
  · refine ⟨?_, h.2⟩
    rcases z with _ | _ | ⟨k, l, x, m⟩ | _ <;> try exact h.1
    simp only [world, orc, step]
    generalize hO : (fun i => false = true ∨ Seen w.1 i) = O
    split
    · rename_i e
      rintro v (rfl | hv)
      · rcases pick_cases fun i => O i ∧ s i = k with u | ⟨i, o', u⟩
        · exact .inl ⟨k, by simpa only [G, u, Option.elim_none] using e, by simp only [F, u, Option.elim_none]⟩
        · exact .inr ⟨i, (((congrFun hO i).mpr o'.1).resolve_left (by simp)).2, by simpa only [G, u, Option.elim_some] using e, by simp only [F, u, Option.elim_some]⟩
      · exact h.1 v hv
    · exact h.1
  · exact h
  · have up {u} (m : u ∈ System.acts w.1) : u ∈ System.acts (⟨.act a, said c T s a⟩ :: w.1) :=
      (congrArg (_ ∈ ·) (acts_said c T s s a w.1)).mpr (.tail _ m)
    have old := fun v hv => (h.2 v hv).imp fun i => Exists.imp fun a => And.imp_left up
    refine ⟨fun v hv => (h.1 v hv).imp_right (Exists.imp fun i => And.imp_left up), ?_⟩
    rcases a with ⟨j, l, x, m, a⟩ | j
    · by_cases e : c j ∈ l <;> simp only [world, wrote, e, if_true, if_false]
      · rintro v (rfl | hv)
        · exact ⟨j, a, (congrArg (_ ∈ ·) (acts_said c T s s _ w.1)).mpr (List.mem_cons.2 (.inl (by simp [said, e]))), rfl⟩
        · exact old v hv
      · exact old
    · exact old
  · exact p.elim
end
theorem goal_le {win : (ring K C X M Y n cor).Goal α} {A} {q : ℕ} (hA : ∀ c, Law.Calls Sum.isLeft (A c) q) {e : ℝ} (he : 0 ≤ e)
    (Won : (Fin n → C) → (Fin n × X → Y) → α × W K C X M Y n cor → Prop) (Bad : _ → _ → (K → C) → (K × X → Y) → Prop)
    (h₁ : ∀ c T g f s, Injective s → ∀ r : α × W K C X M Y n cor, ∀ v ∈ (lawWith (host (G c g top s) (F T f top s)) (win r.1 (c, s, r.2.1))
      (r.2.2.1 ∪ r.2.2.2)).support, v.1 → Won c T r)
    (h₂ : ∀ c T g f r, Traced c T g f r.2 → Won c T r → Bad c T g f) (h₃ : (allOf fun c T g f => ind (Bad c T g f)) ≤ .ofReal e) :
    (ring K C X M Y n cor).chance (env K C X M Y) win A ≤ guess K n q + e := by
  have p : 0 ≤ guess K n q := by unfold guess; positivity
  refine Env.pr_le_ofReal _ (add_nonneg p he) ((congrArg (fun p => (env K C X M Y).law p True) (bind_map_left _ _ _)).le.trans ?_)
  refine (real_le (Ψ := fun c T g f s => val c T g f true s (A c) w₀ fun r => ind (Won c T r)) fun c T g f s i => ?_).trans ?_
  · rw [runs, mean_lawWith_seq, ← Set.union_self ∅]
    exact (serve_det (w := world c T g f true s) (fun w => (c, s, w.1)) (fun w => w.2.1 ∪ w.2.2) (game_at c T g f i) _ w₀ _).le.trans
      (mean_mono _ fun r _ => mean_le _ fun v hv => ind_mono (h₁ c T g f s i r v hv))
  · refine (add_le_add_left (worlds true hA fun _ _ _ => ind_le_one _) _).trans ?_
    rw [add_assoc, guess_eq, ENNReal.ofReal_add p he, add_comm]
    refine add_le_add_right (le_trans ?_ h₃) _
    rw [← add_zero (allOf fun c T g f => ind (Bad c T g f))]
    refine allOf_le fun c T g f => (mean_le _ fun s _ => mean_le _ fun r hr => ind_mono (h₂ c T g f r ?_)).trans le_self_add
    exact lawWith_inv (Inv := Traced c T g f) (fun x w h r hr => (PMF.mem_support_pure_iff _ _).1 hr ▸ traced c T g f s x w h) _
      (s := w₀) ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩ r hr
theorem members : Members K C X M Y := fun n cor => by
  refine ⟨gaps_zero n cor, fun q => ⟨fun A hA => ?_, fun A hA => ?_⟩⟩
  · refine goal_le hA (by unfold second; positivity) (fun c T r => r.1 ∈ r.2.2.1 ∪ r.2.2.2 ∧
      (∀ k ∈ r.1.1, (∃ i, c i = k) ∧ ∀ i, c i = k → (.corrupt i, true) ∉ System.acts r.2.1) ∧
      ∀ i a, (.prove i r.1.1 r.1.2.1 r.1.2.2.1 a, true) ∉ System.acts r.2.1) (fun c _ g _ => ∃ k i, g k = c i)
      (fun c T g f s i r v hv w => ?_) (fun c T g f r t w => ?_) (mean_le _ fun c _ => ?_)
    · simp only [Ring.forges, Ring.check, lawWith_seq, lawWith_map, lawWith_call, PMF.pure_bind, PMF.pure_map, step,
        lawWith_pure, PMF.mem_support_pure_iff] at hv
      rw [hv] at w
      exact ⟨by_contra fun u => w.1 (if_neg fun d => u (@of_decide_eq_true _ (_) d)), w.2⟩
    · rcases w.1 with u | u
      · rcases t.1 _ u with ⟨k, hk, -⟩ | ⟨i, o, hi, -⟩
        · exact (w.2.1 _ hk).1.elim fun i e => ⟨k, i, e.symm⟩
        · exact ((w.2.1 _ hi).2 i rfl o).elim
      · obtain ⟨i, a, o, -⟩ := t.2 _ u; exact (w.2.2 i a o).elim
    · simp only [mean_const]
      refine (meets c).trans (le_of_eq ?_)
      rw [second, ENNReal.ofReal_div_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_mul (by positivity)]
      simp [div_eq_mul_inv, mul_left_comm, mul_assoc]
  · refine goal_le hA (by unfold echo; positivity) (fun c T r => r.1.2.2 ∈ r.2.2.1 ∪ r.2.2.2 ∧ r.1.2.2.2.2.2 = T (r.1.1, r.1.2.1) ∧
      (.corrupt r.1.1, true) ∉ System.acts r.2.1 ∧ (r.1.2.1 = r.1.2.2.2.1 →
        ∀ a, (.prove r.1.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2.1 a, true) ∉ System.acts r.2.1))
      (fun _ T _ f => ¬ Injective T ∨ ∃ u e, f u = T e)
      (fun c T g f s i r v hv w => ?_) (fun c T g f r t w => or_iff_not_imp_left.2 fun j => ?_) (mean_le _ fun c _ => mean_le _ fun g _ => ?_)
    · obtain ⟨⟨j, x, d⟩, u⟩ := r
      simp only [Ring.frames, Ring.check, lawWith_seq, lawWith_map, lawWith_call, PMF.pure_bind, PMF.pure_map, step,
        lawWith_pure, PMF.mem_support_pure_iff, F_at T f i] at hv
      rw [hv] at w
      have m : d ∈ u.2.1 ∪ u.2.2 := by_contra fun u => w.1 (if_neg fun d => u (@of_decide_eq_true _ (_) d))
      exact ⟨m, Option.some.inj ((if_pos (@decide_eq_true _ (_) m)).symm.trans w.2.1), w.2.2⟩
    · rcases w.1 with u | u
      · rcases t.1 _ u with ⟨k, -, e⟩ | ⟨i, o, -, e⟩
        · exact ⟨_, _, e.symm.trans w.2.1⟩
        · exact (w.2.2.1 ((Prod.mk.inj (not_not.1 j (e.symm.trans w.2.1))).1 ▸ o)).elim
      · obtain ⟨i, a, o, e⟩ := t.2 _ u
        have := Prod.mk.inj (not_not.1 j (e.symm.trans w.2.1))
        exact (w.2.2.2 this.2.symm a (this.1 ▸ o)).elim
    · refine (mean_mono _ fun T _ => (mean_ind_or_le (unif (K × X → Y)) (fun _ => ¬ Injective T) fun f => ∃ u e, f u = T e).trans
        (add_le_add (mean_const _ _).le (meets T))).trans ?_
      rw [mean_add_const]
      refine (add_le_add_left twins _).trans (le_of_eq ?_)
      rw [echo, ENNReal.ofReal_div_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := _ * _) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_natCast, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, div_eq_mul_inv]; ring
theorem claim : Claim := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨anyRing, members, hidden⟩, sizes, needs⟩
end Vrf.Core.Ledger
