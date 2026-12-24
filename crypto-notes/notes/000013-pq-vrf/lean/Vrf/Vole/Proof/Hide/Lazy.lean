import Vrf.Vole.Proof.Hide.Only
import Vrf.Nizk.Proof.Basic
import Vrf.Math.Tables
/-! # Entries drawn ahead

The chance sc that a program accepts on random oracles from a table. Entries that the table lacks may be drawn first. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Function
open scoped ENNReal
variable {Z α β ι : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

def sc (p : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => ind r.1
/-- Calls answered from H where it holds a value. -/
def patch (H : Tab V) (z : Z) : Prog Z V (V z) := (H z).elim (call z) pure
def cover (g : (z : Z) → V z) (H : Tab V) (z : Z) : V z := (H z).getD (g z)

theorem atop_ne {T H : Tab V} {z : Z} (h : atop T H z ≠ none) : T z ≠ none ∨ H z ≠ none := by
  by_contra c; push Not at c; exact h (by simp [atop, c])
theorem cover_atop (g : (z : Z) → V z) (A B : Tab V) : cover (cover g A) B = cover g (atop A B) := by
  funext z; simp only [cover, atop]; cases B z <;> simp
theorem cover_none {g : (z : Z) → V z} {H : Tab V} {z} (h : H z = none) : cover g H z = g z := by simp [cover, h]
theorem extends_cover (g : (z : Z) → V z) (H : Tab V) : Extends (cover g H) H := fun z v h => by simp [cover, h]
theorem Extends.right {g : (z : Z) → V z} {A B : Tab V} (h : Extends g (atop A B)) : Extends g B :=
  fun z v e => h z v (atop_some e)
theorem Extends.left {g : (z : Z) → V z} {A B : Tab V} (h : Extends g (atop A B)) (d : ∀ z, A z ≠ none → B z = none) :
    Extends g A := fun z v e => h z v (by rw [atop_none (d z (by simp [e])), e])
theorem fixed_patch (g : (z : Z) → V z) (H : Tab V) (p : Prog Z V α) : fixed g (p.via (patch H)) = fixed (cover g H) p :=
  Math.fixed_via g _ _ (fun z => by unfold patch cover; cases H z <;> rfl) p

theorem sc_le_one (p : Prog Z V Prop) (T : Tab V) : sc ν p T ≤ 1 := mean_ind_le_one _ _
theorem sc_pure (a : Prop) (T : Tab V) : sc ν (pure a) T = ind a := mean_pure _ _
theorem sc_bind (p : Prog Z V α) (f : α → Prog Z V Prop) (T : Tab V) :
    sc ν (p >>= f) T = mean (lawWith (ro ν) p T) fun r => sc ν (f r.1) r.2 := mean_lawWith_seq ..
theorem sc_sample (l : PMF α) (f : α → Prog Z V Prop) (T : Tab V) : sc ν (sample l >>= f) T = mean l fun a => sc ν (f a) T :=
  mean_lawWith_sample_seq ..
theorem sc_ite (c : Prop) (p : Prog Z V Prop) (T : Tab V) : sc ν (if c then pure True else p) T = if c then 1 else sc ν p T := by
  split
  · rw [sc_pure, ind_pos trivial]
  · rfl
theorem sc_same {p q : Prog Z V Prop} (h : p.Same q) (T : Tab V) : sc ν p T = sc ν q T := by rw [sc, sc, h]
theorem sc_early (p : Prog Z V Prop) {T : Tab V} {z : Z} (h : T z = none) :
    sc ν p T = mean (ν z) fun v => sc ν p (update T z (some v)) := ro_early ν z p T h fun _ _ _ => rfl
/-- Other calls may come first. -/
theorem sc_probe (p : Prog Z V Prop) (q : Prog Z V α) (T : Tab V) :
    sc ν p T = mean (lawWith (ro ν) q T) fun r => sc ν p r.2 := by
  induction q generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ← ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ← ih]
    rcases h : T z with _ | v
    · rw [ro_none ν h, mean_map, sc_early ν p h]
    · rw [ro_some ν h, mean_pure]
theorem sc_patch (p : Prog Z V Prop) (H T : Tab V) : sc ν (p.via (patch H)) T = sc ν p (atop T H) := by
  induction p generalizing T with
  | ret a => simp only [sc, Prog.via, lawWith, mean_pure]
  | draw l k ih => simp only [sc, Prog.via, lawWith, mean_bind] at ih ⊢; simp only [ih]
  | ask z k ih =>
    have e : sc ν (.ask z k) (atop T H) = mean (ro ν z (atop T H)) fun r => sc ν (k r.1) r.2 := mean_bind ..
    rw [e]
    show sc ν (patch H z >>= fun r => (k r).via (patch H)) T = _
    unfold patch
    rcases h : H z with _ | v
    · have : sc ν (call z >>= fun r => (k r).via (patch H)) T = mean (ro ν z T) fun r => sc ν ((k r.1).via (patch H)) r.2 :=
        mean_bind ..
      refine this.trans ?_
      simp only [ih]
      rcases h' : T z with _ | v
      · rw [ro_none ν h', ro_none ν ((atop_none h).trans h'), mean_map, mean_map]; simp only [update_atop h]
      · rw [ro_some ν h', ro_some ν ((atop_none h).trans h'), mean_pure, mean_pure]
    · rw [ro_some ν (atop_some h), mean_pure]; exact ih v T
/-- A bound that holds on all tables that extend T holds on random oracles from T. -/
theorem sc_steady [∀ z, Countable (V z)] {p q : Prog Z V Prop} {T : Tab V}
    (h : ∀ g, Extends g T → fixed g p True ≤ fixed g q True) : sc ν p T ≤ sc ν q T := by
  have e (p : Prog Z V Prop) : sc ν p T = .ofReal ((Env.random ν).Pr (p.via (patch T))) := by
    rw [Env.ofReal_pr, Env.law_true, ← empty_atop T, ← sc_patch, empty_atop]; exact (mean_pure _ _).symm
  rw [e, e]
  exact ENNReal.ofReal_le_ofReal ((Math.steady_random ν).pr_le fun g => by
    rw [fixed_patch, fixed_patch]; exact h _ (extends_cover g T))
/-- A run from T is a run on fresh oracles, until it calls a point of T. -/
theorem anew_from (q : Prog Z V α) (T H : Tab V) {f : α × Tab V → ℝ≥0∞} (hf : ∀ r, f r ≤ 1) :
    mean (lawWith (ro ν) q (atop T H)) f ≤ mean (lawWith (ro ν) q H) fun r =>
      if ∃ z, r.2 z ≠ none ∧ H z = none ∧ T z ≠ none then 1 else f (r.1, atop T r.2) := by
  induction q generalizing H with
  | ret a => simp only [lawWith, mean_pure]; rw [if_neg]; rintro ⟨z, h, h', -⟩; exact h h'
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b H
  | ask z k ih =>
    simp only [lawWith, mean_bind]
    rcases h : H z with _ | v
    · rw [ro_none ν h, mean_map]
      rcases h' : T z with _ | v
      · rw [ro_none ν ((atop_none h).trans h'), mean_map]
        refine mean_mono _ fun v _ => ?_
        rw [← atop_update]
        refine (ih v _).trans (mean_mono _ fun r _ => ?_)
        split_ifs with a b b
        · rfl
        · obtain ⟨y, a1, a2, a3⟩ := a
          refine (b ⟨y, a1, ?_, a3⟩).elim
          rwa [update_of_ne (by rintro rfl; exact a3 h')] at a2
        · exact hf _
        · rfl
      · refine (mean_le_one _ fun _ => mean_le_one _ hf).trans (le_mean _ fun v _ => le_mean _ fun r hr => ?_)
        have := lawWith_inv (h := ro ν) (Inv := fun T : Tab V => T z ≠ none) (fun x s hs r hr => by
          rw [(mem_ro ν hr).1]; by_cases e : z = x
          · subst e; simp
          · rwa [update_of_ne e]) (k v) (s := update H z (some v)) (by simp) r hr
        rw [if_pos ⟨z, this, h, by simp [h']⟩]
    · rw [ro_some ν h, ro_some ν (atop_some h), mean_pure, mean_pure]; exact ih v H
theorem anew (q : Prog Z V α) (T : Tab V) {f : α × Tab V → ℝ≥0∞} (hf : ∀ r, f r ≤ 1) :
    mean (lawWith (ro ν) q T) f ≤ mean (lawWith (ro ν) q fun _ => none) fun r =>
      if ∃ z, r.2 z ≠ none ∧ T z ≠ none then 1 else f (r.1, atop T r.2) := by
  simpa using anew_from ν q T (fun _ => none) hf

/-! ## A family of points -/
/-- The values x at the points pt of the set s. -/
def putOn (pt : ι → Z) (s : Finset ι) (x : (i : ι) → V (pt i)) : Tab V :=
  fun z => if h : ∃ i ∈ s, pt i = z then some (h.choose_spec.2 ▸ x h.choose) else none
def put [Fintype ι] (pt : ι → Z) (x : (i : ι) → V (pt i)) : Tab V := putOn pt Finset.univ x
theorem putOn_at {pt : ι → Z} (hp : Injective pt) {s : Finset ι} (x : (i : ι) → V (pt i)) {i} (hi : i ∈ s) :
    putOn pt s x (pt i) = some (x i) := by
  have h : ∃ j ∈ s, pt j = pt i := ⟨i, hi, rfl⟩
  have key : ∀ j (e : pt j = pt i), (e ▸ x j : V (pt i)) = x i := fun j e => by obtain rfl := hp e; rfl
  rw [putOn, dif_pos h, key]
theorem putOn_off {pt : ι → Z} {s : Finset ι} (x : (i : ι) → V (pt i)) {z} (h : ∀ i ∈ s, pt i ≠ z) : putOn pt s x z = none :=
  dif_neg fun ⟨i, hi, e⟩ => h i hi e
theorem put_at [Fintype ι] {pt : ι → Z} (hp : Injective pt) (x : (i : ι) → V (pt i)) (i) : put pt x (pt i) = some (x i) :=
  putOn_at hp x (Finset.mem_univ i)
theorem put_full [Fintype ι] {pt : ι → Z} (hp : Injective pt) (x : (i : ι) → V (pt i)) (i) : put pt x (pt i) ≠ none := by
  rw [put_at hp]; simp
theorem put_ne [Fintype ι] {pt : ι → Z} {x : (i : ι) → V (pt i)} {z} (h : put pt x z ≠ none) : ∃ i, z = pt i := by
  by_contra c; exact h (putOn_off x fun i _ e => c ⟨i, e.symm⟩)
theorem mean_unif_update [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : ι) (f : ((i : ι) → A i) → ℝ≥0∞) :
    mean (unif _) f = mean (unif _) fun x => mean (unif (A i)) fun v => f (update x i v) := by
  rw [← mean_unif_prod (fun y : ((i : ι) → A i) × A i => f (update y.1 i y.2))]
  let e : ((i : ι) → A i) × A i ≃ ((i : ι) → A i) × A i :=
    ⟨fun y => (update y.1 i y.2, y.1 i), fun y => (update y.1 i y.2, y.1 i), fun y => by simp, fun y => by simp⟩
  rw [← mean_unif_equiv e, mean_unif_prod]
  simp [e]
/-- Uniform values at fresh points may be drawn first. -/
theorem sc_put [Fintype ι] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (p : Prog Z V Prop) {pt : ι → Z} (hp : Injective pt)
    {T : Tab V} (hT : ∀ i, T (pt i) = none) :
    sc (fun z => unif (V z)) p T = mean (unif _) fun x => sc (fun z => unif (V z)) p (atop T (put pt x)) := by
  unfold put
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    have : ∀ x : (i : ι) → V (pt i), putOn pt ∅ x = fun _ => none := fun x => funext fun z => putOn_off x (by simp)
    simp only [this, atop_empty, mean_const]
  | insert i s hi ih =>
    rw [ih, mean_unif_update i (fun x => sc _ p (atop T (putOn pt (insert i s) x)))]
    refine congrArg _ (funext fun x => ?_)
    have h0 : putOn pt s x (pt i) = none := putOn_off x fun j hj e => hi (hp e ▸ hj)
    rw [sc_early _ p ((atop_none h0).trans (hT i))]
    refine congrArg _ (funext fun v => ?_)
    rw [← atop_update]
    congr 2; funext z
    by_cases e : z = pt i
    · subst e; rw [putOn_at hp _ (Finset.mem_insert_self ..)]; simp
    · rw [update_of_ne e]
      by_cases h : ∃ j ∈ s, pt j = z
      · obtain ⟨j, hj, rfl⟩ := h
        rw [putOn_at hp _ hj, putOn_at hp _ (Finset.mem_insert_of_mem hj), update_of_ne (by rintro rfl; exact hi hj)]
      · rw [putOn_off _ fun j hj e => h ⟨j, hj, e⟩, putOn_off]
        intro j hj e'
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [e e'.symm, h ⟨j, hj, e'⟩]

/-! ## Logs -/
def Logged (L : Nizk.Log V) (z : Z) : Prop := ∃ y ∈ L, y.1 = z
theorem record_bind (p : Prog Z V α) (f : α → Prog Z V β) (L : Nizk.Log V) :
    Nizk.record (p >>= f) L = Nizk.record p L >>= fun r => Nizk.record (f r.1) r.2 := serve_seq ..
theorem record_ask (z : Z) (k : V z → Prog Z V α) (L : Nizk.Log V) :
    Nizk.record (.ask z k) L = .ask z fun v => Nizk.record (k v) (⟨z, v⟩ :: L) := rfl
theorem record_grows (p : Prog Z V α) (L : Nizk.Log V) : Leaves (fun r => L ⊆ r.2) (Nizk.record p L) := by
  induction p generalizing L with
  | ret a => exact List.Subset.refl _
  | draw l k ih => exact fun b => ih b L
  | ask z k ih => exact fun v => Nizk.leaves_mono (ih v _) fun r h => fun _ m => h (List.mem_cons_of_mem _ m)
theorem record_covers (p : Prog Z V α) {L : Nizk.Log V} {T : Tab V} (h : ∀ z, T z ≠ none → Logged L z) :
    ∀ r ∈ (lawWith (ro ν) (Nizk.record p L) T).support, ∀ z, r.2 z ≠ none → Logged r.1.2 z := by
  induction p generalizing L T with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h r hr
  | ask z k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih b.1 (fun y hy => ?_) r hr
    by_cases e : y = z
    · exact ⟨_, List.mem_cons_self, e.symm⟩
    · rw [(mem_ro ν hb).1, update_of_ne e] at hy
      obtain ⟨x, hx, e⟩ := h y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
theorem val_record (g : (z : Z) → V z) (p : Prog Z V α) (L : Nizk.Log V) : (val g (Nizk.record p L)).1 = val g p := by
  rw [← val_map g Prod.fst, Nizk.record_fst]
/-- Tables that agree on the logged points give one value. -/
theorem val_agree {g g' : (z : Z) → V z} (p : Prog Z V α) (L : Nizk.Log V)
    (h : ∀ z, Logged (val g (Nizk.record p L)).2 z → g' z = g z) : val g' p = val g p := by
  induction p generalizing L with
  | ret a => rfl
  | draw l k ih => exact ih _ L h
  | ask z k ih =>
    have : g' z = g z := h z ⟨⟨z, g z⟩, val_leaves g (record_grows (k (g z)) _) List.mem_cons_self, rfl⟩
    rw [val_ask, val_ask, this]; exact ih _ _ h
end Vrf.Vole
