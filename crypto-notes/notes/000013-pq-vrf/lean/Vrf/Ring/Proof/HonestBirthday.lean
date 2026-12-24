import Vrf.Ring.Proof.HonestBase
/-! # The birthday bound for a private random oracle, under any host below -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function
open scoped ENNReal
variable {Q A Y α σ : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (h : (x : Q) → σ → PMF (R x × σ))

theorem keeps_inl {V : A → Type} (ν : (a : A) → PMF (V a)) (x : Q) (u : Tab V × σ) :
    under h (keeps ν) (.inl x) u = (h x u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_inr {V : A → Type} (ν : (a : A) → PMF (V a)) (a : A) (u : Tab V × σ) :
    under h (keeps ν) (.inr a) u = (ro ν a u.1).map fun r => (r.1, r.2, u.2) := by
  rcases e : u.1 a with _ | v
  · simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp, ro_none ν e]; rfl
  · simp only [under, keeps, e, lawWith_pure, PMF.pure_map, ro_some ν e]
theorem keeps_up {V : A → Type} (ν : (a : A) → PMF (V a)) (p : Prog Q R α) (u : Tab V × σ) :
    lawWith (under h (keeps ν)) (up p) u = (lawWith h p u.2).map fun r => (r.1, u.1, r.2) := by
  rw [up, lawWith_via]
  exact (lawWith_abs (fun t => (u.1, t)) (fun x t => ((lawWith_call ..).trans (keeps_inl h ν x (u.1, t))).symm) p u.2).symm
/-- Two points of the table hold one value. -/
def Clash (T : A → Option Y) : Prop := ∃ a a' y, a ≠ a' ∧ T a = some y ∧ T a' = some y
theorem clash_step (T : Tab fun _ : A => Y) (a : A) {s : ℕ} (hs : Tab.size T ≤ s) :
    mean (unif Y) (fun y => ind (Clash (update T a (some y)))) ≤ ind (Clash T) + s / Fintype.card Y := by
  have c : {y | ∃ a, T a = some y}.encard ≤ s := by
    refine le_trans ?_ ((Set.encard_image_le (fun a => (T a).getD (Classical.arbitrary Y)) (Tab.dom T)).trans hs)
    exact Set.encard_le_encard fun y ⟨a, e⟩ => ⟨a, by simp [Tab.dom, e], by simp [e]⟩
  refine le_trans ?_ (add_le_add le_rfl (mean_unif_set _ _ c))
  rw [← mean_const (unif Y) (ind (Clash T)), ← mean_add]
  refine mean_mono _ fun y _ => le_trans (ind_mono fun ⟨b, b', z, n, e, e'⟩ => ?_) (ind_or_le ..)
  by_cases hb : b = a
  · subst hb; rw [update_of_ne n.symm] at e'; rw [update_self] at e; cases e; exact .inr ⟨b', e'⟩
  · rw [update_of_ne hb] at e
    by_cases hb' : b' = a
    · subst hb'; rw [update_self] at e'; cases e'; exact .inr ⟨b, e⟩
    · rw [update_of_ne hb'] at e'; exact .inl ⟨b, b', z, n, e, e'⟩
theorem keeps_clash (p : Prog (Q ⊕ A) (Two R fun _ => Y) α) : ∀ (n s : ℕ) (u : Tab (fun _ : A => Y) × σ),
    p.Calls second n → Tab.size u.1 ≤ s → mean (lawWith (under h (keeps fun _ => unif Y)) p u) (fun r => ind (Clash r.2.1)) ≤
      ind (Clash u.1) + (2 * n * s + n ^ 2 : ℕ) / (2 * Fintype.card Y) := by
  induction p with
  | ret a => intro n s u _ _; exact (mean_pure ..).le.trans le_self_add
  | draw l k ih => intro n s u c hs; exact (mean_bind ..).le.trans (mean_le _ fun b _ => ih b n s u (c b) hs)
  | ask x k ih =>
    intro n s u c hs
    refine (mean_bind ..).le.trans ?_
    rcases x with x | a
    · rw [keeps_inl, mean_map]; exact mean_le _ fun r _ => ih r.1 n s (u.1, r.2) (c.2 r.1) hs
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := c.1; omega⟩
    rw [keeps_inr, mean_map]
    rcases e : u.1 a with _ | v
    · rw [ro_none _ e, mean_map]
      refine (mean_mono _ fun y _ => ih y n (s + 1) (update u.1 a (some y), u.2) (c.2 y)
        ((Tab.size_update_le ..).trans (by push_cast; gcongr))).trans ?_
      rw [mean_add_const]
      refine (add_le_add (clash_step u.1 a hs) le_rfl).trans ?_
      rw [add_assoc, ← ENNReal.mul_div_mul_left (s : ℝ≥0∞) _ two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.add_div]
      gcongr; norm_cast; nlinarith
    · rw [ro_some _ e, mean_pure]
      refine (ih v n s u (c.2 v) hs).trans ?_
      gcongr <;> omega
/-- With `n` calls from an empty table, two points share a value with probability at most `n² / 2|Y|`. -/
theorem keeps_birthday (p : Prog (Q ⊕ A) (Two R fun _ => Y) α) {n : ℕ} (c : p.Calls second n) (t : σ) :
    mean (lawWith (under h (keeps fun _ => unif Y)) p (fun _ => none, t)) (fun r => ind (Clash r.2.1)) ≤
      ENNReal.ofReal (n ^ 2 / (2 * Fintype.card Y)) := by
  refine (keeps_clash h p n 0 _ c (by simp [Tab.size, Tab.dom])).trans (le_of_eq ?_)
  have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [ind_neg (fun ⟨_, _, _, _, e, _⟩ => by cases e), ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_mul]
end Vrf.Ring
