import Vrf.Hash.Delay.Statement
import Common.Tools.Law
import Common.Tools.Mean
import Common.Hops.Proof.Eval
import Common.Hops.Proof.Table
import Common.Hops.Proof.LawVia
/-! # Tools: chances as means, mixed draws, routes and known names -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum.Textbook Function
open scoped ENNReal
variable {X Z ι κ Y α β : Type}

theorem pr_mean (p : PMF α) (E : α → Prop) : pr p E = (mean p fun a => Common.ind (E a)).toReal := by rw [mean_ind]; rfl
theorem mean_le_of_pr {p : PMF α} {E : α → Prop} {γ : ℝ} (h : pr p E ≤ γ) : mean p (fun a => Common.ind (E a)) ≤ .ofReal γ := by
  rw [pr_mean] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) (ENNReal.toReal_nonneg.trans h)).2 h
theorem pr_le_of_mean {p : PMF α} {E : α → Prop} {γ : ℝ} (h0 : 0 ≤ γ) (h : mean p (fun a => Common.ind (E a)) ≤ .ofReal γ) :
    pr p E ≤ γ := by rw [pr_mean]; exact ENNReal.toReal_le_of_le_ofReal h0 h
theorem pr_map (p : PMF α) (f : α → β) (E : β → Prop) : pr (p.map f) E = pr p fun a => E (f a) := by
  rw [pr_mean, pr_mean, mean_map]
theorem pr_mono (p : PMF α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : pr p E ≤ pr p E' := by
  rw [pr_mean, pr_mean]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono p fun a _ => h a)
theorem pr_true' (p : PMF Prop) : (p True).toReal = pr p id := by rw [pr_mean, ← mean_ind_true]; rfl
/-- Programs with one law under each fixed table have one law under drawn tables. -/
theorem lazy_of_fixed {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V α}
    (h : ∀ g, fixed g p = fixed g p') : lazy ν p (fun _ => none) = lazy ν p' fun _ => none :=
  ext_mean fun φ => le_antisymm (averaged _ _ _ _ ν p p' φ φ fun g => by rw [h]) (averaged _ _ _ _ ν p' p φ φ fun g => by rw [h])

theorem mix_on {K : ι → Prop} {w u : ι → Y} {i} (h : K i) : mix K w u i = w i := if_pos h
theorem mix_off {K : ι → Prop} {w u : ι → Y} {i} (h : ¬ K i) : mix K w u i = u i := if_neg h
theorem mix_mix {K K' : ι → Prop} (h : ∀ i, K i → K' i) (w u' u : ι → Y) : mix K' (mix K w u') u = mix K w (mix K' u' u) := by
  funext i; by_cases a : K i
  · simp [mix, a, h i a]
  · simp [mix, a]
section
variable [Fintype ι] [Fintype Y] [Nonempty Y]
theorem mean_mix (K : ι → Prop) (f : (ι → Y) → ℝ≥0∞) :
    mean (unif (ι → Y)) (fun w => mean (unif (ι → Y)) fun u => f (mix K w u)) = mean (unif (ι → Y)) f := by
  have inv : Involutive fun x : (ι → Y) × (ι → Y) => (mix K x.1 x.2, mix K x.2 x.1) := fun x =>
    Prod.ext (funext fun i => by by_cases a : K i <;> simp [mix, a]) (funext fun i => by by_cases a : K i <;> simp [mix, a])
  have := mean_unif_equiv inv.toPerm fun x => f x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this
theorem mean_redraw (i : ι) (f : (ι → Y) → ℝ≥0∞) :
    mean (unif (ι → Y)) (fun s => mean (unif Y) fun y => f (update s i y)) = mean (unif (ι → Y)) f := by
  have := congrArg (mean · f) (Hop.Moment.unif_redraw (U := fun _ : ι => Y) i PMF.pure)
  simpa only [mean_bind, mean_pure, PMF.bind_pure] using this
end

/-- A point may be sent to a value, or to a point of another oracle that no other point is sent to. -/
theorem lazy_route [Fintype Y] [Nonempty Y] (r : X → Y ⊕ Z) (inj : ∀ x x' z, r x = .inr z → r x' = .inr z → x = x')
    (q : Program X Y α) (T : X → Option Y) (T' : Z → Option Y) (h : ∀ x, T x = (r x).elim some T') :
    lazy (fun _ => unif Y) q T = lazy (fun _ => unif Y) (q.via fun x => (r x).elim pure call : Program Z Y α) T' := by
  induction q generalizing T T' with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T T' h)
  | ask x k ih =>
    have hx := h x
    rw [Prog.via]
    cases e : r x with
    | inl y => rw [e] at hx; rw [lazy_ask_some k hx]; exact ih y T T' h
    | inr z =>
      rw [e] at hx
      show _ = lazy _ (.ask z _) T'
      cases e' : T' z with
      | some y => rw [lazy_ask_some k (hx.trans e'), lazy_ask_some _ e']; exact ih y T T' h
      | none =>
        rw [lazy_ask_none k (hx.trans e'), lazy_ask_none _ e']
        refine congrArg _ (funext fun y => ih y _ _ fun x' => ?_)
        by_cases c : x' = x
        · subst c; simp [e]
        · rw [update_of_ne c, h]
          cases e'' : r x' with
          | inl _ => rfl
          | inr z' => exact (update_of_ne (fun a : z' = z => c (inj _ _ _ (e''.trans (congrArg _ a)) e)) ..).symm

namespace Family
variable (F : Family X ι κ Y)
theorem Known.mono {F : Family X ι κ Y} {S S' : Set ι} (h : ∀ i ∈ S, F.Known S' i) {i} (k : F.Known S i) : F.Known S' i := by
  induction k with
  | pub a => exact .pub a
  | shown a => exact h _ a
  | hash a _ ih => exact .hash a ih
/-- The ideal oracle reads known values alone. -/
theorem read_congr (reads : ∀ n v v', (∀ j ∈ F.ins n, v j = v' j) → F.point n v = F.point n v') {S S' : Set ι} {w w' : ι → Y}
    (hS : ∀ i, F.Known S i ↔ F.Known S' i) (h : ∀ i, F.Known S i → w i = w' i) (x : X) : F.read w S x = F.read w' S' x := by
  have e : (fun n => F.Live n ∧ F.Open S n ∧ F.point n w = x) = fun n => F.Live n ∧ F.Open S' n ∧ F.point n w' = x := by
    funext n; refine propext (and_congr_right fun _ => ⟨fun a => ?_, fun a => ?_⟩)
    · exact ⟨fun j hj => (hS j).1 (a.1 j hj), (reads n w w' fun j hj => h j (a.1 j hj)).symm.trans a.2⟩
    · exact ⟨fun j hj => (hS j).2 (a.1 j hj), (reads n w w' fun j hj => h j ((hS j).2 (a.1 j hj))).trans a.2⟩
  unfold read
  by_cases c : ∃ n, F.Live n ∧ F.Open S n ∧ F.point n w = x
  · have c' : ∃ n, F.Live n ∧ F.Open S' n ∧ F.point n w' = x := e ▸ c
    have : c.choose = c'.choose := by congr 1
    rw [dif_pos c, dif_pos c', ← this]
    have sp := c.choose_spec
    generalize c.choose = n at sp
    cases n with
    | inl i => exact congrArg pure (h i (.hash sp.1 sp.2.1))
    | inr k => rfl
  · rw [dif_neg c, dif_neg (e ▸ c)]
end Family
end Vrf.Hash.Delay
