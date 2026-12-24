import Vrf.Hash.Delay.Proof.Base
import Vrf.Hash.Statement.Model
/-! # Tools for the two chances of a family: guesses and coincidences -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum.Textbook Function Finset
open scoped ENNReal
variable {ι τ Y α β : Type}

theorem pr_or_le (p : PMF α) (E E' : α → Prop) : pr p (fun a => E a ∨ E' a) ≤ pr p E + pr p E' := by
  simp only [pr_mean]; exact toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) (mean_ind_or_le ..)
theorem pr_exists_le (p : PMF α) (T : Finset τ) (E : τ → α → Prop) {γ : ℝ} (h : ∀ t ∈ T, pr p (E t) ≤ γ) :
    pr p (fun a => ∃ t ∈ T, E t a) ≤ #T * γ := by
  induction T using Finset.induction_on with
  | empty => simp [pr]
  | insert t T ht ih =>
    simp only [exists_mem_insert, card_insert_of_notMem ht]
    have := ih fun s hs => h s (mem_insert_of_mem hs)
    have := h t (mem_insert_self ..)
    have := pr_or_le p (E t) fun a => ∃ s ∈ T, E s a
    push_cast; linarith
theorem pr_none (p : PMF α) {E : α → Prop} (h : ∀ a, ¬ E a) : pr p E = 0 := by simp [pr, h]
/-- A bound for each pair. -/
theorem pr_pairs [Fintype τ] (p : PMF α) (f : α → τ → β) {γ : ℝ} (g0 : 0 ≤ γ) (h : ∀ s t, s ≠ t → pr p (fun v => f v s = f v t) ≤ γ) :
    pr p (fun v => ¬ Injective (f v)) ≤ (Fintype.card τ : ℝ) ^ 2 / 2 * γ := by
  let n := Fintype.equivFin τ
  let T : Finset (τ × τ) := {x | n x.1 < n x.2}
  have c : (#T : ℝ) ≤ (Fintype.card τ : ℝ) ^ 2 / 2 := by
    have e : #T = #({x | n x.2 < n x.1} : Finset (τ × τ)) := card_bij (fun x _ => x.swap) (by simp [T]) (by simp) (by simp [T])
    have d : Disjoint T ({x | n x.2 < n x.1} : Finset (τ × τ)) := disjoint_filter.2 fun x _ l => l.asymm
    have := card_le_univ (T.disjUnion _ d)
    rw [card_disjUnion, ← e, Fintype.card_prod] at this
    have : ((#T + #T : ℕ) : ℝ) ≤ (Fintype.card τ * Fintype.card τ : ℕ) := Nat.cast_le.2 this
    push_cast at this; nlinarith
  refine le_trans (pr_mono _ fun v hv => ?_) ((pr_exists_le _ T (fun x v => f v x.1 = f v x.2) fun x hx => ?_).trans
    (mul_le_mul_of_nonneg_right c g0))
  · obtain ⟨s, t, e, ne⟩ := not_injective_iff.1 hv
    rcases lt_or_gt_of_ne (n.injective.ne ne) with l | l
    exacts [⟨(s, t), by simpa [T] using l, e⟩, ⟨(t, s), by simpa [T] using l, e.symm⟩]
  · exact h _ _ fun e => (mem_filter.1 hx).2.ne (congrArg n e)
variable [Fintype ι] [Fintype Y] [Nonempty Y]
/-- f takes each value with chance at most γ. -/
def Spread (f : Y → β) (γ : ℝ) : Prop := ∀ b, pr (unif Y) (f · = b) ≤ γ
theorem pr_at {f : Y → β} {γ : ℝ} (h : Spread f γ) (i : ι) (b : (ι → Y) → β) (hb : ∀ u y, b (update u i y) = b u) :
    pr (unif (ι → Y)) (fun u => f (u i) = b u) ≤ γ := by
  refine pr_le_of_mean (ENNReal.toReal_nonneg.trans (h (f (Classical.arbitrary Y)))) ?_
  rw [← mean_redraw i]
  exact mean_le _ fun u _ => by simpa only [update_self, hb] using mean_le_of_pr (h (b u))
/-- A guess at one of the unknown values in T. -/
theorem pr_guess {f : Y → β} {γ : ℝ} (h : Spread f γ) (K : ι → Prop) (w : ι → Y) (T : Finset ι) (b : β) :
    pr (unif (ι → Y)) (fun u => ∃ i ∈ T, ¬ K i ∧ f (mix K w u i) = b) ≤ #T * γ :=
  pr_exists_le _ T _ fun i _ => le_trans (pr_mono _ fun u a => (congrArg f (mix_off (w := w) (u := u) a.1)).symm.trans a.2) (pr_at h i (fun _ => b) fun _ _ => rfl)
theorem pr_guess_of [Fintype τ] {f : Y → β} {γ : ℝ} (h : Spread f γ) (K : ι → Prop) (w : ι → Y) (a : τ → ι) (b : β) :
    pr (unif (ι → Y)) (fun u => ∃ t, ¬ K (a t) ∧ f (mix K w u (a t)) = b) ≤ Fintype.card τ * γ :=
  le_trans (pr_mono _ fun _ ⟨t, x⟩ => ⟨t, mem_univ t, x⟩) (pr_exists_le _ univ _ fun t _ => by
    simpa using pr_guess h K w {a t} b)
/-- The birthday bound. -/
theorem pr_birthday [Fintype τ] {f : Y → β} {γ : ℝ} (h : Spread f γ) (a : τ → ι) (ha : Injective a) :
    pr (unif (ι → Y)) (fun v => ¬ Injective fun t => f (v (a t))) ≤ (Fintype.card τ : ℝ) ^ 2 / 2 * γ :=
  pr_pairs _ _ (ENNReal.toReal_nonneg.trans (h (f (Classical.arbitrary Y)))) fun s t ne =>
    pr_at h _ (fun v => f (v (a t))) fun u y => by rw [update_of_ne (ha.ne ne).symm]
/-- The birthday bound for pairs of values. -/
theorem pr_birthday₂ [Fintype τ] {f : Y → β} {γ : ℝ} (h : Spread f γ) (a b : τ → ι) (ha : Injective a) (hb : Injective b)
    (ab : ∀ t t', a t ≠ b t') :
    pr (unif (ι → Y)) (fun v => ¬ Injective fun t => (f (v (a t)), f (v (b t)))) ≤ (Fintype.card τ : ℝ) ^ 2 / 2 * γ ^ 2 := by
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (h (f (Classical.arbitrary Y)))
  refine pr_pairs _ _ (by positivity) fun s t ne => pr_le_of_mean (by positivity) ?_
  rw [← mean_redraw (a s), pow_two, ENNReal.ofReal_mul g0]
  simp only [Prod.mk.injEq, update_self, update_of_ne (ha.ne ne).symm, update_of_ne (ab _ _).symm, ind_and, mean_mul_const]
  refine (mean_mono _ fun u _ => mul_le_mul_left (mean_le_of_pr (h _)) _).trans ?_
  rw [mean_mul]
  exact mul_le_mul_right (mean_le_of_pr (pr_at h _ (fun v => f (v (b t))) fun u y => by rw [update_of_ne (hb.ne ne).symm])) _
/-- The condition `rare` of `Family.Ok`. -/
def Family.Rare {X κ : Type} (F : Family X ι κ Y) (ε : ℝ) : Prop := pr (unif (ι → Y)) (¬ F.good ·) ≤ ε
/-- The first k of n bytes. -/
theorem spread_cut {n : ℕ} (k : ℕ) (h : k ≤ n) : Spread (fun y : Str n => cut k y h) (1 / 256 ^ k) := fun b => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine pr_le_of_mean (by positivity) ((mean_unif_set {y : Str (k + m) | cut k y h = b} (256 ^ m) ?_).trans (le_of_eq ?_))
  · refine (Set.encard_le_encard_of_injOn (t := Set.univ) (f := fun y (i : Fin m) => y (Fin.natAdd k i)) (Set.mapsTo_univ ..)
      fun y hy y' hy' e => funext fun i => ?_).trans (by simp [Set.encard_univ])
    exact Fin.addCases (fun i => congrFun (hy.trans hy'.symm) i) (fun i => congrFun e i) i
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_add, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    push_cast
    rw [mul_comm, ← ENNReal.mul_div_mul_left 1 (256 ^ k) (c := 256 ^ m) (by simp) (by simp), mul_one]
theorem spread_node : Spread (fun y : Node => y) (1 / 2 ^ 256) := by
  have := spread_cut (n := 32) 32 le_rfl
  rwa [show (256 : ℝ) ^ 32 = 2 ^ 256 by norm_num] at this
theorem spread_half : Spread (fun y : Node => cut 16 y) (1 / 2 ^ 128) := by
  have := spread_cut (n := 32) 16 (by decide)
  rwa [show (256 : ℝ) ^ 16 = 2 ^ 128 by norm_num] at this
end Vrf.Hash.Delay
