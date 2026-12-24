import Vrf.Math.Tape
import Vrf.Hash.Walk.Proof.Tails
/-! Uniform tables: known parts, programmed points, and the chain of tables as a function of its streams. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Function Common.Subgaussian Vrf.Tape
open scoped ENNReal
variable {W X J Y Z : Type} [Fintype Y] [Nonempty Y]

theorem unif_eq_pi [Fintype W] [DecidableEq W] : unif (W → Y) = Subgaussian.pi fun _ => unif Y := by
  ext g; simp [pi_apply, ENNReal.inv_pow]
theorem mean_update [Fintype W] [DecidableEq W] (w : W) (F : (W → Y) → ℝ≥0∞) :
    mean (unif (W → Y)) F = mean (unif Y) fun v => mean (unif (W → Y)) fun g => F (update g w v) := by
  rw [unif_eq_pi]; convert pi_update (fun _ : W => unif Y) w F
theorem mean_comp [Fintype W] [DecidableEq W] [Fintype Z] [Nonempty Z] {f : Y → Z} (h : (unif Y).map f = unif Z) (F : (W → Z) → ℝ≥0∞) :
    mean (unif (W → Y)) (fun g => F (f ∘ g)) = mean (unif (W → Z)) F := by
  rw [unif_eq_pi, unif_eq_pi, ← h, pi_map (fun _ : W => unif Y) fun _ => f, mean_map]; rfl
/-- The table I under the known part T. -/
def fill (T : W → Option Y) (I : W → Y) (w : W) : Y := (T w).getD (I w)
omit [Fintype Y] [Nonempty Y] in
theorem fill_some {T : W → Option Y} {w v} (h : T w = some v) (I : W → Y) : fill T I w = v := by simp [fill, h]
theorem mean_fill [Fintype W] [DecidableEq W] {T : W → Option Y} {w} (h : T w = none) (F : (W → Y) → ℝ≥0∞) :
    mean (unif (W → Y)) (fun I => F (fill T I)) =
      mean (unif Y) fun v => mean (unif (W → Y)) fun I => F (fill (update T w (some v)) I) := by
  rw [mean_update w]; congr 1; funext v; congr 1; funext I; congr 1; funext x
  by_cases e : x = w
  · subst e; simp [fill, h]
  · simp [fill, update_of_ne e]

/-- **Programming.** Points p may depend on the old table and on the new values, if the new table determines them. -/
theorem mean_program [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J] (p : (X → Y) → (J → Y) → J → X) (P : (X → Y) → J → X)
    (inj : ∀ g v, Injective (p g v)) (back : ∀ g v, P (extend (p g v) v g) = p g v) (F : (X → Y) → ℝ≥0∞) :
    mean (unif (X → Y)) F = mean (unif (X → Y)) fun g => mean (unif (J → Y)) fun v => F (extend (p g v) v g) := by
  let Φ (u : (X → Y) × (J → Y)) : (X → Y) × (J → Y) := (extend (p u.1 u.2) u.2 u.1, u.1 ∘ p u.1 u.2)
  have hΦ : Injective Φ := fun (g, v) (g', v') e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have e₃ : p g v = p g' v' := by rw [← back, ← back g', e₁]
    dsimp only at e₁ e₂
    rw [← e₃] at e₁ e₂
    refine Prod.ext (funext fun x => ?_) (funext fun j => ?_)
    · by_cases h : ∃ j, p g v j = x
      · obtain ⟨j, rfl⟩ := h; exact congrFun e₂ j
      · simpa [extend_apply' _ _ _ h] using congrFun e₁ x
    · simpa [(inj g v).extend_apply] using congrFun e₁ (p g v j)
  have := mean_unif_equiv (Equiv.ofBijective Φ (Finite.injective_iff_bijective.1 hΦ)) fun u => F u.1
  simp only [mean_unif_prod, mean_const] at this
  exact this.symm

theorem unif_map_of_prod {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (e : A ≃ B × C) : (unif A).map (fun a => (e a).1) = unif B :=
  ext_mean fun φ => by rw [mean_map, mean_unif_congr e fun u => φ u.1, mean_unif_prod]; simp

/-! ## The chain -/
variable {t q Q : ℕ}
abbrev Streams (t q Q : ℕ) := (Fin q → Fin t) × (Fin Q → Fin t)
def Gm (u : Streams t q Q) (m : ℕ) : ℕ := G (first u.1 (min_le_right m q)) u.2
def chain : (k : ℕ) → (Fin k → Streams t q Q) → ℕ → ℕ
  | 0, _, m => m
  | k + 1, ω, m => chain k (Fin.tail ω) (Gm (ω 0) m)
theorem le_chain (k : ℕ) (ω : Fin k → Streams t q Q) (a : ℕ → ℕ) (m : ℕ) (h : a 0 ≤ m)
    (H : ∀ j : Fin k, a (j + 1) ≤ Gm (ω j) (a j)) : a k ≤ chain k ω m := by
  induction k generalizing a m with
  | zero => exact h
  | succ k ih =>
    exact ih _ (fun n => a (n + 1)) _ ((H 0).trans (G_first_mono _ _ (min_le_min_right _ h) _)) fun j => H j.succ
theorem le_Gm (u : Streams t q Q) (m : ℕ) (C R : Finset (Fin q)) (hC : ∀ n ∈ C, (n : ℕ) < m) (hQ : #C ≤ Q)
    (hR : ∀ n ∈ R, (n : ℕ) < m ∧ n ∉ C ∧ ((∃ c ∈ C, u.1 c = u.1 n) ∨ ∃ i : Fin Q, (i : ℕ) < Q - #C ∧ u.2 i = u.1 n)) :
    #R ≤ Gm u m := by
  let f : Fin (min m q) ↪ Fin q := Fin.castLEEmb (min_le_right m q)
  have card (S : Finset (Fin q)) (h : ∀ n ∈ S, (n : ℕ) < m) : #({n | f n ∈ S} : Finset _) = #S := by
    rw [← card_map f]; congr 1; ext n
    simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, a, b⟩ => b ▸ a, fun a => ⟨⟨n, lt_min (h n a) n.2⟩, a, rfl⟩⟩
  rw [← card R fun n h => (hR n h).1]
  refine (card_le_card fun n hn => ?_).trans (le_G _ _ (C := {n | f n ∈ C}) ((card C hC).trans_le hQ))
  obtain ⟨-, a, b⟩ := hR _ (mem_filter.1 hn).2
  simp only [passes, mem_filter, mem_univ, true_and, card C hC]
  exact ⟨a, b.imp_left fun ⟨c, hc, e⟩ => ⟨⟨c, lt_min (hC c hc) c.2⟩, hc, e⟩⟩
theorem mean_misses [NeZero t] (Q : ℕ) (v : Fin t) :
    mean (unif (Fin Q → Fin t)) (fun b => ind (∀ i, b i ≠ v)) = ((t - 1 : ℕ) / t) ^ Q := by
  induction Q with
  | zero => simp [ind]
  | succ Q ih =>
    have := mean_mem (univ.erase v)
    simp only [mem_erase, mem_univ, and_true, card_erase_of_mem, card_univ, Fintype.card_fin] at this
    simp only [mean_cons, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mean_mul, ih, mean_mul_const, this]
    rw [pow_succ']
theorem mean_chain [NeZero t] (k m : ℕ) (h : m ≤ q) (φ : ℕ → ℝ≥0∞) :
    mean (unif (Fin k → Streams t q Q)) (fun ω => φ (chain k ω m)) = mean (tables t Q k m) φ := by
  induction k generalizing m with
  | zero => simp [chain, tables]
  | succ k ih =>
    rw [mean_cons, tables, mean_bind, mean_table, mean_unif_prod, ← mean_first h]
    congr 1; funext a; congr 1; funext b
    have : Gm (a, b) m = G (first a h) b :=
      le_antisymm (G_first_mono a b (min_le_left ..) h) (G_first_mono a b (le_min le_rfl h) _)
    rw [← ih _ ((G_le ..).trans h), ← this]; rfl
end Vrf.Hash.Walk
