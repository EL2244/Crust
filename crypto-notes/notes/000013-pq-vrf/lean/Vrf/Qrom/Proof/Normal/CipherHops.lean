import Vrf.Qrom.Proof.Normal.CipherForms
/-! # The two hops on the cipher: H avoids the taken keys, and values are planted -/
noncomputable section
namespace Vrf.Qrom.Normal.Cipher
open Classical Vrf.Core Function Vrf.Math
open Common hiding right map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false

/-- Each number is at most the other plus c. -/
def Near (c a b : ℝ≥0∞) : Prop := a ≤ b + c ∧ b ≤ a + c
theorem Near.mean {W : Type} (μ : PMF W) {c f g : W → ℝ≥0∞} (h : ∀ w, Near (c w) (f w) (g w)) :
    Near (mean μ c) (mean μ f) (mean μ g) :=
  ⟨(mean_mono _ fun w _ => (h w).1).trans (mean_add ..).le, (mean_mono _ fun w _ => (h w).2).trans (mean_add ..).le⟩
theorem Near.each {W : Type} (μ : PMF W) {c} {f g : W → ℝ≥0∞} (h : ∀ w, Near c (f w) (g w)) : Near c (Common.mean μ f) (Common.mean μ g) :=
  mean_const μ c ▸ Near.mean μ h
theorem Near.trans {c c' a b e} (h : Near c a b) (h' : Near c' b e) : Near (c + c') a e :=
  ⟨h.1.trans ((add_le_add h'.1 le_rfl).trans (by rw [add_assoc, add_comm c'])),
   h'.2.trans ((add_le_add h.2 le_rfl).trans (by rw [add_assoc]))⟩
theorem Near.mono {c c' a b} (h : Near c a b) (l : c ≤ c') : Near c' a b :=
  ⟨h.1.trans (add_le_add le_rfl l), h.2.trans (add_le_add le_rfl l)⟩
theorem Near.of_abs {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : |a.toReal - b.toReal| ≤ c) : Near (.ofReal c) a b := by
  have key {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal - b.toReal ≤ c) : a ≤ b + .ofReal c := by
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  exact ⟨key ha hb (abs_le.1 h).2, key hb ha (by linarith [(abs_le.1 h).1])⟩
theorem Near.abs {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : 0 ≤ c) (h : Near (.ofReal c) a b) :
    |a.toReal - b.toReal| ≤ c :=
  abs_le.2 ⟨by linarith [toReal_le_add_ofReal ha hc h.2], by linarith [toReal_le_add_ofReal hb hc h.1]⟩

variable {K X Seed In : Type} [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  {key : Seed → Bool → K} {b : K → X} {B : Finset In} {A : (cipher key b B).Player Prop} {j q d h : ℕ}
  (hA : ∀ i, Counted all all j q d h (A i)) (P : K → Equiv.Perm X) (pk : Seed × X × X) (t : B → K) (out : B → X) (v : K → X)
include hA in
/-- The first hop, by close samples. -/
theorem avoid_hop (S : Finset K) {ε : ℝ} (hε : S.card / Fintype.card K ≤ ε) : Near (.ofReal √(work (j * q) d h * ε))
    (mean (verdict P pk t out v A (unif K)) ind) (mean (verdict P pk t out v A (Common.given (unif K) (· ∉ S))) ind) := by
  have c := (closed _ _ _ (A pk) all all).2 j q d h (hA pk) |>.2.2.2 _ _ _ all all 1 (reads_answer key b B P pk t out v)
  rw [mul_one, one_mul] at c
  have e0 : 0 ≤ ε := le_trans (by positivity) hε
  rw [mean_ind_true, mean_ind_true]
  refine .of_abs (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    ((closeSamples _ _ (hashLaw (unif K)) (hashLaw _) _ all j q d h ε e0 c (by simp)).1 ?_).2
  rintro (z | x) a
  · exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))
  · exact avoid_share S hε a
theorem verdict_congr {μ : PMF K} {v' : K → X} (e : ∀ a ∈ μ.support, v a = v' a) :
    verdict P pk t out v A μ = verdict P pk t out v' A μ := fits_eq fun g hg => by
  rw [fixed_answer, fixed_answer]
  congr 1; funext c
  rcases c with (c | z) | o | a | x
  exacts [rfl, rfl, rfl, a.elim, e _ (hg (.inr x))]

/-- The cipher with k + c a sent to y a - k under each key a. -/
def planted (c y : K → X) (k : X) (a : K) : Equiv.Perm X := Equiv.swap (P a (k + c a)) (y a - k) * P a
theorem planted_at (c y : K → X) (k a) : planted P c y k a (k + c a) + k = y a := by simp [planted]
theorem mean_planted (c : K → X) (k : X) (φ : (K → Equiv.Perm X) → ℝ≥0∞) :
    mean (unif _) (fun P => mean (unif (K → X)) fun y => φ (planted P c y k)) = mean (unif _) φ :=
  mean_flip (fun u => (planted u.1 c u.2 k, fun a => u.1 a (k + c a) + k)) (fun u => by
    refine Prod.ext (funext fun a => ?_) (funext fun a => planted_at ..)
    simp [planted, Equiv.swap_comm (u.2 a - k), ← mul_assoc]) φ
/-- A pair of the cipher changes at two values of k. -/
theorem planted_rare (c y : K → X) (z : K × Bool × X) :
    mean (unif X) (fun k => ind (both (planted P c y k z.1) z.2 ≠ both (P z.1) z.2)) ≤ .ofReal (2 / Fintype.card X) := by
  obtain ⟨a, dir, x⟩ := z
  let w := both (P a) (dir, x)
  let u := if dir then x else w; let u' := if dir then w else x
  refine (mean_ind_mono _ (E' := fun k => k ∈ ({u - c a, y a - u'} : Set X)) fun k _ n => ?_).trans
    ((mean_unif_set _ 2 ((Set.encard_insert_le ..).trans (by simp; rfl))).trans (le_of_eq ?_))
  · by_contra m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at m
    have m₁ : k + c a ≠ u := fun e => m.1 (eq_sub_of_add_eq e)
    have m₂ : u' ≠ y a - k := fun e => m.2 (by rw [e, sub_sub_cancel])
    refine n ?_
    cases dir
    · have : x ≠ P a (k + c a) := fun e => m₁ (by simp [u, w, both, e])
      simp only [both, planted, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Bool.false_eq_true, if_false]
      rw [Equiv.swap_apply_of_ne_of_ne this m₂]
    · exact Equiv.swap_apply_of_ne_of_ne (fun e => m₁ ((P a).injective e).symm) m₂
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]; simp
include hA in
/-- The second hop, by hiding: without the planting, the view does not read k. -/
theorem plant_hop (c y : K → X) (μ : PMF K) : Near (.ofReal √(work (j * q) d h * (2 / Fintype.card X)))
    (mean (unif X) fun k => mean (verdict (planted P c y k) pk t out v A μ) ind) (mean (verdict P pk t out v A μ) ind) := by
  have at' (g) : Near (.ofReal √(work (j * q) d h * (2 / Fintype.card X)))
      (mean (fixed g (sample (unif X) >>= fun k => (A pk).via (answer key b B (planted P c y k) pk t out v))) ind)
      (mean (fixed g ((A pk).via (answer key b B P pk t out v))) ind) := by
    have := (hideTables _ X Unit Prop _ (unif X) (fun _ => ()) (fun k => seen key b B (planted P c y k) pk t out v g)
      (fun _ => seen key b B P pk t out v g) (A pk) (fun _ y => y) all j q d h (2 / Fintype.card X) (by positivity) (hA pk)
      (by simp) fun _ z => ?_).2
    · simp only [wins, mean_const] at this
      simp only [fixed_seq, fixed_sample, mean_bind, fixed_answer]
      exact .of_abs (mean_ne_top _ fun _ => mean_ind_le_one _ id) (mean_ind_ne_top _ id) this
    · simp only [true_and, ind_true, mean_const, mul_one]
      rcases z with (z | z) | o | a | x
      exacts [planted_rare P c y z, by simp [seen, ind], by simp [seen, ind], a.elim, by simp [seen, ind]]
  rw [← mean_bind, verdict, show ((unif X).bind fun k => verdict (planted P c y k) pk t out v A μ) = _ from (Env.law_sample_seq ..).symm]
  exact ⟨fits_le fun g _ => (at' g).1, fits_le fun g _ => (at' g).2⟩
end Vrf.Qrom.Normal.Cipher
