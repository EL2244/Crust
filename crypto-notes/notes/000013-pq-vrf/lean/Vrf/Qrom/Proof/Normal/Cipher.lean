import Vrf.Qrom.Proof.Normal.CipherHops
/-! # The cipher instance -/
noncomputable section
namespace Vrf.Qrom.Normal.Cipher
open Classical Vrf.Core Function Vrf.Math
open Common hiding right map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K X Seed In : Type} [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  {key : Seed → Bool → K} {b : K → X} {B : Finset In} {A : (cipher key b B).Player Prop} {j q d h : ℕ}

/-- Uniform values written at distinct points of a uniform table. -/
theorem mean_written {I : Type} [Fintype I] [DecidableEq I] {e : I → K} (he : Injective e) (φ : (K → X) → ℝ≥0∞) :
    mean (unif (K → X)) (fun y => mean (unif (I → X)) fun w => φ (extend e w y)) = mean (unif _) φ :=
  mean_flip (fun u => (extend e u.2 u.1, u.1 ∘ e)) (fun u => Prod.ext (funext fun a => by
    by_cases m : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := m; exact he.extend_apply ..
    · exact (extend_apply' _ _ _ m).trans (extend_apply' _ _ _ m)) (funext fun i => he.extend_apply ..)) φ
/-- The simulator's draws, in another order. -/
def regroup : (K → X) × (Bool ⊕ B → X) ≃ (X × X) × (K ⊕ B → X) where
  toFun u := ((u.2 (.inl false), u.2 (.inl true)), Sum.elim u.1 fun e => u.2 (.inr e))
  invFun u := (fun a => u.2 (.inl a), Sum.elim (cond · u.1.2 u.1.1) fun e => u.2 (.inr e))
  left_inv _ := Prod.ext rfl (funext (by rintro ((_ | _) | _) <;> rfl))
  right_inv _ := Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))
variable {s : Seed} {t : B → K} (inj : Injective (Sum.elim (key s) t)) {μ : PMF K} (off : ∀ a ∈ μ.support, a ∉ taken key t s)
theorem mem_taken {a : K} : a ∈ taken key t s ↔ ∃ i, Sum.elim (key s) t i = a := by
  simp [taken, eq_comm (a := a), or_assoc]
include inj off in
theorem ideal_side (P : K → Equiv.Perm X) : mean (unif (X × X)) (fun u => mean (unif (K ⊕ B → X)) fun y =>
    mean (verdict P (s, u) t (fun e => y (.inr e)) (fun a => y (.inl a)) A μ) ind) = mean (unif (K → X)) fun y =>
      mean (verdict P (s, y (key s false), y (key s true)) t (fun e => y (t e)) y A μ) ind := by
  rw [← mean_written inj, ← mean_unif_prod fun u : (X × X) × (K ⊕ B → X) =>
    mean (verdict P (s, u.1) t (fun e => u.2 (.inr e)) (fun a => u.2 (.inl a)) A μ) ind, ← mean_unif_congr regroup, mean_unif_prod]
  refine mean_congr _ fun y _ => mean_congr _ fun w _ => ?_
  have e (i) : extend (Sum.elim (key s) t) w y (Sum.elim (key s) t i) = w i := inj.extend_apply ..
  rw [show extend _ w y (key s false) = _ from e (.inl false), show extend _ w y (key s true) = _ from e (.inl true),
    show (fun x => extend _ w y (t x)) = _ from funext fun x => e (.inr x),
    verdict_congr (v := extend _ w y) (v' := y) (e := fun a m => extend_apply' _ _ _ fun u => off a m (mem_taken.2 u))]
  rfl
include inj off in
theorem real_side (k : X) : let c a := if a = key s false ∨ a = key s true then b a else 0
    mean (unif _) (fun P => mean (verdict P (pub key b P s k) t (fun e => P (t e) k + k) (fun a => P a k + k) A μ) ind) =
      mean (unif _) fun P => mean (unif (K → X)) fun y =>
        mean (verdict (planted P c y k) (s, y (key s false), y (key s true)) t (fun e => y (t e)) y A μ) ind := by
  intro c
  rw [← mean_planted c k]
  refine mean_congr _ fun P _ => mean_congr _ fun y _ => ?_
  have out (a) (m : ¬ (a = key s false ∨ a = key s true)) : planted P c y k a k + k = y a := by
    simpa only [c, if_neg m, add_zero] using planted_at P c y k a
  have at' (a) (m : a = key s false ∨ a = key s true) : planted P c y k a (k + b a) + k = y a := by
    simpa only [c, if_pos m] using planted_at P c y k a
  rw [pub, at' _ (.inl rfl), at' _ (.inr rfl), funext fun e => out (t e) fun m => m.elim
      (fun m => Sum.inr_ne_inl (@inj (.inr e) (.inl false) m)) fun m => Sum.inr_ne_inl (@inj (.inr e) (.inl true) m),
    verdict_congr (v' := y) (e := fun a m => out a fun u => off a m
      ((mem_taken (key := key) (s := s) (t := t)).2 (u.elim (⟨.inl false, ·.symm⟩) (⟨.inl true, ·.symm⟩))))]
theorem card_taken : ((taken key t s).card : ℝ) ≤ B.card + 2 := by
  have : (taken key t s).card ≤ B.card + 2 := (Finset.card_union_le ..).trans
    (add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_le_two)
  exact_mod_cast this

theorem cipher_near (ne : ∀ s, key s false ≠ key s true) (hA : ∀ i, Counted all all j q d h (A i))
    (few : (B.card : ℝ) + 2 < Fintype.card K) :
    Near (.ofReal √(work (j * q) d h * ((B.card + 2) / Fintype.card K)) + (.ofReal √(work (j * q) d h * (2 / Fintype.card X)) +
        (B.card + 2) ^ 2 / Fintype.card K))
      ((beside (idealCipher K X) (.random fun _ => unif K)).law ((cipher key b B).bare.run A ()) True)
      ((beside (idealCipher K X) (.random fun _ => unif K)).law (((keyless key b B).game fun _ => unif X).run A ()) True) := by
  let μ (s) (t : B → K) := Common.given (unif K) (· ∉ taken key t s)
  have off (s t) : ∀ a ∈ (μ s t).support, a ∉ taken key t s := fun a =>
    avoids (by exact_mod_cast (card_taken (key := key) (s := s) (t := t)).trans_lt few)
  rw [real_form, ideal_form, ← mean_ind_true, ← mean_ind_true]
  simp only [mean_bind]
  refine .trans (.each _ fun P => .each _ fun s => .each _ fun k => .each _ fun t => avoid_hop hA _ _ _ _ _ (taken key t s)
    (div_le_div_of_nonneg_right card_taken (by positivity))) ?_
  rw [mean_comm, mean_unif_prod, mean_unif_prod]
  refine .each _ fun s => ?_
  simp only [mean_comm (unif X) (unif (B → K)), mean_comm (unif (K → Equiv.Perm X)) (unif (B → K)),
    mean_comm (unif (X × X)) (unif (B → K))]
  refine (Near.mean _ (c := fun t => .ofReal √(work (j * q) d h * (2 / Fintype.card X)) + ind (¬ Injective (Sum.elim (key s) t)))
    fun t => ?_).mono ?_
  · by_cases inj : Injective (Sum.elim (key s) t)
    · rw [ind_neg (not_not.2 inj), add_zero, mean_comm, mean_comm (unif (X × X))]
      simp only [real_side inj (off s t), ideal_side inj (off s t), μ]
      rw [mean_comm]
      refine .each _ fun P => ?_
      rw [mean_comm]
      exact .each _ fun y => plant_hop hA ..
    · rw [ind_pos inj]
      exact ⟨(mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ id).trans (le_add_left le_add_self),
        (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ id).trans (le_add_left le_add_self)⟩
  · rw [mean_add, mean_const]
    exact add_le_add le_rfl ((mean_clash (ne s)).trans (by simp))

theorem _root_.Vrf.Qrom.Normal.cipherInstance : Instance := fun K X Seed In _ _ _ _ _ _ key b B A j q d h ne hA => by
  intro W t δ
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have t0 : 2 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have main : δ ≤ √(2 * W / Fintype.card X) + √(W * t / Fintype.card K) + t ^ 2 / Fintype.card K := by
    by_cases few : t < Fintype.card K
    · have := cipher_near ne hA few
      rw [show ((B.card + 2) ^ 2 / Fintype.card K : ℝ≥0∞) = .ofReal (t ^ 2 / Fintype.card K) by
          rw [ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add (by positivity) (by positivity)]; simp,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at this
      refine (this.abs (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (by positivity)).trans (le_of_eq ?_)
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm _ (2 : ℝ)]; ring
    · have one : 1 ≤ t ^ 2 / Fintype.card K := (one_le_div hK).2 (by nlinarith [not_lt.1 few])
      have : δ ≤ 1 := abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 ((Env.pr_le_one ..).trans (le_add_of_nonneg_right (Env.pr_nonneg ..))),
        sub_le_iff_le_add.2 ((Env.pr_le_one ..).trans (le_add_of_nonneg_right (Env.pr_nonneg ..)))⟩
      exact this.trans (one.trans (le_add_of_nonneg_left (by positivity)))
  refine ⟨main, fun eK hB hW => main.trans ?_, keyless_still⟩
  have hB : t ≤ 2 ^ 64 + 2 := add_le_add (by exact_mod_cast hB) le_rfl
  have W0 : 0 ≤ W := sq_nonneg _
  rw [eK, add_assoc]
  refine add_le_add le_rfl ?_
  have a : √(W * t / (2 ^ 256 : ℕ)) ≤ 3 / 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by
    refine (div_le_div_of_nonneg_right (mul_le_mul hW hB (by linarith) (by positivity)) (by positivity)).trans (by norm_num)⟩
  have c : t ^ 2 / (2 ^ 256 : ℕ) ≤ 1 / 2 ^ 33 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hB 2) (by positivity)).trans (by norm_num)
  linarith
end Vrf.Qrom.Normal.Cipher
