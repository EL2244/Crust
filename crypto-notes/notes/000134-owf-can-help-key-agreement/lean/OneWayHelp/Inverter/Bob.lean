import OneWayHelp.Inverter.Codewords
import OneWayHelp.Inverter.Replace
import OneWayHelp.Inverter.Sizes
import OneWayHelp.Inverter.Tensorization
import Shared.Probability.Part

/-!
# An added key for Bob

The added key is like the `2^(τ - κ)` real ones, except that its pad was chosen. So it does at most `2^κ` times as well
as they do together. To come anywhere near this, the query has to predict the pad, which means predicting the chosen
codeword at fresh positions. But the forbidden pairs ensure that it has not seen that codeword.
-/

noncomputable section
namespace OneWayHelp.Bob
open SessionData

variable {κ : Param}

/-- The chance that a new key of Bob shows the record `c`, summed over all the pads. -/
def anyPad (D : SessionData κ) (c : Record κ) : ℝ :=
  ∑ ρ : Reply κ, (unif (Outcome κ)).pr fun o => c ∈ D.addedB o.2.1 (o.2.2, ρ)

theorem ex_part {Ω X : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {get : Ω → X} {set : Ω → X → Ω}
    (h : IsPart get set) (φ : Ω → ℝ) : (unif Ω).ex φ = (unif Ω).ex fun ω => (unif X).ex fun x => φ (set ω x) :=
  congrArg (fun μ : Law ℝ => μ.ex id) (h.law_eq φ)

theorem ex_anyPad_le (c : Record κ) :
    ((unif (SessionData κ)).ex fun D => anyPad D c) ≤
      2 ^ κ.real * (unif (SessionData κ)).pr fun D => c ∈ D.records := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ b', c.UsesB b' → b' = b := ⟨(c.2.map Prod.fst).getD default, fun _ ⟨_, h⟩ => by simp [h]⟩
  have part : IsPart (fun D : SessionData κ => D.entryB b) fun D => D.putB b :=
    ⟨by simp [putB], by simp [putB], by simp [putB]⟩
  have ratio : (2 : ℝ) ^ κ.real = Fintype.card (Reply κ) * (1 / Fintype.card (AddressB κ)) := by
    rw [size_str_pow, size_addressB, mul_one_div, ← Real.rpow_sub two_pos, sub_sub_cancel]
  rw [← ex_ind, ex_part part fun D => ind (c ∈ D.records), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun D => ?_
  rw [anyPad, sum_eq_card_mul_ex_unif, ratio, mul_assoc, ex_unif_pair, Law.ex_comm (unif (Positions κ)),
    ← Law.ex_const_mul _ (1 / _)]
  refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun ρ => ?_) (Nat.cast_nonneg _)
  rw [pr_unif_snd fun p : AddressB κ × Positions κ => c ∈ D.addedB p.1 (p.2, ρ), ex_ind, ← pr_unif_eq b,
    ← Law.pr_prod_and, unif_prod_unif]
  refine Law.pr_mono _ fun p h => ?_
  obtain ⟨uses, shows⟩ := mem_addedB.1 h
  exact ⟨hb _ uses, hb _ uses ▸ shows⟩

/-- The crude bound, for every exponent. -/
theorem loss {q : ℝ} (hq : 2 ≤ q) : HasFactor q (newB (κ := κ)) records (2 ^ κ.real) :=
  .of_cover hq (fun (D : SessionData κ) (ρ : Reply κ) (o : Outcome κ) => D.addedB o.2.1 (o.2.2, ρ))
    (fun (D : SessionData κ) (act : Action κ) (o : Outcome κ) =>
      ⟨act.2 + bitsAt (D.frame.code act.1) o.2.2, fun _ (h : _ ∈ D.newB act o) => h.1⟩) ex_anyPad_le

/-- Bets on the pad win more than `2 ^ (1 - κ⁴)` of their stake so rarely that we can afford a union bound over all the
actions. -/
theorem pr_predicts_le {φ : Outcome κ → Reply κ → ℝ} (hφ : ∀ o ρ, 0 ≤ φ o ρ) (m : Reply κ) :
    ((unif (Word κ)).pr fun w => 2 * 2 ^ (-κ.real ^ 4) * stake (unif _) φ <
      winnings (unif _) φ (fun o => m + bitsAt w o.2.2) ^ 2) ≤ 2 ^ (-κ.real ^ 4) / Fintype.card (Action κ) := by
  refine pr_wins_le _ _ hφ (fun w o => m + bitsAt w o.2.2) (by positivity) (by positivity) fun w => ?_
  refine ((Law.pr_mono _ fun w' h => ?_).trans (pr_agree_le w)).trans ?_
  · have collision : ((unif (Outcome κ)).pr fun o => m + bitsAt w o.2.2 = m + bitsAt w' o.2.2) =
        ((unif (Position κ)).pr fun i => w i.1 i.2 = w' i.1 i.2) ^ Fintype.card (Fin (κ.val ^ 5)) := by
      rw [pr_unif_snd fun p : AddressB κ × Positions κ => m + bitsAt w p.2 = m + bitsAt w' p.2,
        pr_unif_snd fun T => m + bitsAt w T = m + bitsAt w' T, ← pr_unif_forall]
      exact Law.pr_congr _ fun T => (add_right_inj m).trans funext_iff
    have small : (3 / 4 : ℝ) ^ κ.val ^ 5 ≤ 2 ^ (-κ.real ^ 4) := calc
      (3 / 4 : ℝ) ^ κ.val ^ 5 ≤ (3 / 4) ^ (3 * κ.val ^ 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.mul_le_mul_right _ (by omega)).trans (κ.pow_succ_ge 4))
      _ ≤ 2⁻¹ ^ κ.val ^ 4 := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := by rw [Real.rpow_neg zero_le_two, Param.real, ← Nat.cast_pow, Real.rpow_natCast, inv_pow]
    rw [collision, Fintype.card_fin] at h
    exact lt_of_pow_lt_pow_left₀ _ (Law.pr_nonneg ..) (small.trans_lt h)
  · rw [size_position, size_action, ← Real.rpow_sub two_pos, sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact two_rpow_le (by linarith [κ.real_pow_lt 4 11, κ.real_pow_lt 5 11, κ.real_pow_lt 10 11, pow_pos κ.real_pos 11])

section
variable {H : Set (Record κ) → ℝ} (nonneg : ∀ V, 0 ≤ H V) (mono : Monotone H)

/-- What can be earned from each pad, with the old keys of Alice whose label is not `k`. -/
def bets (H : Set (Record κ) → ℝ) (D : SessionData κ) (k : Label κ) (o : Outcome κ) (ρ : Reply κ) : ℝ :=
  H (D.addedB o.2.1 (o.2.2, ρ) ∩ D.avoiding k)

def putCode (D : SessionData κ) (k : Label κ) (w : Word κ) : SessionData κ :=
  { D with frame := { D.frame with code := Function.update D.frame.code k w } }

/-- **The point of the forbidden pairs:** the bets do not depend on the codeword on which they are placed. -/
theorem bets_putCode (D : SessionData κ) (k : Label κ) (w : Word κ) : bets H (putCode D k w) k = bets H D k := by
  funext o ρ
  refine congrArg H (Set.ext fun c => and_congr_left fun avoids => and_congr (forall₃_congr fun a x ha => ?_) .rfl)
  have : (putCode D k w).answerA a = D.answerA a := Prod.ext rfl <| funext fun j =>
    if_congr .rfl (congrArg (fun v : Word κ => (D.frame.passwords j, v (pairing κ j).1))
      (Function.update_of_ne (avoids a x ha) ..)) rfl
  rw [this]

include nonneg mono in
/-- The best action earns a tiny fraction of what all the pads earn together. -/
theorem ex_best_sq_le :
    ((unif (SessionData κ)).ex fun D => (⨆ act, (unif (Outcome κ)).ex fun o => H (D.newB act o)) ^ 2) ≤
      3 * 2 ^ (-κ.real ^ 4) *
        (unif (SessionData κ)).ex fun D => stake (unif (Outcome κ)) fun o ρ => H (D.addedB o.2.1 (o.2.2, ρ)) := by
  let ν := unif (Outcome κ)
  let γ : ℝ := 2 ^ (-κ.real ^ 4)
  have γ0 : 0 ≤ γ := Real.rpow_nonneg zero_le_two _
  let all (D : SessionData κ) : ℝ := stake ν fun o ρ => H (D.addedB o.2.1 (o.2.2, ρ))
  have le_all (D k) : stake ν (bets H D k) ≤ all D :=
    ν.ex_mono fun o => Finset.sum_le_sum fun ρ _ => pow_le_pow_left₀ (nonneg _) (mono Set.inter_subset_left) 2
  -- The stake of an action, if its codeword happens to be one on which the bets do well.
  let lucky (act : Action κ) (D : SessionData κ) : ℝ := ind (2 * γ * stake ν (bets H D act.1) <
    winnings ν (bets H D act.1) (fun o => act.2 + bitsAt (D.frame.code act.1) o.2.2) ^ 2) * stake ν (bets H D act.1)
  have pointwise (D : SessionData κ) :
      (⨆ act, ν.ex fun o => H (D.newB act o)) ^ 2 ≤ 2 * γ * all D + ∑ act, lucky act D := by
    obtain ⟨act, best⟩ := exists_eq_ciSup_of_finite (f := fun act => ν.ex fun o => H (D.newB act o))
    rw [← best]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (le_all D act.1) (by positivity))
      (Finset.single_le_sum (f := fun act => lucky act D) (fun _ _ => mul_nonneg (ind_nonneg _) (stake_nonneg ..))
        (Finset.mem_univ act)))
    change winnings ν (bets H D act.1) (fun o => act.2 + bitsAt (D.frame.code act.1) o.2.2) ^ 2 ≤ _
    have := winnings_sq_le ν (bets H D act.1) fun o => act.2 + bitsAt (D.frame.code act.1) o.2.2
    have := mul_nonneg γ0 (stake_nonneg ν (bets H D act.1))
    simp only [lucky, ind]
    split_ifs <;> linarith
  have rare (act : Action κ) : (unif _).ex (lucky act) ≤ γ / Fintype.card (Action κ) * (unif _).ex all := by
    have part : IsPart (fun D : SessionData κ => D.frame.code act.1) fun D => putCode D act.1 :=
      ⟨by simp [putCode], by simp [putCode], by simp [putCode]⟩
    rw [ex_part part (lucky act), ← Law.ex_const_mul]
    refine Law.ex_mono _ fun D => ?_
    simp only [lucky, bets_putCode, part.get_set, Law.ex_mul_const, ex_ind]
    exact mul_le_mul (pr_predicts_le (fun _ _ => nonneg _) act.2) (le_all D act.1) (stake_nonneg ..) (by positivity)
  refine (Law.ex_mono _ pointwise).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_sum]
  refine (add_le_add le_rfl (Finset.sum_le_sum fun act _ => rare act)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  change _ = 3 * γ * (unif _).ex all
  ring

end

/-- **With the exponent 2, an added key for Bob does far worse than the real ones.** -/
theorem gain : HasFactor 2 (newB (κ := κ)) records (2 ^ (-κ.real ^ 3)) := by
  have m0 (c : Record κ) : 0 ≤ 3 * (2 : ℝ) ^ (-κ.real ^ 4) * (unif (SessionData κ)).ex fun D => anyPad D c :=
    mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => Finset.sum_nonneg fun _ _ => Law.pr_nonneg ..)
  refine NoBetterThan.hasFactor (fun Ω T _ ν H w c hw mono norm => ?_) m0 fun c => ?_
  · have nonneg (ω V) : 0 ≤ H ω V := (norm V).nonneg ω
    have square (V) : (ν.ex fun ω => H ω V ^ 2) ≤ ∑ t, w t * ind (c t ∈ V) := ((norm V).sq le_rfl).ex_le.trans_eq <|
      Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (ind_nonneg _))
    refine .two (fun _ => Real.iSup_nonneg fun _ => Law.ex_nonneg _ _ fun _ => nonneg ..) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (m0 _)), Law.ex_prod']
    refine (ν.ex_mono fun ω => ex_best_sq_le (nonneg ω) (mono ω)).trans ?_
    simp only [mul_left_comm (w _), ← Finset.mul_sum]
    rw [Law.ex_const_mul, ν.ex_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [← Law.ex_const_mul, ← Law.ex_sum]
    refine Law.ex_mono _ fun D => ?_
    calc _ ≤ (unif (Outcome κ)).ex fun o => ∑ ρ : Reply κ, ∑ t, w t * ind (c t ∈ D.addedB o.2.1 (o.2.2, ρ)) :=
          (Law.ex_comm ..).trans_le <| Law.ex_mono _ fun o =>
            (ν.ex_sum ..).trans_le (Finset.sum_le_sum fun ρ _ => square _)
      _ = _ := by
        simp only [anyPad, Law.ex_sum, Law.ex_const_mul, ex_ind, Finset.mul_sum]
        exact Finset.sum_comm
  · refine (mul_le_mul_of_nonneg_left (ex_anyPad_le c) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg ..)
    calc 3 * (2 : ℝ) ^ (-κ.real ^ 4) * 2 ^ κ.real ≤ 2 ^ (2 : ℝ) * 2 ^ (-κ.real ^ 4) * 2 ^ κ.real := by
          gcongr; rw [Real.rpow_two]; norm_num
      _ ≤ _ := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        exact two_rpow_le (by linarith [κ.real_pow_lt 0 4, κ.real_pow_lt 1 4, κ.real_pow_lt 3 4])

end OneWayHelp.Bob
