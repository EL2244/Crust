import CliqueToHypergraph.Circuits.Tactic

/-!
# Cloning a biased sign

A sign that is either fair or has the known bias `b` can be turned into several independent signs, which are all fair in
the first case and have any given small biases in the second. This is exact. It gives every ordering of a set of
vertices its own entry, and brings the bias to just what the solver expects.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- If `P` is within a factor `1 ± b` of `Q`, some channel sends a fair sign to `Q` and a sign of bias `b` to `P`. -/
theorem exists_channel {β : Type} [Fintype β] {P Q : Law β} {b : ℝ} (pos : 0 < b) (le : b ≤ 1)
    (near : ∀ t, |P.mass t - Q.mass t| ≤ Q.mass t * b) :
    ∃ channel : Bool → Law β, (randomSign 0).bind channel = Q ∧ (randomSign b).bind channel = P := by
  have nonneg (x : Bool) (t : β) : 0 ≤ Q.mass t + sgn x * ((P.mass t - Q.mass t) / b) := by
    have : |sgn x * ((P.mass t - Q.mass t) / b)| ≤ Q.mass t := by
      rw [abs_mul, abs_sgn, one_mul, abs_div, abs_of_pos pos, div_le_iff₀ pos]; exact near t
    linarith [(abs_le.1 this).1]
  have total (x : Bool) : ∑ t, (Q.mass t + sgn x * ((P.mass t - Q.mass t) / b)) = 1 := by
    simp [sum_add_distrib, ← mul_sum, ← sum_div, sum_sub_distrib, Law.sum_mass]
  refine ⟨fun x => .ofMass _ (nonneg x) (total x), Law.ext_mass fun t => ?_, Law.ext_mass fun t => ?_⟩ <;>
    simp only [Law.mass_bind, Law.mass_ofMass, Law.ex_add, Law.ex_const, Law.ex_mul_const, ex_randomSign_sgn]
  · simp
  · rw [clip_of_abs_le (by rwa [abs_of_pos pos]), mul_div_cancel₀ _ pos.ne', add_sub_cancel]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- One sign of bias `b` pays for independent signs whose biases add up to `b / 2`. -/
theorem exists_channel_signs {m : ι → ℝ} {b : ℝ} (pos : 0 < b) (le : b ≤ 1) (faint : 2 * ∑ i, |m i| ≤ b) :
    ∃ channel : Bool → Law (ι → Bool),
      (randomSign 0).bind channel = (signs fun _ => 0) ∧ (randomSign b).bind channel = signs m := by
  classical
  refine exists_channel pos le fun t => ?_
  have bounded (i : ι) : |m i| ≤ 1 :=
    (single_le_sum (f := fun i => |m i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (by linarith)
  have ratio : (signs m).mass t = (signs fun _ => 0).mass t * ∏ i, (1 + m i * sgn (t i)) := by
    rw [mass_signs_eq_prod bounded, mass_signs_eq_prod (by simp), ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  have total := abs_of_nonneg (show 0 ≤ ∑ i, |m i| by positivity)
  rw [ratio, ← mul_sub_one, abs_mul, abs_of_nonneg (Law.mass_nonneg _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (Law.mass_nonneg _ _)
  calc _ ≤ Real.exp (∑ i, |m i|) - 1 := by simpa using univ.norm_prod_one_add_sub_one_le fun i => m i * sgn (t i)
    _ ≤ b := (le_of_abs_le (Real.abs_exp_sub_one_le (by linarith))).trans (by linarith)

/-- Cloning a whole table. The new entry `i` comes from the old entry `source i`, and no old entry has more than `D`
clones. -/
theorem exists_cloning [DecidableEq κ] (source : ι → κ) {m : ι → ℝ} {D θ b : ℝ} (pos : 0 < b) (le : b ≤ 1)
    (few : ∀ σ, (univ.filter fun i => source i = σ).card ≤ D) (hm : ∀ i, |m i| ≤ |θ|) (faint : 2 * (D * |θ|) ≤ b) :
    ∃ clone : (κ → Bool) → Law (ι → Bool), RandomCirc 3 clone ∧ ∀ (inside : κ → Prop) [DecidablePred inside],
      (planted b inside).bind clone = signs fun i => if inside (source i) then m i else 0 := by
  have affordable (σ : κ) : 2 * ∑ i, |if source i = σ then m i else 0| ≤ b := by
    simp only [apply_ite abs, abs_zero, ← sum_filter]
    grw [sum_le_card_nsmul _ _ _ fun i _ => hm i, nsmul_eq_mul, few σ, faint]
  choose channel fair biased using fun σ => exists_channel_signs pos le (affordable σ)
  refine ⟨fun z => (Law.pi fun σ => channel σ (z σ)).map fun t i => t (source i) i, ?_, fun inside _ => ?_⟩
  · -- The circuit holds an output of each channel for either value of the sign, and selects one.
    refine (RandomCirc.coins (Law.pi fun k : κ × Bool => channel k.1 k.2) (s := 3)
      (f := fun t (z : κ → Bool) i => if z (source i) then t (source i, true) i else t (source i, false) i)
      fun t => ?_).congr fun z => ?_
    · apply LocalCirc.mono
      · easy_rules
      · decide
    · rw [← Law.pi_map_comp (fun k : κ × Bool => channel k.1 k.2) (e := fun σ => (σ, z σ))
        fun _ _ h => congrArg Prod.fst h, Law.map_map]
      exact Law.map_congr _ fun t => funext fun i => by dsimp only; cases z (source i) <;> rfl
  have each (σ : κ) : (randomSign (if inside σ then b else 0)).bind (channel σ)
      = signs fun i => if inside σ then if source i = σ then m i else 0 else 0 := by
    split_ifs
    exacts [biased σ, fair σ]
  have gather := signs_map_comp (fun k : κ × ι => if inside k.1 then if source k.2 = k.1 then m k.2 else 0 else 0)
    (e := fun i => (source i, i)) fun _ _ h => congrArg Prod.snd h
  simp only [ite_true] at gather
  rw [planted_eq, ← Law.bind_map, signs, ← Law.pi_bind, ← gather, signs, Law.pi_uncurry, Law.map_map]
  simp only [each, signs]

end CliqueToHypergraph
