import Vrf.Core.Statement.TableBias
import Vrf.Core.Witness.Superposed
import Vrf.Qrom.Proof.Normal.Chosen
/-! # The table: rare outputs and new proofs under quantum queries -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Vrf.Qrom
open scoped ENNReal
theorem rare : Rare := fun N K C Y _ _ _ _ _ _ q d h T ε A e0 hT hA => by
  have := Normal.chosen _ _ _ (seeds N K C).toVerifier (.random fun _ => unif C) (unif Y) T A.shadow ε 1 q d h
    (Quantum.Lifting.tabled_random _ _) e0 hT ((enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ _ => rfl) fun _ _ => rfl)
  simp only [Verifier.hits, law, Nat.cast_one, one_mul] at this
  exact this
section
variable {N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z)
/-- In the ideal world no program finds a seed that is not open, but by a guess. -/
theorem unfound (p : Prog _ (Two (Answer N K C Y) (user N K C Y).Reply) (Fin 1 × Fin N × K)) (l s₀) :
    mean (unif _) (fun s => val c T g false (merge (Seen l) s₀ s) p l (found (merge (Seen l) s₀ s))) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  induction p generalizing l s₀ with
  | ret a => simp only [val, lawWith, mean_pure]; exact found_le (a, l) s₀
  | draw d k ih =>
    simp only [val, lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun a _ => ih a l s₀
  | ask x k ih =>
    simp only [val_ask]
    rcases x with z | e | a | p
    · simp only [world, fun s => orc_at c T g false (Seen l) s₀ s z (by simp)]
      exact ih _ l s₀
    · exact ih _ (⟨.output e, some (T e)⟩ :: l) s₀
    · let O' := Seen (⟨.act a, said s₀ a⟩ :: l)
      have o (s) : Seen (⟨.act a, said s a⟩ :: l) = O' := funext fun x =>
        congrArg (System.Opened · _) ((acts_said s a l).trans (acts_said s₀ a l).symm)
      have m (t s) : merge (Seen l) s₀ (merge O' t s) = merge O' (merge (Seen l) s₀ t) s := funext fun x => by
        have : Seen l x → O' x := fun ⟨l', h, u⟩ => ⟨l', by rw [acts_said]; exact h.trans (List.suffix_cons _ _), u⟩
        simp only [merge]; split_ifs <;> simp_all
      rw [mix O']
      refine mean_le _ fun t _ => ?_
      have := ih (said (merge (Seen l) s₀ t) a) (⟨.act a, said (merge (Seen l) s₀ t) a⟩ :: l) (merge (Seen l) s₀ t)
      simp only [m, world, O', said_merge]
      rwa [o] at this
    · exact p.elim
theorem games_found (b) (p : Prog _ (Two (Answer N K C Y) (user N K C Y).Reply) (Fin 1 × Fin N × K)) :
    (games c T g).chance (.random fun _ => unif K) b p (fun a l => (fun k => k = a.2.2 ∧ ¬ Seen l a.2.1) <$> call (some a.2.1)) =
      (mean (unif _) fun s => val c T g b s p [] (found s)).toReal := by
  rw [Games.chance, Env.Pr, random_whole (π := unif (Option (Fin N) → K)) fun z F => redraw z F,
    plant (e := some) (Option.some_injective _)]
  refine congrArg _ (mean_congr _ fun s _ => .trans (mean_congr _ fun s' _ => ?_) (mean_const ..))
  rw [← mean_ind_true]
  refine (congrArg (mean · _) (fixed_seq _ (p.serve _ []) _)).trans ((mean_bind ..).trans ?_)
  refine (fixed_serve _ id (games_at c T g b _) _ [] _).trans ?_
  rw [extend_comp (Option.some_injective _)]
  refine mean_congr _ fun r _ => (mean_pure ..).trans ?_
  rw [(Option.some_injective _).extend_apply]; rfl
end
theorem rigid : Rigid := fun N K C Y _ _ _ _ _ _ q d h A hA => by
  have pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  refine mauls_of (by positivity) fun c T g => ?_
  have key := (hide _ _ _ _ _ (games c T g) _ (A.shadow fun _ => c)
    (fun a l => (fun k => k = a.2.2 ∧ ¬ Seen l a.2.1) <$> call (some a.2.1)) _ _ 1 q d h _ (by positivity)
    (Quantum.Lifting.tabled_random _ _) (games_ok c T g) (games_hidden c T g)
    ((enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ => id) fun _ => id)).2
  simp only [games_found, games_event, add_zero, Nat.cast_one, one_mul, mul_one_div] at key
  have low := unfound c T g (A.shadow fun _ => c) [] fun _ => Classical.arbitrary K
  simp only [merge_nil] at low
  have low' := ENNReal.toReal_mono (by simp) low
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at low'
  exact (ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity)).2
    ((sub_le_iff_le_add.1 (abs_sub_le_iff.1 key).1).trans (add_le_add_right low' _))
end Vrf.Core.Table
