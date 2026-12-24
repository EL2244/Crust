import AcceptanceProbability
/-! Upper and lower bounds on val, the largest acceptance probability of an interactive prover. -/
open Finset Classical
namespace LeafProofGame

/-- Every round of the game has error at most e. -/
def Errs (e : ℝ) : Game → Prop
  | .done _ => True
  | .round _ _ _ eps k => eps ≤ e ∧ ∀ m c, Errs e (k m c)

/-- The game has at most n rounds. -/
def Rounds : Game → ℕ → Prop
  | .done _, _ => True
  | .round _ _ _ _ k, n => 0 < n ∧ ∀ m c, Rounds (k m c) (n - 1)

theorem val_mem : ∀ g, 0 ≤ val g ∧ val g ≤ 1
  | .done _ => by unfold val; split_ifs <;> norm_num
  | .round _ C fc _ k => by
      refine ⟨Real.iSup_nonneg fun m => div_nonneg (sum_nonneg fun c _ => (val_mem (k m c)).1) (by positivity),
        Real.iSup_le (fun m => div_le_one_of_le₀ ?_ (by positivity)) one_pos.le⟩
      simpa using sum_le_card_nsmul univ _ 1 fun c _ => (val_mem (k m c)).2

/-- Round-by-round soundness gives soundness: if no accepted transcript is free of bad challenges, then no
prover is accepted with probability above the number of rounds times the round error. -/
theorem val_le_rounds {e : ℝ} (he : 0 ≤ e) : ∀ g n, ¬ AcceptNoBad g → Errs e g → Rounds g n → val g ≤ n * e
  | .done _, n, h, _, _ => by
      unfold val; rw [if_neg fun a => h (.done a)]; positivity
  | .round M C fc eps k, n, h, hE, hR => by
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hR.1; omega⟩
      refine Real.iSup_le (fun m => div_le_of_le_mul₀ (by positivity) (by positivity) ?_) (by positivity)
      have ih := fun c a => val_le_rounds he (k m c) n a (hE.2 m c) (hR.2 m c)
      have hq : (0 : ℝ) ≤ Fintype.card C := by positivity
      by_cases hd : Doomed (.round M C fc eps k)
      · have : ∑ c, val (k m c) ≤ ∑ c, ((if ¬ Doomed (k m c) then 1 else 0) + n * e) :=
          sum_le_sum fun c _ => by
            split_ifs with hc
            · simpa using ih c fun a => not_doomed_of_accept a hc
            · exact (val_mem _).2.trans (le_add_of_nonneg_right (by positivity))
        rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul] at this
        have h2 := (hd m).trans (mul_le_mul_of_nonneg_right hE.1 hq)
        push_cast; nlinarith
      · have := sum_le_card_nsmul univ _ _ fun c _ => ih c fun a => h (.round m c (fun x => absurd x hd) a)
        rw [card_univ, nsmul_eq_mul] at this
        push_cast; nlinarith

theorem le_val_round {M C : Type} [fc : Fintype C] {eps : ℝ} {k : M → C → Game} (m : M) :
    (∑ c, val (k m c)) / Fintype.card C ≤ val (.round M C fc eps k) :=
  le_ciSup (f := fun m => (∑ c, val (k m c)) / Fintype.card C) ⟨1, by
    rintro _ ⟨m, rfl⟩
    exact div_le_one_of_le₀ (by simpa using sum_le_card_nsmul univ _ 1 fun c _ => (val_mem (k m c)).2)
      (by positivity)⟩ m

theorem ge_round {M C : Type} [fc : Fintype C] [Nonempty C] {eps p : ℝ} {k : M → C → Game} (m : M)
    (h : ∀ c, p ≤ val (k m c)) : p ≤ val (.round M C fc eps k) := by
  refine le_trans ?_ (le_val_round m)
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
  simpa using card_nsmul_le_sum univ _ p fun c _ => h c

theorem ge_rnd {F : Type} [Field F] [Fintype F] {M : Type} {n p : ℝ} {k : M → F → Game} (m : M)
    (h : ∀ c, p ≤ val (k m c)) : p ≤ val (rnd M n k) := ge_round m h

#print axioms val_le_rounds
end LeafProofGame
