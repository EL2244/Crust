import Shared.Probability.Basic

/-!
# Why the messages are uniform

Each message has a spare coin of its own, and is either that coin or a true statement about a secret. Suppose that
whenever it is a true statement, the secret can be changed so that it stores the spare coin instead, without
contradicting anything said earlier. Then a given list of messages is no more likely than a given list of spare coins.
-/

namespace ConcreteGap
open Finset Classical

variable {ι B O V : Type} [Fintype ι] [Fintype B] [Fintype O] [Nonempty O] [Fintype V] [Nonempty V]

/-- The message `i` is sent at the time `time i`. If it is `truthful`, it says that the secret `about i` and the spare coin
satisfy `claim i`. Otherwise it says that the spare coin is `value i`. -/
theorem pr_messages_le (time : ι → ℕ) (truthful : ι → Prop) (about : ι → B) (claim : ι → O → V → Prop) (value : ι → V)
    (free : ∀ i, truthful i → ∃ (store : V → O → O) (read : O → V), (∀ v, (store v).Injective) ∧
      ∀ o v, claim i o v → read (store v o) = v ∧
        ∀ k ≠ i, time k ≤ time i → truthful k → about k = about i → ∀ v', claim k o v' → claim k (store v o) v') :
    (unif ((B → O) × (ι → V))).pr
        (fun r => ∀ i, (truthful i → claim i (r.1 (about i)) (r.2 i)) ∧ (¬truthful i → r.2 i = value i)) ≤
      1 / Fintype.card V ^ Fintype.card ι := by
  let fits (i : ι) (ω : B → O) (v : V) : Prop := (truthful i → claim i (ω (about i)) v) ∧ (¬truthful i → v = value i)
  let chance (s : Finset ι) (ω : B → O) : ℝ := ∏ i ∈ s, (unif V).pr (fits i ω)
  have nonneg (s ω) : 0 ≤ chance s ω := prod_nonneg fun _ _ => Law.pr_nonneg _ _
  suffices ∀ s, (unif _).ex (chance s) ≤ 1 / Fintype.card V ^ #s by
    refine le_of_eq_of_le ((pr_unif_prod _).trans (Law.ex_congr _ fun ω => ?_)) (this univ)
    rw [unif_pi]
    exact Law.pr_pi_forall _ fun i => fits i ω
  intro s
  induction s using Finset.induction_on_max_value time with
  | empty => simp [chance]
  | insert i s new latest ih =>
    -- The pairs of secrets and a spare coin that fit the latest message inject into the secrets.
    have inject : ∑ w : (B → O) × V with fits i w.1 w.2, chance s w.1 ≤ ∑ ω, chance s ω := by
      obtain ⟨φ, injective, keeps⟩ : ∃ φ : (B → O) × V → B → O,
          (∀ w w', fits i w.1 w.2 → fits i w'.1 w'.2 → φ w = φ w' → w = w') ∧
          ∀ w, fits i w.1 w.2 → ∀ k ∈ s, ∀ v, fits k w.1 v → fits k (φ w) v := by
        by_cases true_i : truthful i
        swap
        · exact ⟨Prod.fst, fun w w' h h' same => Prod.ext same ((h.2 true_i).trans (h'.2 true_i).symm),
            fun _ _ _ _ _ h => h⟩
        obtain ⟨store, read, injective, works⟩ := free i true_i
        refine ⟨fun w => Function.update w.1 (about i) (store w.2 (w.1 (about i))), fun w w' h h' same => ?_,
          fun w h k hk v old => ⟨fun true_k => ?_, old.2⟩⟩
        · have stored := congrFun same (about i)
          simp only [Function.update_self] at stored
          have coin : w.2 = w'.2 := by rw [← (works _ _ (h.1 true_i)).1, stored, (works _ _ (h'.1 true_i)).1]
          refine Prod.ext (funext fun b => ?_) coin
          rcases eq_or_ne b (about i) with rfl | other
          · exact injective w'.2 (coin ▸ stored)
          · simpa only [Function.update_of_ne other] using congrFun same b
        · by_cases same : about k = about i
          · simpa only [same, Function.update_self] using (works _ _ (h.1 true_i)).2 k (fun e => new (e ▸ hk))
              (latest k hk) true_k same v (same ▸ old.1 true_k)
          · simpa only [Function.update_of_ne same] using old.1 true_k
      calc _ ≤ ∑ w : (B → O) × V with fits i w.1 w.2, chance s (φ w) := sum_le_sum fun w hw => by
            dsimp only [chance]
            gcongr with k hk
            exact Law.pr_mono _ (keeps w (mem_filter.1 hw).2 k hk)
        _ = ∑ ω ∈ image φ {w | fits i w.1 w.2}, chance s ω :=
          (sum_image fun w hw w' hw' => injective w w' (mem_filter.1 hw).2 (mem_filter.1 hw').2).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => nonneg _ _
    have step : (unif _).ex (chance (insert i s)) ≤ (unif _).ex (chance s) / Fintype.card V := by
      rw [ex_unif, ex_unif, div_right_comm]
      refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right inject (Nat.cast_nonneg _)))
        (Nat.cast_nonneg _)
      rw [sum_filter, Fintype.sum_prod_type, sum_div]
      refine sum_congr rfl fun ω _ => (prod_insert new).trans ?_
      dsimp only
      rw [← sum_filter, sum_const, nsmul_eq_mul, pr_unif, div_mul_eq_mul_div]
    rw [card_insert_of_notMem new, pow_succ, ← div_div]
    exact step.trans (div_le_div_of_nonneg_right ih (Nat.cast_nonneg _))

end ConcreteGap
