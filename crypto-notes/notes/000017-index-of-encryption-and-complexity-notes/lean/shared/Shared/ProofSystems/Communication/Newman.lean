import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Uniform
import Shared.ProofSystems.Communication.Rectangles
/-!
# Newman's theorem

Private coins are almost as good as public ones. By Hoeffding's inequality and a union bound over the inputs, the public coins can be
drawn from a short list that is fixed in advance. Alice then picks an entry of the list and announces its number.
-/
namespace Communication
open Finset Protocol

/-- Suppose that each of finitely many events has probability at most `ε`. If `2 n δ²` exceeds the logarithm of their number, then on
some list of `n` outcomes each of them has frequency at most `ε + δ`. -/
theorem exists_short_list {R T : Type*} [Fintype T] (μ : Law R) (bad : T → R → Prop) {ε δ : ℝ} (n : ℕ) [NeZero n]
    (rare : ∀ t, μ.pr (bad t) ≤ ε) (hδ : 0 ≤ δ) (long : Real.log (Fintype.card T) < 2 * n * δ ^ 2) :
    ∃ list : Fin n → R, (∀ j, list j ∈ μ.support) ∧ ∀ t, ((unif (Fin n)).pr fun j => bad t (list j)) ≤ ε + δ := by
  classical
  have unlikely : ((μ.iid (Fin n)).pr fun list => ∃ t, n * (ε + δ) ≤ #{j | bad t (list j)}) < 1 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := Real.exp (-(2 * n * δ ^ 2))) fun t => ?_).trans_lt ?_
    · simpa using Law.hoeffding_count_upper (fun _ : Fin n => μ) univ (fun _ => bad t) (fun _ _ => rare t) hδ
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact (Real.le_exp_log _).trans_lt (Real.exp_lt_exp.2 long)
  obtain ⟨list, possible, good⟩ := Law.exists_not_of_pr_lt_one _ unlikely
  refine ⟨list, Law.mem_support_pi.1 possible, fun t => ?_⟩
  rw [pr_unif, Fintype.card_fin, div_le_iff₀' (Nat.cast_pos.2 (Nat.pos_of_neZero n))]
  exact (not_le.1 fun h => good ⟨t, h⟩).le

/-- Newman's theorem. A public-coin protocol with `c` bits and error `ε` gives one with `k + c` bits and error `ε + δ` in which only Alice
tosses coins, `k` of them. Here `k` is about `log log (number of inputs) + 2 log (1/δ)`. -/
theorem newman {X Y Z : Type} [Fintype X] [Fintype Y] (Correct : X → Y → Z → Prop) (μ : Law (Protocol X Y Z)) {c k : ℕ} {ε δ : ℝ}
    (cost : ∀ P ∈ μ.support, P.cost ≤ c) (error : ∀ x y, (μ.pr fun P => ¬Correct x y (P.run x y)) ≤ ε)
    (hδ : 0 ≤ δ) (long : Real.log (Fintype.card (X × Y)) < 2 * 2 ^ k * δ ^ 2) :
    ∃ Q : Protocol (X × Fin (2 ^ k)) Y Z, Q.cost ≤ k + c ∧
      ∀ x y, ((unif (Fin (2 ^ k))).pr fun coins => ¬Correct x y (Q.run (x, coins) y)) ≤ ε + δ := by
  obtain ⟨list, possible, good⟩ := exists_short_list μ (fun (p : X × Y) P => ¬Correct p.1 p.2 (P.run p.1 p.2)) (2 ^ k)
    (fun p => error p.1 p.2) hδ (by push_cast; exact long)
  refine ⟨(announce (fun a : X × Fin (2 ^ k) => a.2.val) k).bind fun j => (list (Fin.ofNat _ j)).comap Prod.fst id, ?_, fun x y => ?_⟩
  · exact (cost_bind_le _ fun j => (cost_comap ..).trans_le (cost _ (possible _))).trans
      (Nat.add_le_add_right (cost_announce_le _ k) c)
  · refine le_of_eq_of_le (Law.pr_congr _ fun j => ?_) (good (x, y))
    simp only [run_bind, run_announce, run_comap, Nat.mod_eq_of_lt j.2, Fin.ofNat_val_eq_self, id]

end Communication
