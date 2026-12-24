import MirrorTheory.Statements
import MirrorTheory.Constructions.DaviesMeyerTranscripts
/-!
# Encrypted Davies–Meyer is pseudorandom (Theorem 6.2)

By the expectation method, the advantage is at most the mean error of a transcript in the ideal world. The errors of the instances
add up, and the mean of each is bounded by two moments of the binomial distribution.
-/
noncomputable section
open Finset Cryptography
open Fintype (card)

namespace MirrorTheory

/-- The factorial moments of the binomial distribution. -/
theorem ex_binomial_descFactorial {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n r : ℕ) :
    ((binomial n p).ex fun a => a.descFactorial r) = n.descFactorial r * p ^ r := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Law.ex_const_mul, mul_assoc]
  congr 1
  induction n generalizing r with
  | zero => cases r <;> simp [binomial_zero]
  | succ n ih =>
    obtain _ | r := r
    · simp
    simp only [ex_binomial_succ h0 h1, Nat.choose_succ_succ', Nat.cast_add, Law.ex_add, ih]
    ring

/-- The errors of the factors of a product add up. -/
theorem one_sub_sum_le_prod {ι : Type} (s : Finset ι) {r ε : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hε : ∀ i, 0 ≤ ε i)
    (h : ∀ i, 1 - ε i ≤ r i) : 1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, r i := calc
  _ ≤ 1 - ∑ i ∈ s, min (ε i) 1 := sub_le_sub_left (sum_le_sum fun _ _ => min_le_left _ _) 1
  _ ≤ ∏ i ∈ s, (1 - min (ε i) 1) :=
    Real.one_sub_sum_le_prod_one_sub s (fun i _ => le_min (hε i) zero_le_one) fun _ _ => min_le_right _ _
  _ ≤ _ := prod_le_prod₀ (fun _ _ => sub_nonneg.2 (min_le_right _ _)) fun i _ =>
    sub_le_comm.1 (le_min (sub_le_comm.1 (h i)) (sub_le_self 1 (hr i)))

namespace DaviesMeyer
variable {G : Type} [Fintype G] [DecidableEq G] {u q : ℕ} {D : QueryAlg (Fin u × G) G Bool} {i : Fin u}

/-- In the ideal world, the mean error of one instance is at most `161 ρ²`. -/
theorem ex_error_le [Nonempty G] (hD : D.CostsAtMost (fun x => if x.1 = i then 1 else 0) q) {ρ : ℝ} (hq : ρ = q / card G)
    (hρ : ρ ≤ 1 / 128) :
    ((randomOracle (Fin u × G) G).ex fun O => error ρ fun z => occurrences (Prod.mk i) z (D.trace O)) ≤ 161 * ρ ^ 2 := by
  have N_ge : (1 : ℝ) ≤ card G := Nat.one_le_cast.2 Fintype.card_pos
  have ρ_nonneg : 0 ≤ ρ := by rw [hq]; positivity
  have moment (r : ℕ) (z : G) :
      ((randomOracle (Fin u × G) G).ex fun O => (occurrences (Prod.mk i) z (D.trace O)).descFactorial r) ≤ ρ ^ r := by
    refine (ex_occurrences_le hD (query := Prod.mk i) (fun _ _ h => congrArg Prod.snd h) (fun _ => ite_eq_left rfl) z
      (φ := fun a => a.descFactorial r) fun a b h => Nat.cast_le.2 (Nat.descFactorial_le r h)).trans ?_
    rw [ex_binomial_descFactorial (by positivity) (div_le_one_of_le₀ N_ge (by positivity)), hq, ← mul_one_div (q : ℝ), mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow q r) (by positivity)
  have mean_excess : ((randomOracle (Fin u × G) G).ex fun O =>
      (∑ z, (excess (occurrences (Prod.mk i) z (D.trace O)) : ℝ)) / card G) ≤ ρ ^ 3 + 6 * ρ ^ 2 := by
    rw [Law.ex_div_const, Law.ex_sum, ← ex_unif]
    refine Law.ex_le_const _ fun z => ?_
    simp only [excess, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Law.ex_add, Law.ex_const_mul]
    linarith [moment 3 z, moment 2 z]
  simp only [error, Law.ex_add, Law.ex_const, Law.ex_const_mul]
  calc _ ≤ 64 * ρ ^ 2 + (16 + 8 * ρ) * (ρ ^ 3 + 6 * ρ ^ 2) := by gcongr
    _ = (64 + (16 + 8 * ρ) * (6 + ρ)) * ρ ^ 2 := by ring
    _ ≤ 161 * ρ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hρ ρ_nonneg]) (sq_nonneg ρ)

/-- The queries that the instance `i` receives. -/
def queries (D : QueryAlg (Fin u × G) G Bool) (O : Fin u × G → G) (i : Fin u) : Finset G := {x | (i, x) ∈ D.asked O}

theorem card_queries_le (hD : D.CostsAtMost (fun x => if x.1 = i then 1 else 0) q) (O : Fin u × G → G) :
    #(queries D O i) ≤ q := by
  refine le_trans ?_ (hD.sum_le O)
  rw [queries]
  induction D.asked O with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, add_comm]
    split_ifs with h
    · exact (card_le_card (by grind)).trans ((card_insert_le y.2 _).trans (Nat.succ_le_succ ih))
    · exact (card_le_card (by grind)).trans ih

/-- A transcript of all the instances is almost as likely in the real world as in the ideal world. -/
theorem transcript_ratio [Group G] (hD : ∀ i, D.CostsAtMost (fun x => if x.1 = i then 1 else 0) q)
    (hρ : (q / card G : ℝ) ≤ 1 / 128) (O : Fin u × G → G) :
    (1 - ∑ i, error (q / card G) fun z => occurrences (Prod.mk i) z (D.trace O)) *
        (randomOracle (Fin u × G) G).pr (Agrees · (D.trace O)) ≤
      (law fun (key : Fin u → Equiv.Perm G × Equiv.Perm G) x => encryptedDaviesMeyer (key x.1) x.2).pr
        (Agrees · (D.trace O)) := by
  have N_pos : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  have agrees (O' : Fin u × G → G) : Agrees O' (D.trace O) ↔ ∀ i, ∀ x ∈ queries D O i, O' (i, x) = O (i, x) := by
    simp [QueryAlg.agrees_trace_iff, queries]
  have answers (i : Fin u) (z : G) : occurrences (Prod.mk i) z (D.trace O) = #{x ∈ queries D O i | O (i, x) = z} :=
    congrArg Finset.card (by ext; simp [queries, QueryAlg.mem_trace])
  have ideal : (randomOracle (Fin u × G) G).pr (Agrees · (D.trace O)) = 1 / ∏ i, (card G : ℝ) ^ #(queries D O i) := by
    rw [prod_pow_eq_pow_sum, ← card_sigma,
      ← pr_randomOracle_forall_eq _ (Equiv.sigmaEquivProd (Fin u) G).injective.injOn fun y => O (y.1, y.2)]
    exact Law.pr_congr _ fun O' => by simp [agrees, Sigma.forall]
  rw [ideal, mul_one_div, div_le_iff₀' (prod_pos fun _ _ => pow_pos N_pos _), pr_law, unif_fun]
  simp only [agrees, answers]
  rw [Law.pr_pi_forall _ fun i key => ∀ x ∈ queries D O i, encryptedDaviesMeyer key x = O (i, x), ← prod_mul_distrib]
  exact one_sub_sum_le_prod _ (fun _ => mul_nonneg (pow_pos N_pos _).le (Law.pr_nonneg _ _))
    (fun _ => error_nonneg (by positivity) _) fun i =>
    ratio_ge _ _ (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_queries_le (hD i) O)) N_pos.le) hρ

end DaviesMeyer

open DaviesMeyer in
theorem encrypted_davies_meyer_is_pseudorandom : EncryptedDaviesMeyerIsPseudorandom := by
  classical
  intro G _ _ u q D few hD
  have hρ : (q / card G : ℝ) ≤ 1 / 128 := by
    have : (128 * q : ℝ) ≤ card G := by exact_mod_cast few
    rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith
  calc D.advantage _ _
      ≤ (randomOracle (Fin u × G) G).ex fun O => ∑ i, error (q / card G) fun z => occurrences (Prod.mk i) z (D.trace O) :=
        D.expectation_method _ _ (fun τ => ∑ i, error (q / card G) fun z => occurrences (Prod.mk i) z τ)
          (fun _ => sum_nonneg fun _ _ => error_nonneg (by positivity) _) fun O _ _ e => e ▸ transcript_ratio hD hρ O
    _ ≤ ∑ _i : Fin u, 161 * (q / card G : ℝ) ^ 2 :=
        (Law.ex_sum _ _ _).trans_le (sum_le_sum fun i _ => ex_error_le (hD i) rfl hρ)
    _ = 161 * u * q ^ 2 / card G ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MirrorTheory
