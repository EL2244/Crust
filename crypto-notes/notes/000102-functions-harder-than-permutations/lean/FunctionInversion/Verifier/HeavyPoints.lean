import FunctionInversion.Selection.Truncation
import FunctionInversion.Verifier.Rounds

/-!
# The truncated runs of a round rarely contain a heavy point

This is Case 3 of Lemma 8.5. The heavy points depend on the round's location, but only through the configuration, in
which that location is one of many. No point is reached from more than a few of them. Where the paper uses a Chernoff
bound for this, we use a second moment, which needs no bound on the number of points.
-/

noncomputable section
namespace FunctionInversion
open Finset

/-- The second moment of the frequency of an event in `N` independent samples. -/
theorem ex_frequency_sq_le {α : Type} [Finite α] [Nonempty α] (N : ℕ) [NeZero N] (E : α → Prop) :
    𝐄 e : Fin N → α, Pr[a : Fin N | E (e a)] ^ 2 ≤ (unif α).pr E * (1 / N + (unif α).pr E) := by
  have pair (a b : Fin N) : 𝐄 e : Fin N → α, 𝟙[E (e a)] * 𝟙[E (e b)] ≤ (unif α).pr E * (𝟙[b = a] + (unif α).pr E) := by
    rw [unif_fun]
    obtain rfl | ne := eq_or_ne b a
    · simp only [← ind_and, and_self, ind_true, Law.ex_pi_apply (fun _ => unif α) b fun x => 𝟙[E x]]
      exact le_mul_of_one_le_right (Law.pr_nonneg _ _) (le_add_of_nonneg_right (Law.pr_nonneg _ _))
    · simpa [prod_pair ne.symm, ne, ex_ind] using (Law.ex_pi_prod_finset (fun _ => unif α) {a, b} fun _ x => 𝟙[E x]).le
  have square (e : Fin N → α) : Pr[a : Fin N | E (e a)] ^ 2 = 𝐄 a : Fin N, 𝐄 b : Fin N, 𝟙[E (e a)] * 𝟙[E (e b)] := by
    simp only [Law.ex_const_mul, Law.ex_mul_const, ex_ind, sq]
  rw [Law.ex_congr _ square, Law.ex_comm]
  refine Law.ex_le_const _ fun a => (Law.ex_comm _ _ _).trans_le ((Law.ex_mono _ (pair a)).trans_eq ?_)
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, ex_ind, pr_unif_eq, Fintype.card_fin]

variable [Parameters] [Setting] {m : ℕ} {f : U → Y}

/-- The points that the truncated runs of a round can read, if its location lies on the run of `y`. -/
def reach (f : U → Y) (y : Y) : Finset U := (run y f ∩ W f).biUnion (Q f)

theorem card_reach (f : U → Y) (y : Y) : #(reach f y) ≤ L ^ 2 :=
  (card_biUnion_le_card_mul _ _ L fun w _ => card_Q f w).trans <|
    (Nat.mul_le_mul_right L ((card_le_card inter_subset_left).trans (card_run y f))).trans_eq (sq L).symm

/-- A point lies in at most `L ^ 3` truncated runs, and each belongs to a point of degree at most `L / η`. -/
theorem pr_mem_reach (admissible : Admissible f) (z : U) : Pr[y : Y | z ∈ reach f y] ≤ 1 / (L : ℝ) ^ 15 := by
  have few : #{w ∈ W f | z ∈ Q f w} ≤ L ^ 3 :=
    le_trans (by simpa [codegree, degree] using card_truncated_le_codegree admissible z z)
      (admissible.with_W.degree_le z)
  have ordinary : (L : ℝ) / η ≤ (L : ℝ) ^ 2 := by
    rw [div_le_iff₀ η_pos, sq, mul_assoc]
    exact le_mul_of_one_le_right L_pos.le (by nlinarith only [η_mul_P_large, P_le_L, η_pos])
  calc Pr[y : Y | z ∈ reach f y] ≤ Pr[y : Y | ∃ w ∈ (W f).filter (z ∈ Q f ·), w ∈ run y f] :=
        Law.pr_mono _ fun y => by simp only [reach, mem_biUnion, mem_inter, mem_filter]; grind
    _ ≤ (L : ℝ) ^ 3 * ((L : ℝ) ^ 2 / (L : ℝ) ^ 20) :=
        (Law.pr_exists_mem_le _ _ _).trans <| sum_le_mul (by exact_mod_cast few) (by positivity) fun w hw => by
          rw [pr_unif]
          exact div_le_div₀ (by positivity) ((admissible.with_W.ordinary w (mem_filter.1 hw).1).trans ordinary)
            (by positivity) n_large
    _ = 1 / (L : ℝ) ^ 15 := by field_simp

/-- For a typical configuration, no point is reached from more than a tiny share of the locations. -/
theorem ex_sum_share_sq (admissible : Admissible f) (many : m₀ ≤ m) :
    𝐄 e : Fin (m + 1) → Location, ∑ z, Pr[a : Fin (m + 1) | z ∈ reach f (e a).1] ^ 2 ≤ 2 / (L : ℝ) ^ 13 := by
  have large : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / (L : ℝ) ^ 15 := one_div_le_one_div_of_le (by positivity) <|
    ((pow_le_pow_right₀ one_le_L (by norm_num)).trans m₀_large).trans (Nat.cast_le.2 (Nat.le_succ_of_le many))
  rw [Law.ex_sum]
  calc _ ≤ ∑ z, Pr[y : Y | z ∈ reach f y] * (1 / (L : ℝ) ^ 15 + 1 / (L : ℝ) ^ 15) := sum_le_sum fun z _ => by
        refine (ex_frequency_sq_le (m + 1) fun e : Location => z ∈ reach f e.1).trans ?_
        rw [pr_unif_fst (z ∈ reach f ·)]
        exact mul_le_mul_of_nonneg_left (add_le_add large (pr_mem_reach admissible z)) (Law.pr_nonneg _ _)
    _ ≤ (L : ℝ) ^ 2 * (1 / (L : ℝ) ^ 15 + 1 / (L : ℝ) ^ 15) := by
        rw [← sum_mul, sum_pr_mem]
        exact mul_le_mul_of_nonneg_right (Law.ex_le_const _ fun y => by exact_mod_cast card_reach f y) (by positivity)
    _ = 2 / (L : ℝ) ^ 13 := by field_simp; ring

/-- **Case 3.** A round can reach a heavy point with probability at most `1 / L`. -/
theorem rarely_heavy (admissible : Admissible f) (many : m₀ ≤ m) (Z : List Round) :
    Pr[e : Fin (m + 1) → Location | Meets (heavy (revealed Z e f)) (reach f (e 0).1)] ≤ 1 / L := by
  -- For any set of `L ^ 6` points, few locations reach one of them.
  have few (e : Fin (m + 1) → Location) {H : Finset U} (small : #H ≤ (L : ℝ) ^ 6) :
      Pr[a : Fin (m + 1) | Meets H (reach f (e a).1)] ≤
        (L : ℝ) ^ 6 * (1 / (L : ℝ) ^ 8) + (L : ℝ) ^ 8 * ∑ z, Pr[a : Fin (m + 1) | z ∈ reach f (e a).1] ^ 2 := by
    have split (p c : ℝ) (pos : 0 < c) : p ≤ 1 / c + c * p ^ 2 := by
      rw [div_add' _ _ _ pos.ne', le_div_iff₀ pos]; nlinarith only [sq_nonneg (c * p - 1 / 2)]
    simp only [not_disjoint_iff]
    refine ((Law.pr_exists_mem_le _ H _).trans (sum_le_sum fun z _ => split _ _ (pow_pos L_pos 8))).trans ?_
    rw [sum_add_distrib, mul_sum]
    exact add_le_add (sum_le_mul small (by positivity) fun _ _ => le_rfl)
      (sum_le_univ_sum_of_nonneg fun _ => by positivity)
  rw [← ex_ind, ex_own_location_eq (fun e a => 𝟙[Meets (heavy (revealed Z e f)) (reach f (e a).1)]) fun e π a => by
    simp only [revealed_comp_perm, Function.comp_apply]]
  refine (Law.ex_mono _ fun e => few e (card_heavy (revealed Z e f))).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
  have three : (3 : ℝ) ≤ L := le_trans (by norm_num) (million_le_P.trans P_le_L)
  calc _ ≤ (L : ℝ) ^ 6 * (1 / (L : ℝ) ^ 8) + (L : ℝ) ^ 8 * (2 / (L : ℝ) ^ 13) := by
        grw [ex_sum_share_sq admissible many]
    _ = (1 / L + 2 / (L : ℝ) ^ 4) / L := by field_simp
    _ ≤ (1 / 3 + 2 / 3 ^ 4) / L := by gcongr
    _ ≤ 1 / L := by gcongr; norm_num

end FunctionInversion
