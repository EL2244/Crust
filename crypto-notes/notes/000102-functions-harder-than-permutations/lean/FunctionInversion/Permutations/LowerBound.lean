import FunctionInversion.Statements
import FunctionInversion.Background.Inverters
import FunctionInversion.Background.Powers
import FunctionInversion.Trees

/-!
# The standard lower bound, for permutations

This is the argument of Section 2.1. Run the inverter on about `N / T` random challenges, one after another. A run is
*lucky* if it finds its preimage at a point that no earlier run has read. A successful inverter is lucky with constant
probability each time, because most of the table is still unread. With any fixed advice, a run is lucky with probability
`O(T / N)`. So each run accounts for about `log (N / T)` bits of advice.

The paper counts the lucky runs. It is enough here to compare the two probabilities that all of them are lucky.
-/

noncomputable section
namespace FunctionInversion
open Finset Cryptography Equiv

namespace Permutations
variable {N : ℕ} (R : Fin N → Tree (Fin N) (Fin N)) (d : ℕ)

/-! ## Lucky runs

The run on the challenge `y` consists of the first `d` steps of the tree `R y`. Lists of challenges have the
latest first. -/

/-- The points that the runs on these challenges read. -/
def read : List (Fin N) → (Fin N → Fin N) → Finset (Fin N)
  | [], _ => ∅
  | y :: earlier, f => read earlier f ∪ (R y).first d f

/-- Each of the runs queries a preimage of its challenge that the earlier ones have not read. -/
def AllLucky : List (Fin N) → (Fin N → Fin N) → Prop
  | [], _ => True
  | y :: earlier, f => AllLucky earlier f ∧ ∃ x ∈ (R y).first d f, x ∉ read R d earlier f ∧ f x = y

theorem card_read (ys : List (Fin N)) (f : Fin N → Fin N) : #(read R d ys f) ≤ ys.length * d := by
  induction ys with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    exact (card_union_le _ _).trans ((Nat.add_le_add ih ((R y).card_first d f)).trans_eq (Nat.succ_mul _ _).symm)

theorem read_adaptive : ∀ ys, Adaptive (read R d ys)
  | [] => fun _ _ _ => rfl
  | y :: ys => (read_adaptive ys).union ((R y).adaptive d)

theorem allLucky_determined : ∀ ys, DeterminedBy (read R d ys) (AllLucky R d ys)
  | [] => fun _ _ _ => rfl
  | y :: ys => fun f g agree => by
    have before := fun x hx => agree x (mem_union_left _ hx)
    have now := fun x hx => agree x (mem_union_right _ hx)
    rw [AllLucky, AllLucky, allLucky_determined ys f g before, read_adaptive R d ys f g before,
      (R y).adaptive d f g now]
    exact propext (and_congr_right' (exists_congr fun x => and_congr_right fun hx => by rw [now x hx]))

variable [NeZero N]

/-! ## Without advice, luck is rare -/

section
variable {S : (Fin N → Fin N) → Finset (Fin N)} {E : (Fin N → Fin N) → Prop} {z : (Fin N → Fin N) → Fin N}

/-- The next query `z` is no more likely to be the preimage of `y` than any other unread point `w`, because their
values can be exchanged. The event `E` is anything that the answers so far determine. -/
theorem pr_preimage_le_other (adaptive : Adaptive S) (hE : DeterminedBy S E) (hz : DeterminedBy S z) (y w : Fin N) :
    Pr[π : Perm (Fin N) | (E π ∧ z π ∉ S π ∧ π (z π) = y) ∧ w ∉ S π] ≤ Pr[π : Perm (Fin N) | E π ∧ π w = y] := by
  let exchange (π : Perm (Fin N)) := if z π ∉ S π ∧ w ∉ S π then π * swap (z π) w else π
  have agree (π : Perm (Fin N)) (h : z π ∉ S π ∧ w ∉ S π) : ∀ x ∈ S π, (π * swap (z π) w) x = π x := fun x hx =>
    congrArg π (swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx h.1) (ne_of_mem_of_not_mem hx h.2))
  have involution (π : Perm (Fin N)) : exchange (exchange π) = π := by
    by_cases h : z π ∉ S π ∧ w ∉ S π
    · simp only [exchange, ite_eq_left h, hz _ _ (agree π h), adaptive _ _ (agree π h), mul_assoc, swap_mul_self, mul_one]
    · simp only [exchange, ite_eq_right h]
  refine le_trans (Law.pr_mono _ fun π ⟨⟨happened, unread, found⟩, other⟩ => ?_)
    (ex_involution exchange involution fun π => 𝟙[E π ∧ π w = y]).le
  simp only [exchange, ite_eq_left (And.intro unread other), hE _ _ (agree π ⟨unread, other⟩)]
  exact ⟨happened, by simpa using found⟩

/-- While half of the table is unread, a new query finds the preimage of `y` with probability at most `2 / N`. -/
theorem pr_preimage_le (adaptive : Adaptive S) (half : ∀ f, 2 * #(S f) ≤ N) (hE : DeterminedBy S E)
    (hz : DeterminedBy S z) (y : Fin N) :
    Pr[π : Perm (Fin N) | E π ∧ z π ∉ S π ∧ π (z π) = y] ≤ 2 / N * Pr[π : Perm (Fin N) | E π] := by
  have unread (f) : (N : ℝ) / 2 ≤ ∑ w, 𝟙[w ∉ S f] := by
    have : (2 : ℝ) * #(S f) ≤ N := by exact_mod_cast half f
    simp only [ind_not, sum_sub_distrib, sum_ind_mem, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have once (π : Perm (Fin N)) : ∑ w, 𝟙[π w = y] = 1 := by
    rw [Equiv.sum_comp π fun v => 𝟙[v = y]]; simp [ind_eq_ite]
  rw [← inv_div, le_inv_mul_iff₀' (half_pos (Nat.cast_pos.2 (NeZero.pos N)))]
  calc Pr[π : Perm (Fin N) | E π ∧ z π ∉ S π ∧ π (z π) = y] * (N / 2)
      ≤ ∑ w, Pr[π : Perm (Fin N) | (E π ∧ z π ∉ S π ∧ π (z π) = y) ∧ w ∉ S π] := by
        simp only [← ex_ind, ← Law.ex_sum, ← Law.ex_mul_const, ind_and _ (_ ∉ _), ← mul_sum]
        exact Law.ex_mono _ fun π => mul_le_mul_of_nonneg_left (unread π) (ind_nonneg _)
    _ ≤ ∑ w, Pr[π : Perm (Fin N) | E π ∧ π w = y] := sum_le_sum fun w _ => pr_preimage_le_other adaptive hE hz y w
    _ = Pr[π : Perm (Fin N) | E π] := by simp only [← ex_ind, ← Law.ex_sum, ind_and, ← mul_sum, once, mul_one]

end

/-- **On a random permutation, each run of fixed trees is lucky with probability at most `2 d / N`.** -/
theorem pr_allLucky_le (ys : List (Fin N)) (half : 2 * (ys.length * d) ≤ N) :
    Pr[π : Perm (Fin N) | AllLucky R d ys π] ≤ (2 * d / N : ℝ) ^ ys.length := by
  induction ys with
  | nil => exact (Law.pr_le_one _ _).trans_eq (pow_zero _).symm
  | cons y ys ih =>
    rw [List.length_cons, Nat.succ_mul ys.length] at half
    -- If the run is lucky, then at some step `i` the query `z i` is the preimage and lies outside the read set `S i`.
    let S (i : ℕ) (f : Fin N → Fin N) := read R d ys f ∪ (R y).first i f
    let z (i : ℕ) (f : Fin N → Fin N) := ((R y).query i f).getD y
    have small (i) (hi : i ∈ range d) (f) : 2 * #(S i f) ≤ N :=
      (Nat.mul_le_mul_left 2 <| (card_union_le _ _).trans <|
        Nat.add_le_add (card_read R d ys f) (((R y).card_first i f).trans (mem_range.1 hi).le)).trans half
    calc Pr[π : Perm (Fin N) | AllLucky R d (y :: ys) π]
        ≤ Pr[π : Perm (Fin N) | ∃ i ∈ range d, AllLucky R d ys π ∧ z i π ∉ S i π ∧ π (z i π) = y] :=
          Law.pr_mono _ fun π ⟨before, x, queried, unread, found⟩ => by
            obtain ⟨i, lt, hi⟩ := (R y).mem_first.1 queried
            exact ⟨i, mem_range.2 lt, before, by simp [z, S, hi, unread, found, ((R y).query_eq_some.1 hi).2]⟩
      _ ≤ #(range d) * (2 / N * Pr[π : Perm (Fin N) | AllLucky R d ys π]) :=
          Law.pr_exists_mem_le_card_mul _ _ fun i hi =>
            pr_preimage_le (S := S i) (z := z i) ((read_adaptive R d ys).union ((R y).adaptive i)) (small i hi)
              ((allLucky_determined R d ys).mono fun _ => subset_union_left)
              ((((R y).query_determined i).comp (·.getD y)).mono fun _ => subset_union_right) y
      _ ≤ d * (2 / N * (2 * d / N : ℝ) ^ ys.length) := by rw [card_range]; gcongr; exact ih (by omega)
      _ = (2 * d / N : ℝ) ^ (y :: ys).length := by rw [List.length_cons]; ring

/-! ## A successful inverter is often lucky -/

/-- **If the trees find a fraction `2 p` of the preimages, then a run on a random challenge is lucky with probability at
least `p`**, as long as at most a fraction `p` of the table has been read. -/
theorem le_pr_allLucky (π : Perm (Fin N)) {p : ℝ} (nonneg : 0 ≤ p)
    (finds : 2 * p ≤ Pr[x : Fin N | x ∈ (R (π x)).first d π]) (k : ℕ) (few : k * d ≤ p * N) :
    p ^ k ≤ Pr[ys ∼ samples (unif (Fin N)) k | AllLucky R d ys π] := by
  induction k with
  | zero => simp [← ex_ind, AllLucky]
  | succ k ih =>
    have few : k * d ≤ p * N := le_trans (by gcongr; omega) few
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih few) nonneg).trans ?_
    rw [← ex_ind, ← ex_ind, ex_process_succ, ← Law.ex_mul_const]
    refine Law.ex_mono_support _ fun ys hys => ?_
    have old : Pr[x : Fin N | x ∈ read R d ys π] ≤ p := by
      rw [pr_unif_mem, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos N))]
      exact le_trans (by exact_mod_cast length_of_mem_process hys ▸ card_read R d ys π) few
    have lucky : p ≤ Pr[y : Fin N | ∃ x ∈ (R y).first d π, x ∉ read R d ys π ∧ π x = y] := by
      rw [← pr_unif_equiv π]
      refine le_of_add_le_add_left (le_trans (by linarith) (finds.trans
        (Law.pr_le_add _ (F := (· ∈ read R d ys π)) fun x found => ?_)))
      exact or_iff_not_imp_left.2 fun unread => ⟨x, found, unread, rfl⟩
    simp only [AllLucky, ind_and, Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left lucky (ind_nonneg _)

/-! ## Only the advice can explain the difference -/

variable {S T : ℕ}

/-- The trees of an inverter for one advice string. At the cost of one more step, they query their output. -/
def treesOf (A : Inverter N N S T) (a : Fin S → Bool) (y : Fin N) : Tree (Fin N) (Fin N) :=
  .ofAlg ((A.search a y).bind .query)

omit [NeZero N] in
theorem output_mem_treesOf (A : Inverter N N S T) (f : Fin N → Fin N) (y : Fin N) :
    A.output f y ∈ (treesOf A (A.advice f) y).first (T + 1) f := by
  rw [treesOf, Tree.first_ofAlg ((A.queries _ y).bind fun _ => QueryAlg.atMost_query _)]
  simp [Inverter.output]

/-- The two estimates of the probability that `k` runs are all lucky. -/
theorem luck_le_advice {𝒜 : Law (Inverter N N S T)} {ε : ℝ} (pos : 0 < ε)
    (successful : ε ≤ success 𝒜 (randomPermutation N)) (k : ℕ) (few : k * (T + 1 : ℕ) ≤ ε / 4 * N) :
    ε / 2 * (ε / 4) ^ k ≤ 2 ^ S * (2 * (T + 1 : ℕ) / N : ℝ) ^ k := by
  have le_one : ε ≤ 1 := successful.trans (Law.pr_le_one _ _)
  have half : 2 * (k * (T + 1)) ≤ N := by
    have : 2 * (k * (T + 1 : ℕ) : ℝ) ≤ N := by nlinarith only [few, le_one, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast this
  -- Fix the coins. On a fraction `ε / 2` of the permutations, the inverter finds a fraction `ε / 2` of the preimages.
  let rate (A : Inverter N N S T) (π : Perm (Fin N)) := Pr[x : Fin N | π (A.output π (π x)) = π x]
  obtain ⟨A, best⟩ := 𝒜.exists_ex_le fun A => 𝐄 π : Perm (Fin N), rate A π
  have often : ε / 2 ≤ Pr[π : Perm (Fin N) | ε / 2 ≤ rate A π] := by
    have := (successful.trans best).trans <| Law.ex_le_add_pr _ (bad := fun π => ε / 2 ≤ rate A π)
      (half_pos pos).le (fun _ => Law.pr_le_one _ _) fun _ h => (not_le.1 h).le
    linarith
  let luck (a : Fin S → Bool) (π : Perm (Fin N)) :=
    Pr[ys ∼ samples (unif (Fin N)) k | AllLucky (treesOf A a) (T + 1) ys π]
  have lucky (π : Perm (Fin N)) (good : ε / 2 ≤ rate A π) : (ε / 4) ^ k ≤ luck (A.advice π) π := by
    refine le_pr_allLucky _ _ π (by positivity) (le_trans (by linarith) (good.trans (Law.pr_mono _ ?_))) k few
    exact fun x found => by simpa only [π.injective found] using output_mem_treesOf A π (π x)
  calc ε / 2 * (ε / 4) ^ k ≤ 𝐄 π : Perm (Fin N), 𝟙[ε / 2 ≤ rate A π] * (ε / 4) ^ k := by
        rw [Law.ex_mul_const]; exact mul_le_mul_of_nonneg_right often (by positivity)
    _ ≤ 𝐄 π : Perm (Fin N), ∑ a, luck a π := Law.ex_mono _ fun π =>
        ind_mul_le (sum_nonneg fun _ _ => Law.pr_nonneg _ _) fun good => (lucky π good).trans <|
          single_le_sum (f := (luck · π)) (fun _ _ => Law.pr_nonneg _ _) (mem_univ _)
    _ = ∑ a, 𝐄 ys ∼ samples (unif (Fin N)) k, Pr[π : Perm (Fin N) | AllLucky (treesOf A a) (T + 1) ys π] := by
        rw [Law.ex_sum]; exact sum_congr rfl fun a _ => Law.ex_comm _ _ _
    _ ≤ 2 ^ S * (2 * (T + 1 : ℕ) / N : ℝ) ^ k :=
        sum_le_mul (by simp) (by positivity) fun a _ => Law.ex_le_const_support _ fun ys hys => by
          obtain rfl := length_of_mem_process hys
          exact pr_allLucky_le _ _ ys half

/-- **There is room for `ε N / (16 T)` runs, and each accounts for `log u` bits**, if `u ≤ ε² N / (64 T)`. -/
theorem runs_mul_log_le_advice {𝒜 : Law (Inverter N N S T)} {ε u : ℝ} (pos : 0 < ε) (T_pos : 1 ≤ T)
    (successful : ε ≤ success 𝒜 (randomPermutation N)) (one_le : 1 ≤ u) (small : 64 * u * T ≤ ε ^ 2 * N) :
    ε * N / (16 * T) * Real.logb 2 u ≤ S := by
  have le_one : ε ≤ 1 := successful.trans (Law.pr_le_one _ _)
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have T_pos : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T_pos
  have steps : ((T + 1 : ℕ) : ℝ) ≤ 2 * T := by push_cast; linarith
  have room : 1 ≤ ε * N / (8 * T) := by
    rw [one_le_div (by positivity)]
    nlinarith only [small, one_le, T_pos, mul_le_of_le_one_left (mul_pos pos N_pos).le le_one]
  obtain ⟨k, k_pos, many, few⟩ : ∃ k : ℕ, 0 < k ∧ ε * N / (8 * T) / 2 ≤ k ∧ k ≤ ε * N / (8 * T) :=
    ⟨_, Nat.floor_pos.2 room, (Nat.div_two_lt_floor room).le, Nat.floor_le (by positivity)⟩
  have luck := luck_le_advice pos successful k <|
    calc (k * (T + 1 : ℕ) : ℝ) ≤ ε * N / (8 * T) * (2 * T) := by gcongr
      _ = ε / 4 * N := by field_simp; ring
  have rare : (2 * (T + 1 : ℕ) / N : ℝ) * u ≤ ε / 4 * (ε / 4) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ N_pos]
    nlinarith only [small, steps, one_le]
  have bound : u ^ k ≤ 2 ^ S := le_of_mul_le_mul_left (a := ε / 2 * (ε / 4) ^ k) (by
    calc ε / 2 * (ε / 4) ^ k * u ^ k ≤ 2 ^ S * ((2 * (T + 1 : ℕ) / N : ℝ) * u) ^ k := by
          rw [mul_pow _ u, ← mul_assoc]; exact mul_le_mul_of_nonneg_right luck (by positivity)
      _ ≤ 2 ^ S * ((ε / 4) ^ k * (ε / 4) ^ k) := by rw [← mul_pow]; gcongr 2 ^ S * ?_ ^ k
      _ ≤ ε / 2 * (ε / 4) ^ k * 2 ^ S := by
          rw [mul_comm]
          gcongr ?_ * _ * _
          exact (pow_le_of_le_one (by positivity) (by linarith) k_pos.ne').trans (by linarith)) (by positivity)
  calc ε * N / (16 * T) * Real.logb 2 u ≤ k * Real.logb 2 u :=
        mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by ring)) many) (Real.logb_nonneg one_lt_two one_le)
    _ ≤ S := by rwa [← Real.logb_pow, Real.logb_le_iff_le_pow one_lt_two (by positivity)]

end Permutations

/-- **Inverting a random permutation requires `S T = Ω(N log N)`.** -/
theorem permutation_lower_bound : PermutationLowerBound := by
  intro ε δ ε_pos δ_pos
  obtain ⟨N₀, large⟩ := exists_forall_le_rpow (64 / ε ^ 2) (half_pos δ_pos)
  refine ⟨ε * δ / 32, by positivity, N₀, fun N S T _ hN T_pos T_le 𝒜 successful => ?_⟩
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  -- Each run accounts for `log u` bits, where `u = N ^ (δ / 2)`.
  have small : 64 * (N : ℝ) ^ (δ / 2) * T ≤ ε ^ 2 * N :=
    calc 64 * (N : ℝ) ^ (δ / 2) * T ≤ ε ^ 2 * (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) * T := by
          gcongr; exact (div_le_iff₀' (by positivity)).1 (large N hN)
      _ = ε ^ 2 * ((N : ℝ) ^ δ * T) := by rw [mul_assoc (ε ^ 2), ← Real.rpow_add N_pos, add_halves, mul_assoc]
      _ ≤ ε ^ 2 * N := by gcongr; exact rpow_mul_le_of_le_rpow_one_sub N_pos T_le
  have bound := Permutations.runs_mul_log_le_advice ε_pos T_pos successful
    (Real.one_le_rpow (Nat.one_le_cast.2 (NeZero.pos N)) (half_pos δ_pos).le) small
  rw [Real.logb_rpow_eq_mul_logb_of_pos N_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at bound
  linarith

end FunctionInversion
