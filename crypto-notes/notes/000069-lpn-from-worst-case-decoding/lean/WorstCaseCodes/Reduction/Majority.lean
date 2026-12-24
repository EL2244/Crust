import WorstCaseCodes.Background.Finner
import WorstCaseCodes.Reduction.Notions

/-!
# A majority removes the weak spots (Lemma 3.4)

An admissible set at most doubles the total load, so very few positions are *crowded*, that is, lie in more than `r` of the
`K` weak spots. The error almost always misses them. Every other bit of the error can mislead at most `r` of the partial
detectors, and by Finner's inequality it takes a rare coincidence to mislead half of them.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

/-! ## Few positions are crowded -/

section
variable {n b : ℕ} {spots : List (Finset (Fin n))}

/-- The positions that lie in more than `j` of the sets. -/
def crowded (j : ℕ) (spots : List (Finset (Fin n))) : Finset (Fin n) := {i | j < spots.countP (i ∈ ·)}

/-- Each admissible set at most doubles the total load. -/
theorem Spread.sum_load_le (spread : Spread b spots) : ∑ i, load b spots i ≤ 2 ^ spots.length * n := by
  induction spots with
  | nil => simp [load]
  | cons Ψ older ih =>
    calc ∑ i, load b (Ψ :: older) i ≤ ∑ i, (load b older i + if i ∈ Ψ then b * load b older i else 0) :=
          sum_le_sum fun i _ => by by_cases mem : i ∈ Ψ <;> simp [load, mem, pow_succ']
      _ = ∑ i, load b older i + b * ∑ i ∈ Ψ, load b older i := by simp [sum_add_distrib, mul_sum]
      _ ≤ _ := by rw [List.length_cons, pow_succ]; linarith [ih spread.2, show _ ≤ _ from spread.1]

/-- The bound (3.4) on the overlaps of an admissible list. -/
theorem Spread.card_crowded_le (spread : Spread b spots) (pos : 0 < b) (j : ℕ) :
    #(crowded j spots) * b ^ (j + 1) ≤ 2 ^ spots.length * n :=
  calc _ = ∑ _i ∈ crowded j spots, b ^ (j + 1) := by simp
    _ ≤ ∑ i ∈ crowded j spots, load b spots i := sum_le_sum fun _ hi => Nat.pow_le_pow_right pos (mem_filter.1 hi).2
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans spread.sum_load_le

end

variable {h : ℕ} {P : Params h}

/-- The error almost always misses the crowded positions. -/
theorem Spread.pr_meets_crowded_le {spots : List (Finset (Fin P.n))} (spread : Spread P.b spots) (hP : P.InRange)
    (count : spots.length = K h) : (P.noise.pr fun y => ∃ j ∈ crowded (r h) spots, y j = 1) ≤ P.ω ^ (h + 1) := by
  have b_pos : 0 < P.b := lt_of_lt_of_le (by positivity) hP.b_large
  have few : #(crowded (r h) spots) * P.N ^ (h + 1) * P.b ^ h ^ 2 ≤ P.n := by
    have powers : P.N ^ (h + 1) * P.b ^ h ^ 2 * P.b ≤ P.b ^ (r h + 1) := by
      rw [Params.N, ← pow_mul, ← pow_add, ← pow_succ, r]
      exact Nat.pow_le_pow_right b_pos (by linarith [Nat.le_self_pow two_ne_zero h])
    have card := spread.card_crowded_le b_pos (r h)
    have small : 2 ^ spots.length * P.n ≤ P.b * P.n := Nat.mul_le_mul_right _ (by have := hP.b_large; rw [count]; omega)
    exact Nat.le_of_mul_le_mul_right (by linarith [Nat.mul_le_mul_left #(crowded (r h) spots) powers]) b_pos
  have N_pos : (0 : ℝ) < P.N := Nat.cast_pos.2 hP.N_pos
  have errors : P.w ≤ (P.b : ℝ) ^ h ^ 2 := by
    have square := hP.few_errors
    rw [Params.ω, _root_.one_div_pow, mul_one_div, div_le_one (by positivity)] at square
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (square.trans_eq (by rw [Params.N]; push_cast; ring))
  refine (P.noise.pr_exists_mem_le_card_mul (crowded (r h) spots) fun j _ => (hP.pr_noise_apply j).le).trans ?_
  generalize #(crowded (r h) spots) = size at few
  have few' : (size * P.N ^ (h + 1) * P.b ^ h ^ 2 : ℝ) ≤ P.n := by exact_mod_cast few
  have total := (mul_le_mul_of_nonneg_left errors (by positivity)).trans few'
  rw [Params.ω, _root_.one_div_pow, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by rw [Params.w] at total; linarith) (Nat.cast_pos.2 hP.n_pos)

/-! ## Few partial detectors are misled at once -/

/-- Conditioning on the error missing `S` is the same as erasing the error there. -/
private theorem pr_erased_mul_le (S : Finset (Fin P.n)) (E : Str P.n → Prop) :
    (P.noise.pr fun y => E fun j => if j ∈ S then 0 else y j) * (P.noise.pr fun y => ¬∃ j ∈ S, y j = 1) ≤ P.noise.pr E := by
  have resample : ((P.noise.prod P.noise).map fun y j => if j ∈ S then y.2 j else y.1 j) = P.noise :=
    Law.pi_resample (fun _ => bernoulliBit P.η) (· ∈ S)
  rw [← Law.pr_prod_and]
  refine le_trans (Law.pr_mono _ fun y ⟨occurs, misses⟩ => ?_) (congrArg (·.pr E) resample).le
  refine (congrArg E (funext fun j => ?_)).mp occurs
  dsimp only
  split_ifs with mem
  exacts [(F2.ne_one_iff.1 fun one => misses ⟨j, mem, one⟩).symm, rfl]

/-- Unlikely events that overlap little, outside a set that the error seldom meets, seldom have a majority. -/
theorem pr_most_misled_le (hP : P.InRange) {M : ℕ} (count : M = K h) (Ψ : Fin M → Finset (Fin P.n))
    (E : Fin M → Str P.n → Prop) [∀ t y, Decidable (E t y)] (depends : ∀ t, DependsOn (E t) (Ψ t))
    (rare : ∀ t, P.noise.pr (E t) ≤ 13 * P.ω) {S : Finset (Fin P.n)} (overlap : ∀ j ∉ S, #{t | j ∈ Ψ t} ≤ r h)
    (missed : (P.noise.pr fun y => ∃ j ∈ S, y j = 1) ≤ P.ω ^ (h + 1)) :
    (P.noise.pr fun y => M < 2 * #{t | E t y}) ≤ 2 * P.ω ^ (h + 1) := by
  have ω_pos := hP.ω_pos
  let erased (y : Str P.n) : Str P.n := fun j => if j ∈ S then 0 else y j
  have still_rare (t) : (P.noise.pr fun y => E t (erased y)) ≤ 14 * P.ω := by
    have product := (pr_erased_mul_le S (E t)).trans (rare t)
    have usual : 13 / 14 ≤ P.noise.pr fun y => ¬∃ j ∈ S, y j = 1 := by
      rw [Law.pr_not]
      linarith [hP.ω_small, pow_le_of_le_one ω_pos.le (by linarith [hP.ω_small]) h.add_one_ne_zero]
    linarith [mul_le_mul_of_nonneg_left usual (P.noise.pr_nonneg fun y => E t (erased y))]
  have tail := finner_tail (r := r h) (fun _ => bernoulliBit P.η) (Ψ · \ S) (fun t y => E t (erased y))
    (Nat.mul_pos (by norm_num) (pow_pos hP.h_pos 2))
    (fun j => by by_cases mem : j ∈ S; exacts [by simp [mem], by simpa [mem] using overlap j mem])
    (fun t y y' agree => depends t fun j hj => ite_congr rfl (fun _ => rfl) fun out => agree j (mem_sdiff.2 ⟨hj, out⟩))
    (by positivity) still_rare (2 * (h + 1))
  have small : 2 ^ K h * (14 * P.ω) ^ (2 * (h + 1)) ≤ P.ω ^ (h + 1) := by
    have base : 196 * 2 ^ K h * P.ω ≤ 1 := by
      rw [Params.ω, mul_one_div]
      exact div_le_one_of_le₀ (by exact_mod_cast hP.N_large) (Nat.cast_nonneg _)
    calc _ ≤ (2 ^ K h) ^ (h + 1) * (14 * P.ω) ^ (2 * (h + 1)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ one_le_two) h.succ_ne_zero) (by positivity)
      _ = (2 ^ K h * (14 * P.ω) ^ 2) ^ (h + 1) := by rw [pow_mul, ← mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_right base ω_pos.le]) _
  rw [Fintype.card_fin, show (2 : ℝ) ^ M = 2 ^ K h by rw [count]] at tail
  refine le_trans (P.noise.pr_le_add fun y many => or_iff_not_imp_left.2 fun misses => ?_)
    ((add_le_add missed (tail.trans small)).trans_eq (two_mul _).symm)
  have same : erased y = y := funext fun j =>
    ite_eq_right_iff.2 fun mem => (F2.ne_one_iff.1 fun one => misses ⟨j, mem, one⟩).symm
  rw [same]
  rw [K] at count
  linarith

/-! ## The vote -/

/-- Unless most votes have an excuse for being 1, a majority of ones needs a vote of 1 without an excuse. -/
private theorem pr_majority_le {M : ℕ} (votes : Fin M → Law F2) (excused : Fin M → Prop) [DecidablePred excused] :
    (majority votes).pr (· = 1) ≤
      (if M < 2 * #{t | excused t} then 1 else 0) + ∑ t, (votes t).pr fun b => b = 1 ∧ ¬excused t := by
  split_ifs with most
  · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => Law.pr_nonneg _ _))
  simp only [zero_add, ← Law.pr_pi_apply votes]
  refine le_trans (Law.pr_mono (Law.pi votes) fun bits wins => ?_) (Law.pr_exists_le _ _)
  have many : M < 2 * hammingNorm bits := by simpa using wins
  by_contra none
  have : hammingNorm bits ≤ #{t | excused t} :=
    hammingNorm_le_card fun t ht => F2.ne_one_iff.1 fun one => none ⟨t, one, by simpa using ht⟩
  omega

private theorem card_indices_eq_countP {X : Type} (p : X → Prop) [DecidablePred p] (l : List X) :
    #{t : Fin l.length | p l[t]} = l.countP (p ·) := by
  rw [card_filter]
  induction l with
  | nil => simp
  | cons x l ih => exact (Fin.sum_univ_succ _).trans (by by_cases first : p x <;> simp [first, ← ih, add_comm])

/-- **Lemma 3.4.** The majority of `K` partial detectors with well-spread weak spots is a detector. -/
theorem isDetector_majority (hP : P.InRange) {X : Type} (D : X → Str P.k → Law F2) (Ψ : X → Finset (Fin P.n))
    {voters : List X} {i : Fin P.n} {l : ℕ} (hl : l ≤ h) (count : voters.length = K h)
    (each : ∀ R ∈ voters, P.IsPartialDetector (D R) (Ψ R) i l) (spread : Spread P.b (voters.map Ψ)) :
    P.IsDetector (fun u => majority fun t : Fin voters.length => D voters[t] u) i (B h * P.ω ^ l) := by
  classical
  have voter (t : Fin voters.length) := each voters[t] (List.getElem_mem _)
  refine ⟨fun u => ?_, ?_⟩
  · simp only [(voter _).odd u]
    exact majority_flip ⟨2 * r h * (h + 1), by rw [count, K]; ring⟩ _
  choose E depends rare quiet using fun t => (voter t).quiet
  have misled := pr_most_misled_le hP count (fun t => Ψ voters[t]) E depends rare
    (fun j hj => by rw [card_indices_eq_countP (j ∈ Ψ ·)]; simpa [crowded, Function.comp_def] using hj)
    (spread.pr_meets_crowded_le hP (by simpa using count))
  have higher : P.ω ^ (h + 1) ≤ P.ω ^ l * (1 / 196) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_of_le_one hP.ω_pos.le (by linarith [hP.ω_small]) hl) hP.ω_small hP.ω_pos.le
      (pow_nonneg hP.ω_pos.le l)
  calc _ ≤ _ := P.noise.ex_mono fun y => pr_majority_le _ (E · y)
    _ ≤ 2 * P.ω ^ (h + 1) + ∑ _t : Fin voters.length, 51 * P.ω ^ l := by
      rw [Law.ex_add, Law.ex_sum, ← Law.pr_eq]
      exact add_le_add misled (sum_le_sum fun t _ => quiet t)
    _ ≤ _ := by
      have one_le : (1 : ℝ) ≤ K h := Nat.one_le_cast.2 (Nat.succ_pos _)
      simp only [sum_const, card_univ, Fintype.card_fin, count, nsmul_eq_mul, B, Nat.cast_mul, Nat.cast_ofNat]
      linarith [mul_le_mul_of_nonneg_right one_le (pow_nonneg hP.ω_pos.le l), pow_nonneg hP.ω_pos.le l]

end WorstCaseCodes
