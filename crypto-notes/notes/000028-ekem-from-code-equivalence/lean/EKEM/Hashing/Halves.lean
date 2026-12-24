import EKEM.Background.Domination
import EKEM.Correctness.Halves
import EKEM.Hashing.Numbers
import Shared.Probability.Birthday

/-! # Sorting gives an almost uniform half

A half `A` is certain to come out if its integers are all above the others, and it can come out only if that is so after
1 is added to them. By symmetry, the probability of the first event does not depend on `A`. -/

noncomputable section
namespace EKEM
open Finset

namespace Sorting
variable {v : Fin n → ℕ} {i j : Fin n} {A B : Finset (Fin n)}

/-- The place of position `i` in the decreasing order. -/
def rank (v : Fin n → ℕ) (i : Fin n) : ℕ := #{j | v i < v j ∨ v i = v j ∧ i < j}

def top (v : Fin n → ℕ) : Finset (Fin n) := {i | rank v i < half}

theorem rank_lt_rank (h : v i < v j ∨ v i = v j ∧ i < j) : rank v j < rank v i :=
  card_lt_card ⟨fun l hl => by simp only [mem_filter, mem_univ, true_and] at hl ⊢; omega,
    fun sub => by simpa using sub (mem_filter.2 ⟨mem_univ j, h⟩)⟩

theorem card_top (v : Fin n → ℕ) : #(top v) = half := by
  have inj : (rank v).Injective := fun i j h => by
    have := @rank_lt_rank v i j
    have := @rank_lt_rank v j i
    omega
  have all : univ.image (rank v) = range n := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun i _ => ?_) (by simp [card_image_of_injective _ inj])
    simpa [rank] using card_lt_card (filter_ssubset.2 ⟨i, mem_univ i, by simp⟩ :
      ({j | v i < v j ∨ v i = v j ∧ i < j} : Finset (Fin n)) ⊂ univ)
  have : (top v).image (rank v) = range half := by
    ext r
    have := Finset.ext_iff.1 all r
    simp only [top, Finset.mem_image, mem_filter, mem_univ, true_and, mem_range, n] at this ⊢
    grind
  rw [← card_image_of_injective _ inj, this, card_range]

theorem le_of_mem_top (hi : i ∈ top v) (hj : j ∉ top v) : v j ≤ v i := by
  have := @rank_lt_rank v i j
  simp only [top, mem_filter, mem_univ, true_and] at hi hj
  omega

/-- The integers at `A` are above all the others. -/
def Above (A : Finset (Fin n)) (v : Fin n → ℕ) : Prop := ∀ i ∈ A, ∀ j ∉ A, v j < v i

theorem Above.top_eq (h : Above A v) (card : #A = half) : top v = A := by
  by_contra ne
  obtain ⟨i, hi, hi'⟩ := not_subset.1 fun sub :
    A ⊆ top v => ne (eq_of_subset_of_card_le sub (by rw [card_top, card])).symm
  obtain ⟨j, hj, hj'⟩ := not_subset.1 fun sub : top v ⊆ A => ne (eq_of_subset_of_card_le sub (by rw [card_top, card]))
  exact not_le.2 (h i hi j hj') (le_of_mem_top hj hi')

variable (M : ℕ) [NeZero M]

/-- Independent uniform integers below `M`. -/
def integers : Law (Fin n → ℕ) := law fun (v : Fin n → Fin M) i => v i

theorem pr_above_congr (h : #A = #B) : (integers M).pr (Above A) = (integers M).pr (Above B) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ B ↔ i ∈ A := by
    have : NeZero n := ⟨by simp [n_eq]⟩
    have same : (unif (Fin n)).pr (· ∈ A) = (unif (Fin n)).pr (· ∈ B) := by rw [pr_unif_mem, pr_unif_mem, h]
    obtain ⟨σ, hσ⟩ := exists_perm_of_law_eq (X := fun i => decide (i ∈ A)) (Y := fun i => decide (i ∈ B))
      (Law.ext_pr fun b => by cases b <;> simp [pr_law, Law.pr_not, same])
    exact ⟨σ, by simpa using hσ⟩
  rw [integers, pr_law, pr_law, ← pr_unif_comp (law_restrict σ.injective)]
  refine Law.pr_congr _ fun v => ?_
  simp only [Above]
  rw [σ.surjective.forall (p := fun i => i ∈ B → _)]
  exact forall_congr' fun i => by rw [σ.surjective.forall (p := fun j => j ∉ B → _)]; simp only [hσ]

abbrev halves : Finset (Finset (Fin n)) := powersetCard half univ

theorem mem_halves : A ∈ halves ↔ #A = half := mem_powersetCard_univ

theorem pr_above_le_mass (card : #A = half) : (integers M).pr (Above A) ≤ ((integers M).map top).mass A :=
  Law.pr_mono (integers M) fun _ h => h.top_eq card

theorem card_mul_pr_above (card : #A = half) :
    #halves * (integers M).pr (Above A) ∈ Set.Icc (1 - (n : ℝ) ^ 2 / M) 1 := by
  rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl fun B hB => pr_above_congr M (card.trans (mem_halves.1 hB).symm)]
  constructor
  · have distinct := pr_not_injective (ι := Fin n) (α := Fin M)
    rw [Law.pr_not, Fintype.card_fin, Fintype.card_fin, sub_le_comm] at distinct
    refine distinct.trans (le_trans ?_ (Law.pr_exists_mem_le ..))
    exact Law.pr_mono (unif (Fin n → Fin M)) fun v inj => ⟨_, mem_halves.2 (card_top (v ·)), fun i hi j hj =>
      (le_of_mem_top hi hj).lt_of_ne fun eq => hj (inj (Fin.ext eq) ▸ hi)⟩
  · exact (sum_le_sum fun B hB => pr_above_le_mass M (mem_halves.1 hB)).trans
      ((Law.pr_mem ..).ge.trans (Law.pr_le_one ..))

theorem mass_le_pr_above :
    ((M : ℝ) / (M + 1)) ^ n * ((integers M).map top).mass A ≤ (integers (M + 1)).pr (Above A) := by
  classical
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  rw [Law.mass_map, integers, integers, pr_law, pr_law, pr_unif, pr_unif, div_pow, mul_comm]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_succ]
  rw [div_mul_div_cancel₀ (by positivity)]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  refine card_le_card_of_injOn (fun v i => if i ∈ A then (v i).succ else (v i).castSucc) (fun v hv => ?_)
    fun v _ v' _ h => funext fun i => by have := congrFun h i; by_cases i ∈ A <;> simp_all
  obtain rfl := (mem_filter.1 hv).2
  exact mem_filter.2 ⟨mem_univ _, fun i hi j hj => by simpa [hi, hj, Nat.lt_succ_iff] using le_of_mem_top hi hj⟩

theorem mass_uniformHalf (A : Finset (Fin n)) : uniformHalf.mass A = if #A = half then 1 / (#halves : ℝ) else 0 := by
  simp only [← mem_halves]
  exact (congrArg (Law.mass · A) uniformHalf_eq).trans (mass_unifOn halves halves_nonempty A)

end Sorting

open Sorting

/-- The half that `readHalf` takes from a uniform string. -/
def sortedHalf : Law (Finset (Fin n)) := law fun c : Chunk (8 * 46 * n) => readHalf (padded c.toList)

theorem card_readHalf (s : ℕ → Bool) : #(readHalf s) = half := Sorting.card_top _

theorem readHalf_congr {s s' : ℕ → Bool} (h : ∀ k < 8 * 46 * n, s k = s' k) : readHalf s = readHalf s' :=
  congrArg top <| funext fun i => congrArg number <| first_eq_first.2 fun b _ => h _ (by omega)

theorem sortedHalf_eq (M : ℕ) [NeZero M] (hM : M = 2 ^ (8 * 46)) : sortedHalf = (integers M).map top :=
  Law.ext' fun φ => ex_numbers hM (fun i b => 8 * (46 * i + (45 - b / 8)) + b % 8) (by omega) (by omega) (φ ∘ top)

set_option exponentiation.threshold 400 in
theorem sortedHalf_inside :
    Inside (1 - 1 / 2 ^ 340) uniformHalf sortedHalf ∧ Inside (1 - 1 / 2 ^ 340) sortedHalf uniformHalf := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ (8 * 46) := ⟨_, rfl⟩
  have : NeZero M := ⟨hM ▸ (Nat.two_pow_pos _).ne'⟩
  have real : (M : ℝ) = 2 ^ 340 * 2 ^ 28 := by rw [← pow_add, hM, Nat.cast_pow, Nat.cast_ofNat]
  rw [sortedHalf_eq M hM, Inside, Inside, ← forall_and]
  have big : (0 : ℝ) < 2 ^ 340 := by positivity
  generalize (2 : ℝ) ^ 340 = c at real big ⊢
  clear hM
  intro A
  rw [mass_uniformHalf]
  split_ifs with card
  · have pos : (0 : ℝ) < #halves := Nat.cast_pos.2 (card_pos.2 ⟨A, mem_halves.2 card⟩)
    constructor
    · refine le_trans ?_ (pr_above_le_mass M card)
      rw [mul_one_div, div_le_iff₀' pos]
      refine le_trans (sub_le_sub_left ?_ 1) (card_mul_pr_above M card).1
      rw [real, n_eq, div_le_div_iff₀ (by positivity) big]
      push_cast
      linarith
    · refine le_trans ?_ ((le_div_iff₀' pos).2 (card_mul_pr_above (M + 1) card).2)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Law.mass_nonneg ..)) (mass_le_pr_above M)
      have small : n * (1 / ((M : ℝ) + 1)) ≤ 1 / c := by
        rw [mul_one_div, real, n_eq, div_le_div_iff₀ (by positivity) big]
        push_cast
        linarith
      have ratio : (M : ℝ) / (M + 1) = 1 + -(1 / (M + 1)) := by field_simp; ring
      have nonneg : 0 ≤ (M : ℝ) / (M + 1) := by positivity
      rw [ratio] at nonneg ⊢
      exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) n)
  · rw [Law.mass_map, Law.pr_eq_zero _ fun v (h : top v = A) => card (h ▸ card_top v)]
    simp

end EKEM
