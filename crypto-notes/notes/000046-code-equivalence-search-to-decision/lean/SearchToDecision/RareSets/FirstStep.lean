import SearchToDecision.RareSets.Doubling

/-!
# From a fair share of the neighbors to nearly all

Think of `b` as the indicator of a rare set, and of `a` as that of the codes with a fair share of their neighbors in the set.
From such a code, fairly often two middle points lie in the set, and then usually a fair share of the neighbors of the far end
do. The third middle point is an arbitrary neighbor, yet it leads to the same far end. So from *nearly every* neighbor the
walk has a fair chance of returning. This starts the doubling, in the proof of Lemma 11.4.
-/

noncomputable section
namespace SearchToDecision
open Fintype (card)
namespace RareSets

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

/-- The hypotheses of Lemma 11.4, with `δ = 1/W`. The set `b` has a very small measure `ς`. The set `a` is not much smaller,
and a share `δ` of the neighbors of its points lie in `b`. -/
structure NearRareSet (m : ℕ) (δ ς : ℝ) (a b : Matrix ρ ι F → ℝ) : Prop where
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 2 ^ 20
  ς_pos : 0 < ς
  ς_le : ς ≤ δ ^ 50
  a_nonneg : ∀ x, 0 ≤ a x
  a_le_one : ∀ x, a x ≤ 1
  b_nonneg : ∀ x, 0 ≤ b x
  b_le_one : ∀ x, b x ≤ 1
  rare : 𝔼 x, b x ≤ ς
  frequent : δ ^ 2 * ς ≤ 𝔼 x, a x
  near : ∀ x, T m b x < δ → a x ≤ δ ^ 3 * ς

namespace NearRareSet
variable {m : ℕ} {δ ς : ℝ} {a b : Matrix ρ ι F → ℝ} {Bad : Matrix ρ ι F → Prop} (h : NearRareSet m δ ς a b)
include h

theorem mean_pos : 0 < 𝔼 x, a x := (mul_pos (pow_pos h.δ_pos 2) h.ς_pos).trans_le h.frequent

/-- The set `a` is rare too. -/
theorem mean_le : 𝔼 x, a x ≤ 2 * δ ^ 49 := by
  have δ_pos := h.δ_pos
  have ς_pos := h.ς_pos
  have δ_le : δ ≤ 1 := by linarith [h.δ_le]
  have bound (x) : δ * a x ≤ ς + T m b x := by
    rcases lt_or_ge (T m b x) δ with away | close
    · grw [h.near x away, pow_le_one₀ δ_pos.le δ_le, δ_le]
      linarith [T_nonneg m h.b_nonneg x]
    · grw [h.a_le_one x]
      linarith
  have on_average := Law.ex_mono (unif _) bound
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, mean_T] at on_average
  exact le_of_mul_le_mul_left (by linarith [h.rare, h.ς_le]) δ_pos

/-- Little of the mass of `a` lies where `a` is small or the set `b` is not near. -/
theorem massOn_small_le : massOn a (fun x => T m b x < δ ∨ a x < δ ^ 4) ≤ 2 * (δ ^ 3 * ς) := by
  have δ_pos := h.δ_pos
  have ς_pos := h.ς_pos
  have bound (x) : a x * ind (T m b x < δ ∨ a x < δ ^ 4) ≤ δ ^ 3 * (ς + T m b x) := by
    have nonneg := T_nonneg m h.b_nonneg x
    refine mul_ind_le (by positivity) fun small => ?_
    rcases lt_or_ge (T m b x) δ with away | close
    · grw [h.near x away, ← nonneg, add_zero]
    · grw [small.resolve_left close.not_gt, ← close, ← ς_pos, zero_add, pow_succ]
  calc _ ≤ 𝔼 x, δ ^ 3 * (ς + T m b x) := Law.ex_mono _ bound
    _ ≤ δ ^ 3 * (ς + ς) := by grw [Law.ex_const_mul, Law.ex_add, Law.ex_const, mean_T, h.rare]
    _ = _ := by ring

/-- It is rare that two middle points lie in `b` while the walk hardly returns to `a` from a third. Either few neighbors of
the far end lie in `b`, and two hits are unlikely; or many do, and the third point lies in a small set, on which `T a` then
has little mass. -/
theorem two_hits_and_no_return {c d : F} (hcd : c ≠ d) {t : ℝ} (ht : 0 < t) :
    𝔼 x, a x * (𝔼 ℓ : Line F ρ ι m, b (middle x ℓ c) * b (middle x ℓ d) * ind (T m a (middle x ℓ 0) < t ^ 2)) ≤ 2 * t * ς := by
  have once := T_nonneg m h.b_nonneg
  have cut {u v : ℝ} (hv : 0 ≤ v) : u * ind (u < v) ≤ v := mul_ind_le hv le_of_lt
  have cases (x) (ℓ : Line F ρ ι m) : a x * (b (middle x ℓ c) * b (middle x ℓ d) * ind (T m a (middle x ℓ 0) < t ^ 2)) ≤
      b (middle x ℓ c) * b (middle x ℓ d) * ind (T m b (far x ℓ) < t) +
        a x * (ind (T m a (middle x ℓ 0) < t ^ 2) * T m b (far x ℓ)) / t := by
    have hits := mul_nonneg (h.b_nonneg (middle x ℓ c)) (h.b_nonneg (middle x ℓ d))
    have hits_le := mul_le_one₀ (h.b_le_one (middle x ℓ c)) (h.b_nonneg (middle x ℓ d)) (h.b_le_one _)
    have leaves := mul_nonneg (h.a_nonneg x) (ind_nonneg (T m a (middle x ℓ 0) < t ^ 2))
    have leaves_le := mul_le_one₀ (h.a_le_one x) (ind_nonneg (T m a (middle x ℓ 0) < t ^ 2)) (ind_le_one _)
    rw [mul_left_comm (a x), ← mul_assoc (a x), mul_div_assoc]
    rcases lt_or_ge (T m b (far x ℓ)) t with few | many
    · exact le_add_of_le_of_nonneg (by grw [ind_true few, leaves_le]) (by positivity [once (far x ℓ)])
    · exact le_add_of_nonneg_of_le (by positivity) (by grw [hits_le, ← (one_le_div ht).2 many, mul_comm])
  have if_few : 𝔼 x, 𝔼 ℓ : Line F ρ ι m, b (middle x ℓ c) * b (middle x ℓ d) * ind (T m b (far x ℓ) < t) ≤ (𝔼 x, b x) * t :=
    calc _ = _ := mean_reverse fun y E => b (E c) * b (E d) * ind (T m b y < t)
      _ = 𝔼 y, T m b y * (T m b y * ind (T m b y < t)) := Law.ex_congr _ fun y => by
          rw [Law.ex_mul_const, mean_two_middles hcd, mul_assoc]
      _ ≤ 𝔼 y, T m b y * t := Law.ex_mono _ fun y => by grw [cut ht.le]; exact once y
      _ = _ := by rw [Law.ex_mul_const, mean_T]
  have if_many : 𝔼 x, 𝔼 ℓ : Line F ρ ι m, a x * (ind (T m a (middle x ℓ 0) < t ^ 2) * T m b (far x ℓ)) ≤ (𝔼 x, b x) * t * t :=
    calc _ = 𝔼 x, a x * T m (fun z => ind (T m a z < t ^ 2) * T m (T m b) z) x := Law.ex_congr _ fun x => by
          rw [Law.ex_const_mul, mean_two_steps fun z y => ind (T m a z < t ^ 2) * T m b y]
          simp only [T_const_mul]
      _ = 𝔼 z, T m a z * ind (T m a z < t ^ 2) * T m (T m b) z := by rw [mean_mul_T]; simp only [mul_assoc]
      _ ≤ 𝔼 z, t ^ 2 * T m (T m b) z := Law.ex_mono _ fun z => by grw [cut (sq_nonneg t)]
      _ = _ := by rw [Law.ex_const_mul, mean_T, mean_T]; ring
  have total := Law.ex_mono (unif _) fun x => Law.ex_mono (unif _) (cases x)
  simp only [Law.ex_add, Law.ex_div_const] at total
  simp only [← Law.ex_const_mul]
  grw [total, if_few, (div_le_iff₀ ht).2 if_many, h.rare]
  linarith

/-- Where `b` is uniform, most of the mass of `a` lies on points from nearly every neighbor of which the walk returns to `a`. -/
theorem most_return (hq : 4 ≤ card F) (uniform : ∀ x, ¬Bad x → UniformAt (δ ^ 3) m b x) : 3 / 4 * (𝔼 x, a x) ≤
    massOn a (fun x => δ ^ 4 ≤ a x ∧ T m (fun z => ind (T m a z < (δ ^ 5) ^ 2)) x ≤ 1 / 2 ^ 11) + massOn a Bad := by
  obtain ⟨c, third⟩ := exists_third_element hq
  have δ_pos := h.δ_pos
  let lost (z : Matrix ρ ι F) : ℝ := ind (T m a z < (δ ^ 5) ^ 2)
  let Returns (x : Matrix ρ ι F) : Prop := δ ^ 4 ≤ a x ∧ T m lost x ≤ 1 / 2 ^ 11
  let Small (x : Matrix ρ ι F) : Prop := T m b x < δ ∨ a x < δ ^ 4
  let Leaks (x : Matrix ρ ι F) : Prop := ¬Bad x ∧ δ ≤ T m b x ∧ 1 / 2 ^ 11 ≤ T m lost x
  have leaks : δ ^ 2 / 2 ^ 12 * massOn a Leaks ≤ 2 * δ ^ 5 * ς := by
    refine (mul_massOn_le h.a_nonneg (fun x => Law.ex_nonneg _ _ fun ℓ => ?_) fun x _ ⟨good, close, often⟩ => ?_).trans
      (h.two_hits_and_no_return third.2.symm (pow_pos δ_pos 5))
    · exact mul_nonneg (mul_nonneg (h.b_nonneg _) (h.b_nonneg _)) (ind_nonneg _)
    have independent := (abs_le.1 (mean_three_middles third.2.symm one_ne_zero third.1 (pow_pos δ_pos 3).le (uniform x good)
      (fun z => (abs_of_nonneg (h.b_nonneg z)).trans_le (h.b_le_one z)) fun z => abs_ind_le (T m a z < (δ ^ 5) ^ 2))).1
    have product : δ ^ 2 * (1 / 2 ^ 11) ≤ T m b x ^ 2 * T m (fun z => ind (T m a z < (δ ^ 5) ^ 2)) x := by gcongr
    have error : δ ^ 2 * δ ≤ δ ^ 2 * (1 / 2 ^ 12) := by gcongr; linarith only [h.δ_le]
    linarith only [independent, product, error]
  replace leaks : massOn a Leaks ≤ 2 ^ 13 * (δ ^ 3 * ς) := le_of_mul_le_mul_left (by linarith only [leaks]) (pow_pos δ_pos 2)
  have small : massOn a Small ≤ 2 * (δ ^ 3 * ς) := h.massOn_small_le
  have cover : massOn a (fun x => ¬Returns x) ≤ massOn a Bad + (massOn a Small + massOn a Leaks) := by
    refine (massOn_le_add h.a_nonneg fun x fails => ?_).trans (add_le_add le_rfl (massOn_le_add h.a_nonneg fun _ h => h))
    grind only
  have negligible : δ * (δ ^ 2 * ς) ≤ 1 / 2 ^ 20 * 𝔼 x, a x := by grw [h.frequent, h.δ_le]; exact h.mean_pos.le
  show _ ≤ massOn a Returns + _
  linarith only [leaks, small, cover, negligible, massOn_add_massOn_not a Returns, h.mean_pos]

end NearRareSet

end RareSets

end SearchToDecision
