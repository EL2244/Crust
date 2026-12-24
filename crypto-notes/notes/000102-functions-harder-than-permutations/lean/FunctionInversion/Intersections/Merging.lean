import FunctionInversion.Intersections.Configurations
import FunctionInversion.Intersections.Collisions

/-!
# Segments of small overlap do not merge when they read the same value

This is Step 2 of Lemma 7.3. Plant one uniform value `y` in two segments, at a point `x` of the first and a point `x'`
of the second, and count the points that they then share. Unless one of them reads the point planted in the other, this
is what a collision `g x = g x'` would do. A random function has such collisions, so the count is limited by the
overlap.

The planted points are named here by themselves and not by their positions, and the terms with `a = b` need no separate
case.
-/

noncomputable section
namespace FunctionInversion
open Finset Function

variable [Parameters] [Setting]

/-- The value at each queried point may be drawn again. -/
theorem Adaptive.ex_sum_update {S : (U → Y) → Finset U} (h : Adaptive S) (φ : U → (U → Y) → ℝ) :
    𝐄 g : U → Y, 𝐄 y : Y, ∑ x ∈ S g, φ x (update g x y) = 𝐄 g : U → Y, ∑ x ∈ S g, φ x g := by
  simp only [← sum_ind_mul (S _), Law.ex_sum]
  refine sum_congr rfl fun x _ => ?_
  simpa only [h.mem_update] using ex_update x fun g => 𝟙[x ∈ S g] * φ x g

variable (ρ : Assignment U Y) {m : ℕ} (e : Fin (m + 1) → Location) (a b : Fin (m + 1))

/-! ## Small overlap -/

/-- The indicator that the transcript of `e a` has a small overlap. -/
def χ (g : U → Y) : ℝ := 𝟙[overlap ρ e a g ≤ β]

theorem χ_determined : DeterminedBy (σ ρ (e a)) (χ ρ e a) :=
  ((σ_adaptive ρ (e a)).given_determined _).comp fun o => 𝟙[o ≤ β]

/-- The number of points that two transcripts share, counted only if the first has a small overlap. -/
def sharedIfSmall (g : U → Y) : ℝ := χ ρ e a g * #(σ ρ (e a) g ∩ σ ρ (e b) g)

theorem card_σ_inter (e : Location) (g : U → Y) (V : Finset U) : (#(σ ρ e g ∩ V) : ℝ) ≤ t :=
  Nat.cast_le.2 ((card_le_card inter_subset_left).trans (card_σ ρ e g))

theorem sharedIfSmall_nonneg (g : U → Y) : 0 ≤ sharedIfSmall ρ e a b g := mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)

theorem sharedIfSmall_le (g : U → Y) : sharedIfSmall ρ e a b g ≤ t := ind_mul_le t_pos.le fun _ => card_σ_inter ρ _ g _

/-- The other segments contribute at most `β` by the definition of the overlap, and so does `b = a`. -/
theorem ex_sharedIfSmall (many : m₀ ≤ m) : 𝐄 b : Fin (m + 1), 𝐄 g : U → Y, sharedIfSmall ρ e a b g ≤ 2 * β := by
  have many : (m₀ : ℝ) ≤ m := Nat.cast_le.2 many
  have others : (∑ b ∈ univ.erase a, 𝐄 g : U → Y, sharedIfSmall ρ e a b g) / m ≤ β :=
    calc _ = 𝐄 g : U → Y, χ ρ e a g * overlap ρ e a g := by
          simp only [overlap, (σ_adaptive ρ (e a)).ex_mul_given (χ_determined ρ e a), ← mul_div_assoc, mul_sum,
            Law.ex_div_const, Law.ex_sum, sharedIfSmall]
      _ ≤ β := Law.ex_le_const _ fun g => ind_mul_le β_pos.le id
  have self : 𝐄 g : U → Y, sharedIfSmall ρ e a a g ≤ β * m :=
    calc _ ≤ (t : ℝ) := Law.ex_le_const _ (sharedIfSmall_le ρ e a a)
      _ ≤ (P : ℝ) ^ 7 * t := le_mul_of_one_le_left t_pos.le (one_le_pow₀ one_le_P)
      _ = β * m₀ := (div_mul_cancel₀ _ m₀_pos.ne').symm
      _ ≤ β * m := mul_le_mul_of_nonneg_left many β_pos.le
  rw [div_le_iff₀ (m₀_pos.trans_le many)] at others
  rw [ex_unif, ← add_sum_erase _ _ (mem_univ a), Fintype.card_fin, Nat.cast_succ, div_le_iff₀ (by positivity)]
  linarith only [others, self, β_pos]

/-! ## Planting a value in two segments -/

/-- The points that two transcripts share, counted only if `p` is a collision between them. -/
def sharedIfCollide (p : U × U) (g : U → Y) : ℝ :=
  𝟙[p ∈ collisions (σ ρ (e a) g) (σ ρ (e b) g) g] * sharedIfSmall ρ e a b g

section
variable {ρ e a b} {g : U → Y} {x x' : U} {y : Y}

/-- Case (ii): the first segment reads the point planted in the second. By Fact 4.1, the two segments then meet even if
only the first value is planted. -/
theorem one_le_sharedIfSmall (hx : x ∈ σ ρ (e a) g) (hx' : x' ∈ σ ρ (e b) g) (reads : x' ∈ σ ρ (e a) (update g x y))
    (small : overlap ρ e a (update g x y) ≤ β) : 1 ≤ sharedIfSmall ρ e a b (update g x y) := by
  have planted := ((σ_adaptive ρ (e a)).mem_update g x y).2 hx
  have meets : Meets (σ ρ (e b) (update g x y)) (σ ρ (e a) (update g x y)) :=
    ((σ_adaptive ρ (e b)).meets_iff fun z hz => update_of_ne (ne_of_mem_of_not_mem planted hz).symm _ _).2
      (not_disjoint_iff.2 ⟨x', hx', reads⟩)
  rw [sharedIfSmall, χ, ind_pos small, one_mul]
  exact Nat.one_le_cast.2 (not_disjoint_iff_nonempty_inter.1 (meets_comm.1 meets)).card_pos

/-- Case (iii): neither segment reads the point planted in the other. Then both values can be planted in the same
function, which has a collision. -/
theorem sharedIfCollide_planted (hx : x ∈ σ ρ (e a) g) (hx' : x' ∈ σ ρ (e b) g)
    (misses : x' ∉ σ ρ (e a) (update g x y)) (misses' : x ∉ σ ρ (e b) (update g x' y)) :
    sharedIfCollide ρ e a b (x, x') (update (update g x y) x' y) =
      χ ρ e a (update g x y) * #(σ ρ (e a) (update g x y) ∩ σ ρ (e b) (update g x' y)) := by
  rw [← (σ_adaptive ρ _).mem_update g _ y] at hx hx'
  have ne : x ≠ x' := ne_of_mem_of_not_mem hx misses
  have second : σ ρ (e b) (update (update g x y) x' y) = σ ρ (e b) (update g x' y) := by
    rw [update_comm ne, (σ_adaptive ρ _).on_update misses']
  rw [sharedIfCollide, sharedIfSmall, second, (σ_adaptive ρ _).on_update misses, (χ_determined ρ e a).on_update misses,
    ind_pos (by simp [collisions, hx, hx', misses, misses', ne]), one_mul]

/-- The points that two segments share after the planting are accounted for by one of the cases. -/
theorem planted_le_cases (hx : x ∈ σ ρ (e a) g) (hx' : x' ∈ σ ρ (e b) g) :
    χ ρ e a (update g x y) * χ ρ e b (update g x' y) * #(σ ρ (e a) (update g x y) ∩ σ ρ (e b) (update g x' y)) ≤
      t * sharedIfSmall ρ e a b (update g x y) + t * sharedIfSmall ρ e b a (update g x' y) +
        sharedIfCollide ρ e a b (x, x') (update (update g x y) x' y) := by
  have h₁ := mul_nonneg t_pos.le (sharedIfSmall_nonneg ρ e a b (update g x y))
  have h₂ := mul_nonneg t_pos.le (sharedIfSmall_nonneg ρ e b a (update g x' y))
  have h₃ : 0 ≤ sharedIfCollide ρ e a b (x, x') (update (update g x y) x' y) :=
    mul_nonneg (ind_nonneg _) (sharedIfSmall_nonneg ..)
  have short := card_σ_inter ρ (e a) (update g x y) (σ ρ (e b) (update g x' y))
  rw [mul_assoc]
  refine ind_mul_le (by linarith) fun small => ind_mul_le (by linarith) fun small' => ?_
  by_cases reads : x' ∈ σ ρ (e a) (update g x y)
  · linarith [le_mul_of_one_le_right t_pos.le (one_le_sharedIfSmall hx hx' reads small)]
  by_cases reads' : x ∈ σ ρ (e b) (update g x' y)
  · linarith [le_mul_of_one_le_right t_pos.le (one_le_sharedIfSmall hx' hx reads' small')]
  rw [sharedIfCollide_planted hx hx' reads reads', χ, ind_pos small]
  linarith

end

/-- **The contribution of case (iii).** Planting is conditioning on a collision, and there is rarely more than one. -/
theorem ex_sharedIfCollide :
    𝐄 g : U → Y, 𝐄 y : Y, ∑ p : U × U, sharedIfCollide ρ e a b p (update (update g p.1 y) p.2 y) ≤
      n * (𝐄 g : U → Y, sharedIfSmall ρ e a b g + ((2 * t : ℝ) ^ 2 / n) ^ 2 * (t * t * t)) := by
  have plant (p : U × U) : 𝐄 g : U → Y, 𝐄 y : Y, sharedIfCollide ρ e a b p (update (update g p.1 y) p.2 y) =
      n * 𝐄 g : U → Y, sharedIfCollide ρ e a b p g := by
    by_cases same : p.1 = p.2
    · have never (A B : Finset U) (g : U → Y) : p ∉ collisions A B g := by simp +contextual [collisions, same]
      simp [sharedIfCollide, never]
    · rw [plant_eq_collide same, card_Y]
      refine congrArg _ (Law.ex_congr _ fun g => ?_)
      by_cases equal : g p.1 = g p.2 <;> simp [sharedIfCollide, collisions, equal]
  have once (g : U → Y) : ∑ p : U × U, sharedIfCollide ρ e a b p g ≤
      sharedIfSmall ρ e a b g + 𝟙[1 < #(collisions (σ ρ (e a) g) (σ ρ (e b) g) g)] * (t * t * t) := by
    have nonneg := sharedIfSmall_nonneg ρ e a b g
    simp only [sharedIfCollide, ← sum_mul, sum_ind_mem]
    by_cases several : 1 < #(collisions (σ ρ (e a) g) (σ ρ (e b) g) g)
    · rw [ind_pos several, one_mul]
      refine le_add_of_nonneg_of_le nonneg (mul_le_mul ?_ (sharedIfSmall_le ..) nonneg (mul_self_nonneg _))
      exact_mod_cast (card_collisions _ _ g).trans (Nat.mul_le_mul (card_σ ρ (e a) g) (card_σ ρ (e b) g))
    · rw [ind_neg several, zero_mul, add_zero]
      exact mul_le_of_le_one_left nonneg (by exact_mod_cast not_lt.1 several)
  simp only [Law.ex_sum, plant, ← mul_sum]
  rw [← Law.ex_sum]
  refine mul_le_mul_of_nonneg_left ((Law.ex_mono _ once).trans ?_) n_pos.le
  rw [Law.ex_add, Law.ex_mul_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Tree.pr_two_collisions _ _ t) (by positivity))

/-! ## The second moment -/

/-- The number of points of the transcript at which planting `y` makes the segment visit `z`, with a small overlap. Its
mean over `a` is the paper's `X(z)`. -/
def visits (g : U → Y) (y : Y) (z : U) : ℝ :=
  ∑ x ∈ σ ρ (e a) g, χ ρ e a (update g x y) * 𝟙[z ∈ σ ρ (e a) (update g x y)]

theorem sum_visits_mul_le (g : U → Y) (y : Y) :
    ∑ z, visits ρ e a g y z * visits ρ e b g y z ≤
      t * ∑ x ∈ σ ρ (e a) g, t * sharedIfSmall ρ e a b (update g x y) +
      t * ∑ x' ∈ σ ρ (e b) g, t * sharedIfSmall ρ e b a (update g x' y) +
      ∑ p : U × U, sharedIfCollide ρ e a b p (update (update g p.1 y) p.2 y) := by
  have repeated (a b : Fin (m + 1)) := sum_le_mul (Nat.cast_le.2 (card_σ ρ (e b) g))
    (sum_nonneg (s := σ ρ (e a) g) fun x _ => mul_nonneg t_pos.le (sharedIfSmall_nonneg ρ e a b (update g x y)))
    fun _ _ => le_rfl
  have expand : ∑ z, visits ρ e a g y z * visits ρ e b g y z = ∑ x ∈ σ ρ (e a) g, ∑ x' ∈ σ ρ (e b) g,
      χ ρ e a (update g x y) * χ ρ e b (update g x' y) * #(σ ρ (e a) (update g x y) ∩ σ ρ (e b) (update g x' y)) := by
    simp only [visits, sum_mul_sum, sum_comm (s := univ)]
    simp only [← sum_ind_mem, mem_inter, ind_and, mul_sum, mul_mul_mul_comm]
  refine expand.trans_le ((sum_le_sum fun x hx => sum_le_sum fun x' hx' => planted_le_cases hx hx').trans ?_)
  simp only [sum_add_distrib]
  refine add_le_add (add_le_add (sum_comm.trans_le (repeated a b)) (repeated b a)) ?_
  rw [← sum_product']
  exact sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (ind_nonneg _) (sharedIfSmall_nonneg ..)

/-- The contribution of one pair of segments. -/
theorem ex_sum_visits_mul : 𝐄 g : U → Y, 𝐄 y : Y, ∑ z, visits ρ e a g y z * visits ρ e b g y z ≤
    (t ^ 3 + n) * 𝐄 g : U → Y, sharedIfSmall ρ e a b g + t ^ 3 * 𝐄 g : U → Y, sharedIfSmall ρ e b a g +
      n * ((2 * t : ℝ) ^ 2 / n) ^ 2 * t ^ 3 := by
  have meeting (a b : Fin (m + 1)) :
      𝐄 g : U → Y, 𝐄 y : Y, t * ∑ x ∈ σ ρ (e a) g, t * sharedIfSmall ρ e a b (update g x y) ≤
        t * (t * (t * 𝐄 g : U → Y, sharedIfSmall ρ e a b g)) := by
    simp only [Law.ex_const_mul, (σ_adaptive ρ (e a)).ex_sum_update fun _ g => t * sharedIfSmall ρ e a b g]
    refine mul_le_mul_of_nonneg_left ?_ t_pos.le
    simp only [← Law.ex_const_mul]
    exact Law.ex_mono _ fun g => sum_le_mul (Nat.cast_le.2 (card_σ ρ _ g))
      (mul_nonneg t_pos.le (sharedIfSmall_nonneg ..)) fun _ _ => le_rfl
  refine (Law.ex_mono _ fun g => Law.ex_mono _ (sum_visits_mul_le ρ e a b g)).trans ?_
  simp only [Law.ex_add]
  linarith only [meeting a b, meeting b a, ex_sharedIfCollide ρ e a b]

private theorem moment_arithmetic :
    (2 * t ^ 3 + n) * (2 * β) + n * ((2 * t : ℝ) ^ 2 / n) ^ 2 * t ^ 3 ≤ 9 * ((P : ℝ) ^ 9 * t * L) := by
  have negligible {c : ℝ} {j : ℕ} (hc : c ≤ 10 ^ 6) (hj : j < 20) : c * (t : ℝ) ^ j ≤ n := by
    refine le_trans ?_ n_large
    rw [cast_t, cast_L, ← pow_mul, ← pow_mul]
    exact mul_pow_le_pow hc (by omega)
  have main : n * β ≤ 2 * ((P : ℝ) ^ 9 * t * L) :=
    (mul_le_mul_of_nonneg_right le_m₀ β_pos.le).trans_eq (by rw [β]; field_simp)
  have twice : n * ((2 * t : ℝ) ^ 2 / n) ^ 2 * t ^ 3 ≤ 1 :=
    calc _ = 16 * (t : ℝ) ^ 7 / n := by field_simp; ring
      _ ≤ 1 := (div_le_one n_pos).2 (negligible (by norm_num) (by norm_num))
  have one : 1 ≤ (P : ℝ) ^ 9 * t * L := by rw [cast_t, cast_L, ← pow_add, ← pow_add]; exact one_le_pow₀ one_le_P
  linarith only [main, twice, one,
    mul_le_mul_of_nonneg_right (negligible (c := 2) (j := 3) (by norm_num) (by norm_num)) β_pos.le]

/-- **Step 2 of Lemma 7.3**, the bound on the paper's `G`. -/
theorem visits_second_moment (many : m₀ ≤ m) :
    𝐄 g : U → Y, 𝐄 y : Y, ∑ z, (𝐄 a : Fin (m + 1), visits ρ e a g y z) ^ 2 ≤ 9 * ((P : ℝ) ^ 9 * t * L) := by
  have small := Law.ex_le_const (unif (Fin (m + 1))) fun a => ex_sharedIfSmall ρ e a many
  calc
    _ = 𝐄 g : U → Y, 𝐄 y : Y, 𝐄 a : Fin (m + 1), 𝐄 b : Fin (m + 1), ∑ z, visits ρ e a g y z * visits ρ e b g y z := by
        refine Law.ex_congr _ fun g => Law.ex_congr _ fun y => ?_
        simp only [Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const, sq]
    _ = 𝐄 a : Fin (m + 1), 𝐄 b : Fin (m + 1), 𝐄 g : U → Y, 𝐄 y : Y, ∑ z, visits ρ e a g y z * visits ρ e b g y z := by
        simp only [(unif Y).ex_comm (unif (Fin (m + 1))), (unif (U → Y)).ex_comm (unif (Fin (m + 1)))]
    _ ≤ _ := Law.ex_mono _ fun a => Law.ex_mono _ (ex_sum_visits_mul ρ e a)
    _ = (2 * t ^ 3 + n) * (𝐄 a : Fin (m + 1), 𝐄 b : Fin (m + 1), 𝐄 g : U → Y, sharedIfSmall ρ e a b g) +
          n * ((2 * t : ℝ) ^ 2 / n) ^ 2 * t ^ 3 := by
        simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]
        rw [Law.ex_comm _ _ fun a b => 𝐄 g : U → Y, sharedIfSmall ρ e b a g]
        ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left small (by positivity)) le_rfl).trans moment_arithmetic

end FunctionInversion
