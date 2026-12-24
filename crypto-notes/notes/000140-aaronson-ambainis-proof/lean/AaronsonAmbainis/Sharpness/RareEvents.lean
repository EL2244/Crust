import AaronsonAmbainis.Basics.Uniform
import AaronsonAmbainis.Compatibility.Influences
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Independence

/-!
# Polynomials in rare events have small influences

Remark 9.5 replaces each bit of the grid by a rare event, which depends on a block of coordinates. A factor `1 - ∑ y` in a
few such events is usually one, so the coordinates of their blocks have little influence.
-/

noncomputable section
namespace AaronsonAmbainis.Sharpness
open Finset Function

variable {Ω : ProductSpace} {f : Ω → ℝ} {J : Type} [DecidableEq J] {d r : ℕ} {β δ : ℝ}

/-! ## Scaling to norm one -/

/-- The function `f` divided by its norm. -/
def normalized (f : Ω → ℝ) (x : Ω) : ℂ := (f x / √(Ω.law.ex fun z => f z ^ 2) : ℝ)

theorem isUnitPolynomial_normalized (degree : DegreeAtMost d f) {x : Ω} (possible : x ∈ Ω.law.support) (nonzero : f x ≠ 0) :
    IsUnitPolynomial d (normalized f) where
  degree := degree.map (fun v => ((v / √(Ω.law.ex fun z => f z ^ 2) : ℝ) : ℂ)) fun _ _ => by rw [add_div, Complex.ofReal_add]
  norm := by
    simp only [normalized, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Law.ex_div_const,
      Real.sq_sqrt (Ω.law.ex_nonneg _ fun z => sq_nonneg (f z))]
    exact div_self fun zero => nonzero (by simpa using (Ω.law.ex_eq_zero_iff fun z => sq_nonneg (f z)).1 zero x possible)

/-- A coordinate has little influence on `f` if `f` is close to a function that ignores it. -/
theorem influence_normalized_le (i : Ω.Coord) (h : Ω → ℝ) (ignores : ∀ x v, h (update x i v) = h x) (hδ : 0 ≤ δ)
    (close : Ω.law.ex (fun x => (f x - h x) ^ 2) ≤ δ * Ω.law.ex fun x => f x ^ 2) : influence (normalized f) i ≤ δ := by
  have nonneg := Ω.law.ex_nonneg _ fun z => sq_nonneg (f z)
  calc influence (normalized f) i
      = EfronStein.influence Ω.marginal (fun x => f x / √(Ω.law.ex fun z => f z ^ 2)) i := by
        simp only [Compatibility.influence_eq_re_add_im, normalized, Complex.ofReal_re, Complex.ofReal_im]
        simp [EfronStein.influence, Law.variance]
    _ ≤ Ω.law.ex fun x => ((f x - h x) / √(Ω.law.ex fun z => f z ^ 2)) ^ 2 := by
        refine (Law.ex_mono _ fun x => ?_).trans (Law.ex_pi_update Ω.marginal i _).ge
        simp only [ignores, sub_div]
        exact Law.variance_le_ex_sub_sq _ _ _
    _ ≤ δ := by
        simp only [div_pow, Law.ex_div_const, Real.sq_sqrt nonneg]
        exact div_le_of_le_mul₀ nonneg hδ close

theorem influence_normalized_le_one (f : Ω → ℝ) (i : Ω.Coord) : influence (normalized f) i ≤ 1 :=
  influence_normalized_le i (fun _ => 0) (fun _ _ => rfl) zero_le_one (by simp)

/-! ## Rare events on disjoint blocks -/

/-- The coordinates are divided into blocks, and each block `c` has an event with the indicator `y c`. The indicators have
degree at most `r`, and the events have probability at most `β`. -/
structure RareEvents (Ω : ProductSpace) (J : Type) [DecidableEq J] (r : ℕ) (β : ℝ) where
  block : Ω.Coord → J
  y : J → Ω → ℝ
  zero_or_one : ∀ c x, y c x = 0 ∨ y c x = 1
  depends : ∀ c, DependsOn (y c) {i | block i = c}
  degree : ∀ c, DegreeAtMost r (y c)
  rare : ∀ c, Ω.law.ex (y c) ≤ β
  /-- Any set of the events can be the set of those that happen. -/
  possible : ∀ T : Finset J, ∃ x ∈ Ω.law.support, ∀ c, y c x = if c ∈ T then 1 else 0

open ProductSpace (uniform) in
/-- For uniform strings, take the event that all `r` coordinates of a block are a fixed letter. -/
theorem exists_rareEvents (Y : Type) [Fintype Y] [DecidableEq Y] [Nontrivial Y] (J : Type) [Fintype J] [DecidableEq J]
    (hr : 0 < r) : ∃ n, Nonempty (RareEvents (uniform (Fin n) Y) J r (1 / 2 ^ r)) := by
  obtain ⟨other, zero, different⟩ := exists_pair_ne Y
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (J × Fin r ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let S (c : J) : Finset (Fin n) := univ.image fun k => e (c, k)
  have size (c) : #(S c) = r := (card_image_of_injective _ fun k l same => by simpa using same).trans (by simp)
  have mem (c i) (h : i ∈ S c) : (e.symm i).1 = c := by
    obtain ⟨k, -, rfl⟩ := mem_image.1 h
    simp
  have depends (c) : DependsOn (fun x : Fin n → Y => if ∀ i ∈ S c, x i = zero then (1 : ℝ) else 0) (S c) :=
    fun x z agree => if_congr (forall₂_congr fun i hi => by rw [agree i hi]) rfl rfl
  refine ⟨n, ⟨{
    block := fun i => (e.symm i).1
    y := fun c x => if ∀ i ∈ S c, x i = zero then 1 else 0
    zero_or_one := fun c x => by split_ifs <;> simp
    depends := fun c => (depends c).mono (mem c)
    degree := fun c => .reads (S c) (size c).le (depends c)
    rare := fun c => ?_
    possible := fun T => ⟨fun i => if (e.symm i).1 ∈ T then zero else other, ?_, fun c => if_congr ?_ rfl rfl⟩ }⟩⟩
  · have two : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.one_lt_card (α := Y)
    rw [← Law.pr_eq, ProductSpace.law, Law.pr_pi_forall_mem (fun _ => unif Y) (S c) fun _ v => v = zero]
    simp only [pr_unif_eq, prod_const, size, div_pow, one_pow]
    gcongr
  · rw [law_uniform]
    exact mem_support_unif _
  · refine ⟨fun all => by_contra fun absent => ?_, fun present i hi => by simp [mem c i hi, present]⟩
    simpa [absent, different] using all (e (c, ⟨0, hr⟩)) (mem_image_of_mem _ (mem_univ _))

namespace RareEvents
variable (B : RareEvents Ω J r β)

include B in
theorem nonneg (c : J) : 0 ≤ β :=
  (Ω.law.ex_nonneg _ fun x => by rcases B.zero_or_one c x with h | h <;> simp [h]).trans (B.rare c)

/-- `f` is a function of the events `c` that satisfy `P`. -/
def Determine (P : J → Prop) (f : Ω → ℝ) : Prop := ∀ x z, (∀ c, P c → B.y c x = B.y c z) → f x = f z

variable {B} in
theorem Determine.indep {P : J → Prop} {g : Ω → ℝ} (hf : B.Determine P f) (hg : B.Determine (¬P ·) g) : Ω.law.Indep f g :=
  Law.indep_pi_of_disjoint _ (fun i => P (B.block i))
    (fun x z agree => hf x z fun c hc => B.depends c fun i (hi : _ = c) => agree i (hi ▸ hc))
    fun x z agree => hg x z fun c hc => B.depends c fun i (hi : _ = c) => agree i (hi ▸ hc)

theorem y_update {c : J} {i : Ω.Coord} (other : c ≠ B.block i) (x : Ω) (v : Ω.Value i) : B.y c (update x i v) = B.y c x :=
  B.depends c fun j (hj : _ = c) => update_of_ne (by rintro rfl; exact other hj.symm) _ _

/-- If the block of a coordinate occurs only in a factor `1 - ∑ y` with few terms, its influence is at most `4 β`. -/
theorem influence_le (i : Ω.Coord) (T : Finset J) (few : #T * β ≤ 1 / 2) (rest : Ω → ℝ)
    (apart : B.Determine (· ∉ insert (B.block i) T) rest) (factors : ∀ x, f x = (1 - ∑ c ∈ T, B.y c x) * rest x) :
    influence (normalized f) i ≤ 4 * β := by
  have hβ := B.nonneg (B.block i)
  have hrest := Ω.law.ex_nonneg _ fun x => sq_nonneg (rest x)
  have own : B.Determine (· ∈ insert (B.block i) T) (B.y (B.block i)) := fun _ _ same => same _ (mem_insert_self _ _)
  have factor : B.Determine (· ∈ insert (B.block i) T) fun x => 1 - ∑ c ∈ T, B.y c x := fun _ _ same =>
    congrArg (1 - ·) (sum_congr rfl fun c hc => same c (mem_insert_of_mem hc))
  have large : (1 / 2) ^ 2 ≤ Ω.law.ex fun x => (1 - ∑ c ∈ T, B.y c x) ^ 2 := by
    refine (pow_le_pow_left₀ (by norm_num) ?_ 2).trans (Law.ex_sq_le _ _)
    have := sum_le_sum fun c (_ : c ∈ T) => B.rare c
    rw [sum_const, nsmul_eq_mul] at this
    rw [Law.ex_sub, Law.ex_const, Law.ex_sum]
    linarith
  -- Compare `f` with the function in which the event of this block is left out.
  refine influence_normalized_le i (fun x => (1 - ∑ c ∈ T.erase (B.block i), B.y c x) * rest x) (fun x v => ?_)
    (by positivity) ?_
  · rw [sum_congr rfl fun c hc => B.y_update (ne_of_mem_erase hc) x v,
      apart (update x i v) x fun c hc => B.y_update (fun same => hc (by simp [same])) x v]
  calc _ ≤ Ω.law.ex fun x => B.y (B.block i) x * rest x ^ 2 := Law.ex_mono _ fun x => by
        rw [factors, ← sub_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        by_cases mem : B.block i ∈ T <;> rcases B.zero_or_one (B.block i) x with h | h <;>
          simp [mem, h, sum_erase_eq_sub, erase_eq_of_notMem]
    _ = Ω.law.ex (B.y (B.block i)) * Ω.law.ex fun x => rest x ^ 2 := (own.indep apart).ex_mul id (· ^ 2)
    _ ≤ β * Ω.law.ex fun x => rest x ^ 2 := mul_le_mul_of_nonneg_right (B.rare _) hrest
    _ = 4 * β * ((1 / 2) ^ 2 * Ω.law.ex fun x => rest x ^ 2) := by ring
    _ ≤ 4 * β * (Ω.law.ex (fun x => (1 - ∑ c ∈ T, B.y c x) ^ 2) * Ω.law.ex fun x => rest x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right large hrest) (by positivity)
    _ = 4 * β * Ω.law.ex fun x => f x ^ 2 := by
        rw [← (factor.indep apart).ex_mul (· ^ 2) (· ^ 2)]
        simp only [factors, mul_pow]

end RareEvents
end AaronsonAmbainis.Sharpness
