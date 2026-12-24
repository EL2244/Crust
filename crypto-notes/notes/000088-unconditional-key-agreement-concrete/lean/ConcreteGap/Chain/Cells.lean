import ConcreteGap.Extraction.Defs
import Shared.Probability.Basic

/-!
# Cells of a partition of the public strings

What one half of the circuit knows about the public string `t` is the cell of `t` in some partition. We describe the
cell by the set `D t` of changes `d` for which `t + d` lies in it, so that cells at different places can be compared.
-/

noncomputable section
namespace ConcreteGap.Chain
open Complexity Finset Classical

variable {T : Type} [Fintype T]

/-- The sets `t + D t` form a partition. -/
structure IsPartition (D : (T → F2) → Finset (T → F2)) : Prop where
  zero_mem : ∀ t, 0 ∈ D t
  shift : ∀ t, ∀ e ∈ D t, ∀ d, d ∈ D (t + e) ↔ e + d ∈ D t

namespace IsPartition
variable {D : (T → F2) → Finset (T → F2)} (h : IsPartition D)
include h

omit [Fintype T] in
theorem card_pos (t : T → F2) : (0 : ℝ) < #(D t) := by exact_mod_cast Finset.card_pos.2 ⟨0, h.zero_mem t⟩

omit [Fintype T] in
/-- A count over a cell is the same from whichever of its points it is made. -/
theorem card_filter {t e : T → F2} (he : e ∈ D t) (P : (T → F2) → Prop) [DecidablePred P] :
    #{d ∈ D (t + e) | P (t + e + d)} = #{d ∈ D t | P (t + d)} := by
  refine card_bij (fun d _ => e + d) (fun d hd => ?_) (fun _ _ _ _ => add_left_cancel) fun d hd => ?_
  · rwa [mem_filter, h.shift t e he, add_assoc, ← mem_filter (p := fun d => P (t + d))] at hd
  · have back : e + (e + d) = d := by rw [← add_assoc, ZModModule.add_self, zero_add]
    refine ⟨e + d, ?_, back⟩
    rwa [mem_filter, h.shift t e he, add_assoc, back, ← mem_filter (p := fun d => P (t + d))]

omit [Fintype T] in
theorem card_eq {t e : T → F2} (he : e ∈ D t) : #(D (t + e)) = #(D t) := by
  simpa using h.card_filter he fun _ => True

omit [Fintype T] in
theorem mem_add {t d : T → F2} (hd : d ∈ D t) : d ∈ D (t + d) := by
  rw [h.shift t d hd, ZModModule.add_self]; exact h.zero_mem t

/-- Summing over the cell of every point counts each point as often as its cell has elements. -/
theorem sum_sum (f : (T → F2) → ℝ) : ∑ t, ∑ d ∈ D t, f (t + d) = ∑ t, #(D t) * f t := by
  have back (t d : T → F2) : t + d + d = t := by rw [add_assoc, ZModModule.add_self, add_zero]
  have same (t d : T → F2) : d ∈ D (t + d) ↔ d ∈ D t := ⟨fun hd => back t d ▸ h.mem_add hd, h.mem_add⟩
  calc ∑ t, ∑ d ∈ D t, f (t + d)
      = ∑ d, ∑ t, if d ∈ D (t + d) then f (t + d) else 0 := by rw [sum_comm (s := univ) (t := univ)]; simp [same]
    _ = ∑ d, ∑ t, if d ∈ D t then f t else 0 :=
      sum_congr rfl fun d _ => Equiv.sum_comp (Equiv.addRight d) fun t => if d ∈ D t then f t else 0
    _ = ∑ t, #(D t) * f t := by rw [sum_comm]; simp

/-- A uniform point of the cell of a uniform point is uniform. -/
theorem ex_ex_cell (f : (T → F2) → ℝ) :
    ((unif _).ex fun t => (unifOn ((D t).image (t + ·)) (.image ⟨0, h.zero_mem t⟩ _)).ex f) = (unif _).ex f := by
  rw [ex_unif, ex_unif]
  congr 1
  refine .trans (sum_congr rfl fun t _ => ?_) ((h.sum_sum fun t => f t / #(D t)).trans
    (sum_congr rfl fun t _ => mul_div_cancel₀ _ (h.card_pos t).ne'))
  rw [ex_unifOn, sum_image fun _ _ _ _ => add_left_cancel, card_image_of_injective _ (add_right_injective t), sum_div]
  exact sum_congr rfl fun d hd => by rw [h.card_eq hd]

/-- An event is rare if it is rare in every cell that it meets. -/
theorem pr_le {E : (T → F2) → Prop} [DecidablePred E] {c : ℝ} (c0 : 0 ≤ c)
    (rare : ∀ t, E t → #{d ∈ D t | E (t + d)} ≤ c * #(D t)) : (unif (T → F2)).pr E ≤ c := by
  rw [Law.pr_eq, ← h.ex_ex_cell]
  refine Law.ex_le_const _ fun t => ?_
  rw [ex_unifOn, sum_image fun _ _ _ _ => add_left_cancel, card_image_of_injective _ (add_right_injective t),
    div_le_iff₀ (h.card_pos t), sum_boole]
  rcases {d ∈ D t | E (t + d)}.eq_empty_or_nonempty with empty | ⟨d, mem⟩
  · rw [empty, card_empty, Nat.cast_zero]
    exact mul_nonneg c0 (h.card_pos t).le
  · rw [mem_filter] at mem
    rw [← h.card_filter mem.1, ← h.card_eq mem.1]
    exact rare _ mem.2

omit [Fintype T] in
/-- Telling a further function of `t` refines the partition. -/
theorem refine (gift : (T → F2) → ℕ) : IsPartition fun t => {d ∈ D t | gift (t + d) = gift t} where
  zero_mem t := by simp [h.zero_mem t]
  shift t e he d := by
    obtain ⟨he, same⟩ := mem_filter.1 he
    rw [mem_filter, mem_filter, h.shift t e he, same, add_assoc]

/-- A gift with at most `G` values rarely shrinks a cell by much more than the factor `G`. -/
theorem pr_shrinks_le {gift : (T → F2) → ℕ} {G : ℝ} (short : ∀ t, (gift t + 1 : ℝ) ≤ G) {x : ℝ} (hx : 0 < x) :
    (unif (T → F2)).pr (fun t => x * #{d ∈ D t | gift (t + d) = gift t} ≤ #(D t)) ≤ G / x := by
  let size (t : T → F2) : ℝ := #{d ∈ D t | gift (t + d) = gift t}
  have pos (t) : 0 < size t := (h.refine gift).card_pos t
  -- The reciprocals of the sizes add up to the number of small cells in a large one.
  have count (t) : ∑ d ∈ D t, (size (t + d))⁻¹ ≤ G := by
    obtain ⟨top, -, largest⟩ := exists_max_image univ gift ⟨t, mem_univ t⟩
    rw [← sum_fiberwise_of_maps_to (g := fun d => gift (t + d)) (t := range (gift top + 1))
      fun d _ => mem_range.2 (Nat.lt_succ_of_le (largest _ (mem_univ _)))]
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun v _ => ?_).trans (by simpa using short top)
    rw [sum_congr rfl (g := fun _ => (#{d ∈ D t | gift (t + d) = v} : ℝ)⁻¹) fun d hd => by
      obtain ⟨inside, value⟩ := mem_filter.1 hd
      simp only [size, value, h.card_filter inside fun t' => gift t' = v], sum_const, nsmul_eq_mul]
    exact mul_inv_le_one
  refine (Law.pr_mono _ fun t ht => (le_div_iff₀ (pos t)).2 ht).trans
    ((Law.pr_ge_le _ (fun t => div_nonneg (Nat.cast_nonneg _) (pos t).le) hx).trans
      (div_le_div_of_nonneg_right ?_ hx.le))
  calc (unif (T → F2)).ex (fun t => #(D t) / size t)
      = (unif (T → F2)).ex fun t => ∑ d ∈ D t, (size (t + d))⁻¹ := by
        rw [ex_unif, ex_unif, h.sum_sum fun t => (size t)⁻¹]; simp only [div_eq_mul_inv]
    _ ≤ G := Law.ex_le_const _ count

end IsPartition

/-- If a short label determines the cell, few strings lie in small cells. -/
theorem pr_small_le {D : (T → F2) → Finset (T → F2)} {L : Type} (label : (T → F2) → L) (labels : Finset L)
    (mem : ∀ t, label t ∈ labels) (determines : ∀ t d, label (t + d) = label t → d ∈ D t) (M : ℕ) :
    (unif (T → F2)).pr (fun t => #(D t) < M) ≤ M * #labels / 2 ^ Fintype.card T := by
  have count : #{t | #(D t) < M} ≤ M * #labels := by
    refine card_le_mul_card_image_of_maps_to (f := label) (fun t _ => mem t) M fun l _ => ?_
    rcases {t ∈ ({t | #(D t) < M} : Finset (T → F2)) | label t = l}.eq_empty_or_nonempty with empty | ⟨t, ht⟩
    · rw [empty]
      exact Nat.zero_le _
    rw [mem_filter, mem_filter] at ht
    refine (card_le_card_of_injOn (· - t) (fun t' ht' => determines t _ ?_) sub_left_injective.injOn).trans ht.1.2.le
    rw [add_sub_cancel, (mem_filter.1 ht').2, ht.2]
  rw [pr_unif, Fintype.card_fun, ZMod.card]
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)

/-! ## Densities -/

variable {S : Type} [Fintype S] [DecidableEq S]

/-- How many times likelier `F` is to have the value `y` in the cell `t + D` than a uniform element of `S` would be. -/
def density (D : Finset (T → F2)) (F : (T → F2) → S) (t : T → F2) (y : S) : ℝ :=
  Fintype.card S * #{d ∈ D | F (t + d) = y} / #D

omit [Fintype T] in
theorem density_nonneg (D : Finset (T → F2)) (F : (T → F2) → S) (t y) : 0 ≤ density D F t y := by
  unfold density; positivity

/-- Against anything that is constant on the cells, the event that `F` has the value `y` can be replaced by its density.
The function `F` may itself be chosen by the cell. -/
theorem IsPartition.ex_density_mul {D : (T → F2) → Finset (T → F2)} (h : IsPartition D)
    {F : (T → F2) → (T → F2) → S} {G : (T → F2) → ℝ} (hF : ∀ t, ∀ d ∈ D t, F (t + d) = F t)
    (hG : ∀ t, ∀ d ∈ D t, G (t + d) = G t) (y : S) :
    (unif (T → F2)).ex (fun t => density (D t) (F t) t y * G t) =
      Fintype.card S * (unif (T → F2)).ex fun t => if F t t = y then G t else 0 := by
  let f (t : T → F2) : ℝ := Fintype.card S * (if F t t = y then G t else 0) / #(D t)
  rw [← Law.ex_const_mul, ex_unif, ex_unif]
  congr 1
  calc ∑ t, density (D t) (F t) t y * G t = ∑ t, ∑ d ∈ D t, f (t + d) := sum_congr rfl fun t _ => by
        rw [sum_congr rfl (g := fun d => if F t (t + d) = y then Fintype.card S * G t / #(D t) else 0) fun d hd => by
          simp only [f, hF t d hd, hG t d hd, h.card_eq hd]; split_ifs <;> simp,
          ← sum_filter, sum_const, nsmul_eq_mul, density]
        ring
    _ = _ := (h.sum_sum f).trans (sum_congr rfl fun t _ => mul_div_cancel₀ _ (h.card_pos t).ne')

variable [Nonempty S] {D : Finset (T → F2)}

omit [Fintype T] in
theorem ex_density (hD : D.Nonempty) (F : (T → F2) → S) (t : T → F2) : (unif S).ex (density D F t) = 1 := by
  have fibers : ∑ y, (#{d ∈ D | F (t + d) = y} : ℝ) = #D := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun d => F (t + d)) (t := univ) fun _ _ => mem_univ _).symm
  have : (#D : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  have : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [ex_unif, density, ← sum_div, ← mul_sum, fibers]
  field_simp

/-- The probability by which the values of `F` in a cell exceed `1 + ι` times their fair share. -/
def unevenness (ι : ℝ) (D : Finset (T → F2)) (F : (T → F2) → S) (t : T → F2) : ℝ :=
  (unif S).ex fun y => max (density D F t y - (1 + ι)) 0

omit [Fintype T] in
theorem unevenness_le_one {ι : ℝ} (hι : 0 ≤ ι) (hD : D.Nonempty) (F : (T → F2) → S) (t) : unevenness ι D F t ≤ 1 :=
  (Law.ex_mono _ fun y => max_le (by linarith) (density_nonneg D F t y)).trans (ex_density hD F t).le

omit [Fintype T] in
/-- If no value gets much more than its share, then few get much less. -/
theorem ex_deficit_le {ι : ℝ} (hι : 0 ≤ ι) (hD : D.Nonempty) (F : (T → F2) → S) (t) :
    (unif S).ex (fun y => max (1 - density D F t y) 0) ≤ ι + unevenness ι D F t := by
  have (y : S) : max (1 - density D F t y) 0 ≤ 1 + ι - density D F t y + max (density D F t y - (1 + ι)) 0 := by
    have := le_max_left (density D F t y - (1 + ι)) 0
    have := le_max_right (density D F t y - (1 + ι)) 0
    exact max_le (by linarith) (by linarith)
  refine (Law.ex_mono _ this).trans ?_
  rw [Law.ex_add, Law.ex_sub, Law.ex_const, ex_density hD, unevenness]
  linarith

/-- This is the quantity that an extractor makes small, for a source that is uniform on the cell. -/
theorem unevenness_eq_excess (ι : ℝ) (hD : D.Nonempty) (F : (T → F2) → S) (t) :
    unevenness ι D F t = excess ((unifOn (D.image (t + ·)) (hD.image _)).map F) ((1 + ι) / Fintype.card S) := by
  have pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [unevenness, ex_unif, excess, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [Law.mass_map, pr_unifOn, filter_image, card_image_of_injective _ (add_right_injective t),
    card_image_of_injective _ (add_right_injective t), ← max_div_div_right pos.le, zero_div, density]
  congr 1
  field_simp

end ConcreteGap.Chain
