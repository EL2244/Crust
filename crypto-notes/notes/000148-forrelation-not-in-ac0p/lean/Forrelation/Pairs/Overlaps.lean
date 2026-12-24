import Forrelation.Background.Dimension
import Shared.LinearAlgebra.Vandermonde

/-!
# The total overlap of a family of subspaces (Lemma 4.2)

If an element `y` of a finite set `W` lies in `m(y)` of the subsets `Uₗ`, then

    ∑ₗ ∑ₗ' |Uₗ ∩ Uₗ'| - 2 u ∑ₗ |Uₗ| + u² |W| = ∑_y (u - m(y))².

Give each element `u` slots, and let each set that contains it occupy one of them. Both sides count the pairs of empty slots.
For subspaces the slots become `Kᵘ`, and `Uₗ` occupies a direction `vₗ` in general position. The empty slots form the quotient
of `W ⊗ Kᵘ` by all the spaces `Uₗ ⊗ vₗ`, and we count the empty slots of that quotient in turn.

The paper counts unordered pairs, so it has binomial coefficients and an exterior square. We count ordered pairs here, and
unordered pairs in `UnorderedOverlaps`.
-/

noncomputable section
namespace Forrelation
open Finset

variable {K L C m : Type} [Field K] [Fintype L] [Fintype m] {u : ℕ}

/-- Single empty slots are easy to count: if `Y c` lies in `U l` for all `l ∈ S c`, then each of its dimensions leaves at most
`u - #(S c)` of them. -/
theorem empty_slots_le {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (U : L → Submodule K V)
    (Y : C → Submodule K V) (S : C → Finset L) (s : Finset C) (few : ∀ c ∈ s, #(S c) ≤ u) (le : ∀ c, ∀ l ∈ S c, Y c ≤ U l) :
    u * dim (s.sup Y) - ∑ l, dim (U l ⊓ s.sup Y) ≤ ∑ c ∈ s, (u - #(S c) : ℝ) * dim (Y c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s new ih =>
    specialize ih fun c hc => few c (mem_insert_of_mem hc)
    rw [sup_insert, sum_insert new]
    generalize s.sup Y = Z at ih ⊢
    -- Each `U l` that contains `Y c` grows as much as the whole space does.
    have grows (l : L) : dim (U l ⊓ Z) + (if l ∈ S c then dim (Y c ⊔ Z) - dim Z else 0) ≤ dim (U l ⊓ (Y c ⊔ Z)) := by
      split_ifs with mem
      · have outer := dim_mono (sup_le (le_inf (le c l mem) le_sup_left) (inf_le_inf_left (U l) (le_sup_right (b := Z))))
        have inner := dim_mono (inf_le_inf_left (Y c) (inf_le_right (a := U l) (b := Z)))
        rw [dim_sup] at outer ⊢
        linarith
      · exact (add_zero _).trans_le (dim_mono (inf_le_inf_left _ le_sup_right))
    have total := sum_le_sum fun l (_ : l ∈ univ) => grows l
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at total
    have step : (u - #(S c) : ℝ) * (dim (Y c ⊔ Z) - dim Z) ≤ (u - #(S c) : ℝ) * dim (Y c) :=
      mul_le_mul_of_nonneg_left (by linarith [dim_sup (Y c) Z, dim_nonneg (Y c ⊓ Z)])
        (sub_nonneg.2 (Nat.cast_le.2 (few c (mem_insert_self c s))))
    linarith

namespace Slots

/-- The slots `Y ⊗ Kᵘ` of a subspace. -/
def slots (u : ℕ) (Y : Submodule K (m → K)) : Submodule K (Fin u → m → K) := Submodule.pi Set.univ fun _ => Y

/-- The map `(yₗ) ↦ ∑ yₗ ⊗ vₗ`. -/
def occupy (v : L → Fin u → K) : (L → m → K) →ₗ[K] Fin u → m → K where
  toFun y k := ∑ l, v l k • y l
  map_add' _ _ := funext fun k => by simp [sum_add_distrib]
  map_smul' a _ := funext fun k => by simp [smul_sum, smul_comm a]

/-- The occupied slots `∑ Uₗ ⊗ vₗ`. -/
def occupied (v : L → Fin u → K) (U : L → Submodule K (m → K)) : Submodule K (Fin u → m → K) :=
  (Submodule.pi Set.univ U).map (occupy v)

/-- The slots of `Y` modulo the occupied ones. -/
def empty (v : L → Fin u → K) (U : L → Submodule K (m → K)) (Y : Submodule K (m → K)) :
    Submodule K ((Fin u → m → K) ⧸ occupied v U) :=
  (slots u Y).map (occupied v U).mkQ

variable {v : L → Fin u → K} {U : L → Submodule K (m → K)} {marks : m → Finset L}

theorem empty_mono {Y Y' : Submodule K (m → K)} (h : Y ≤ Y') : empty v U Y ≤ empty v U Y' :=
  Submodule.map_mono fun _ mem k hk => h (mem k hk)

theorem empty_sup_le (Y : C → Submodule K (m → K)) (s : Finset C) : empty v U (s.sup Y) ≤ s.sup fun c => empty v U (Y c) := by
  classical
  rintro _ ⟨y, mem, rfl⟩
  rw [← univ_sum_single y, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  suffices s.sup Y ≤ (s.sup fun c => empty v U (Y c)).comap ((occupied v U).mkQ ∘ₗ LinearMap.single K (fun _ => m → K) k) from
    this (mem k trivial)
  refine Finset.sup_le fun c hc x hx => le_sup (f := fun c => empty v U (Y c)) hc ⟨Pi.single k x, fun k' _ => ?_, rfl⟩
  by_cases e : k' = k <;> simp [e, hx]

theorem dim_empty (Y : Submodule K (m → K)) : dim (empty v U Y) = u * dim Y - dim (slots u Y ⊓ occupied v U) := by
  rw [empty, dim_map, Submodule.ker_mkQ, slots, dim_pi]
  simp

variable (general : ∀ t, LinearIndependent K fun l : marks t => v l) (marked : ∀ l, U l ≤ Pi.spanSubset K {t | l ∈ marks t})
include general marked

/-- No slot is occupied twice, because the marks of any one basis vector have independent directions. -/
theorem dim_occupied : dim (occupied v U) = ∑ l, dim (U l) := by
  suffices Submodule.pi Set.univ U ⊓ LinearMap.ker (occupy v) = ⊥ by rw [occupied, dim_map, this, dim_bot, sub_zero, dim_pi]
  refine bot_unique fun y ⟨mem, (zero : occupy v y = 0)⟩ => funext fun l => funext fun t => ?_
  have unmarked (l : L) (h : l ∉ marks t) : y l t = 0 := Pi.mem_spanSubset_iff.1 (marked l (mem l trivial)) t h
  by_cases h : l ∈ marks t
  · refine Fintype.linearIndependent_iff.1 (general t) (fun l => y l t) ?_ ⟨l, h⟩
    rw [sum_coe_sort (marks t) fun l => y l t • v l, sum_subset (subset_univ _) fun l _ h => by rw [unmarked l h, zero_smul]]
    ext k
    simpa [occupy, mul_comm] using congrFun (congrFun zero k) t
  · exact unmarked l h

theorem le_dim_empty (Y : Submodule K (m → K)) : u * dim Y - ∑ l, dim (U l) ≤ dim (empty v U Y) := by
  rw [dim_empty, ← dim_occupied general marked]
  exact sub_le_sub_left (dim_mono inf_le_right) _

theorem dim_empty_le (Y : Submodule K (m → K)) : dim (empty v U Y) ≤ u * dim Y - ∑ l, dim (Y ⊓ U l) := by
  rw [dim_empty, ← dim_occupied (U := fun l => Y ⊓ U l) general fun l => inf_le_right.trans (marked l)]
  refine sub_le_sub_left (dim_mono ?_) _
  rintro _ ⟨y, mem, rfl⟩
  exact ⟨fun k _ => Y.sum_mem fun l _ => Y.smul_mem _ (mem l trivial).1, y, fun l _ => (mem l trivial).2, rfl⟩

theorem dim_empty_le_of_le {Y : Submodule K (m → K)} {S : Finset L} (le : ∀ l ∈ S, Y ≤ U l) :
    dim (empty v U Y) ≤ (u - #S : ℝ) * dim Y := by
  have part := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun l _ _ => dim_nonneg (Y ⊓ U l)
  rw [sum_congr rfl fun l hl => congrArg dim (inf_eq_left.2 (le l hl)), sum_const, nsmul_eq_mul] at part
  linarith [dim_empty_le general marked Y]

end Slots

/-- Enough directions in general position exist. -/
theorem exists_general [Infinite K] {marks : m → Finset L} (few_marks : ∀ t, #(marks t) ≤ u) :
    ∃ v : L → Fin u → K, ∀ t, LinearIndependent K fun l : marks t => v l := by
  let x : L ↪ K := (Fintype.equivFin L).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  exact ⟨fun l k => x l ^ (k : ℕ), fun t => Matrix.linearIndependent_momentCurve (x := fun l : marks t => x l)
    (x.injective.comp Subtype.val_injective) ((Fintype.card_coe _).trans_le (few_marks t))⟩

open Slots in
/-- **Lemma 4.2**, for ordered pairs. Each basis vector has at most `u` marks, and `U l` lies in the span of the basis vectors
marked `l`. The space `W` is spanned by subspaces `Y c`, and `Y c` lies in `U l` for the labels `l ∈ S c`, of which there are
at most `u`. -/
theorem total_overlap_le [Infinite K] {marks : m → Finset L} (few_marks : ∀ t, #(marks t) ≤ u)
    {U : L → Submodule K (m → K)} (marked : ∀ l, U l ≤ Pi.spanSubset K {t | l ∈ marks t})
    {W : Submodule K (m → K)} {Y : C → Submodule K (m → K)} {s : Finset C} (spanned : W ≤ s.sup Y)
    {S : C → Finset L} (few : ∀ c ∈ s, #(S c) ≤ u) (le : ∀ c, ∀ l ∈ S c, Y c ≤ U l) :
    ∑ l, ∑ l', dim (U l ⊓ U l') - 2 * u * ∑ l, dim (U l) + u ^ 2 * dim W ≤ ∑ c ∈ s, (u - #(S c) : ℝ) ^ 2 * dim (Y c) := by
  obtain ⟨v, general⟩ := exists_general (K := K) few_marks
  calc _ = u * (u * dim W - ∑ l, dim (U l)) - ∑ l, (u * dim (U l) - ∑ l', dim (U l ⊓ U l')) := by
        rw [sum_sub_distrib, ← mul_sum]
        ring
    _ ≤ u * dim (s.sup fun c => empty v U (Y c)) - ∑ l, dim (empty v U (U l) ⊓ s.sup fun c => empty v U (Y c)) := by
        refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ u.cast_nonneg) (sum_le_sum fun l _ => ?_)
        · exact (le_dim_empty general marked W).trans (dim_mono ((empty_mono spanned).trans (empty_sup_le Y s)))
        · exact (dim_mono inf_le_left).trans (dim_empty_le general marked (U l))
    _ ≤ ∑ c ∈ s, (u - #(S c) : ℝ) * dim (empty v U (Y c)) :=
        empty_slots_le _ _ S s few fun c l hl => empty_mono (le c l hl)
    _ ≤ _ := sum_le_sum fun c hc => by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (dim_empty_le_of_le general marked (le c)) (sub_nonneg.2 (Nat.cast_le.2 (few c hc)))

end Forrelation
