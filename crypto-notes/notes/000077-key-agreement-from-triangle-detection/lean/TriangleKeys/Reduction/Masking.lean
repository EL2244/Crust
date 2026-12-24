import TriangleKeys.Protocol.Field
import TriangleKeys.Reduction.Isolation

/-!
# Masking (Lemma 8.8)

An input is hidden in one instance for each tuple of blocks. **All tuples use the same masks,** so their cross terms can be
computed together. If the input has exactly one solution, then the instance of its blocks is perfectly random, and yet we
know the value of the solution's index without knowing the index.
-/

noncomputable section
namespace TriangleKeys.Layout
open Finset

variable {P : Pattern} (Λ : Layout P)

/-! ## Counting solutions by a sum over tables -/

/-- The part of the tables `G` that belongs to the blocks `b`. -/
def part (G : Λ.Input (𝕂 Λ.indexBits)) (b : ∀ p, Λ.Block p) : ∀ f, Λ.Table f := fun f x => G f fun p => (b p, x p)

open Classical in
/-- The number `c(b, i)`, modulo 2, of the solutions with blocks `b` and index `i`. -/
def parity (e : Λ.Input F2) (b : ∀ p, Λ.Block p) (i : Str Λ.indexBits) : 𝕂 Λ.indexBits :=
  ∑ x with Λ.index x = i, if Λ.IsSolution e fun p => (b p, x p) then 1 else 0

/-- The positions of an entry of a table, with zeros for the classes that the table does not have. -/
def positionsOf {f : Fin (P.h + 1)} (v : ∀ p : P.A f, Λ.Vertex p) : ∀ p, Λ.Position p :=
  fun p => if mem : p ∈ P.A f then (v ⟨p, mem⟩).2 else 0

/-- The tables `e'`: each entry of the first table is multiplied by the scalar of its index. -/
def scaled (e : Λ.Input F2) (scalar : Str Λ.indexBits → 𝕂 Λ.indexBits) : Λ.Input (𝕂 Λ.indexBits) :=
  fun f v => if e f v = 1 then (if f = 0 then scalar (Λ.index (Λ.positionsOf v)) else 1) else 0

theorem sum_scaled (e : Λ.Input F2) (scalar : Str Λ.indexBits → 𝕂 Λ.indexBits) (b : ∀ p, Λ.Block p) (i : Str Λ.indexBits) :
    Λ.sum (Λ.part (Λ.scaled e scalar) b) i = scalar i * Λ.parity e b i := by
  rw [sum, parity, mul_sum]
  refine sum_congr rfl fun x mem => ?_
  have index : Λ.index (Λ.positionsOf fun p : P.A 0 => (b p, x p)) = i :=
    (mem_filter.1 mem).2 ▸ funext fun j => by simp [index, positionsOf, Λ.selected_mem j]
  split_ifs with solution
  · simp [part, scaled, solution _, index]
  · obtain ⟨f, zero⟩ := not_forall.1 solution
    exact (prod_eq_zero (mem_univ f) (ite_eq_right zero)).trans (mul_zero _).symm

/-- The input has exactly one solution, which has the blocks `b` and the positions `x`. -/
def OnlySolution (e : Λ.Input F2) (b : ∀ p, Λ.Block p) (x : ∀ p, Λ.Position p) : Prop :=
  ∀ v, Λ.IsSolution e v ↔ ∀ p, v p = (b p, x p)

theorem OnlySolution.parity_eq {Λ : Layout P} {e : Λ.Input F2} {b x} (only : Λ.OnlySolution e b x) (i : Str Λ.indexBits) :
    Λ.parity e b i = if Λ.index x = i then 1 else 0 := by
  simp [parity, only _, ← funext_iff]

/-! ## The cross terms -/

/-- The tables before `f` have their masks, and the others do not. A mask ignores the blocks. -/
def maskedBefore (U : ∀ f, Λ.Table f) (G : Λ.Input (𝕂 Λ.indexBits)) (f : Fin (P.h + 1)) : Λ.Input (𝕂 Λ.indexBits) :=
  fun g v => if g < f then G g v + U g fun p => (v p).2 else G g v

/-- The sum `χ(b, i)` of the cross terms that arise when the masks are added one at a time. -/
def correction (U : ∀ f, Λ.Table f) (G : Λ.Input (𝕂 Λ.indexBits)) (b : ∀ p, Λ.Block p) (i : Str Λ.indexBits) :
    𝕂 Λ.indexBits :=
  ∑ f, Λ.crossTerm f (U f) (Λ.maskedBefore U G f) b i

theorem sum_masked (U : ∀ f, Λ.Table f) (G : Λ.Input (𝕂 Λ.indexBits)) (b : ∀ p, Λ.Block p) (i : Str Λ.indexBits) :
    Λ.sum (Λ.part G b + U) i = Λ.sum (Λ.part G b) i + Λ.correction U G b i := by
  simp only [sum, correction, crossTerm, Pi.add_apply, prod_add_ordered univ, sum_add_distrib]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun f _ => sum_congr rfl fun x _ => ?_)
  simp only [mul_assoc, prod_filter, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun g _ => ?_)
  rcases lt_trichotomy g f with before | rfl | after
  · simp [maskedBefore, part, before, before.ne, before.not_gt]
  · simp
  · simp [maskedBefore, part, after, after.ne', after.not_gt]

/-! ## The instances -/

/-- The masks `U`, the scalar `θ` and the scalars `λ_i`. -/
abbrev Disguise : Type := (∀ f, Λ.Table f) × 𝕂 Λ.indexBits × (Str Λ.indexBits → 𝕂 Λ.indexBits)

/-- The instance of the blocks `b`. Its vector `u` cancels the cross terms. -/
def hide (e : Λ.Input F2) : Λ.Disguise → (∀ p, Λ.Block p) → Instance (∀ f, Λ.Table f) Λ.indexBits :=
  fun (U, θ, scalar) b =>
    (Λ.part (Λ.scaled e scalar) b + U, fun i => θ + scalar i + Λ.correction U (Λ.scaled e scalar) b i)

/-- Equation (8.3). -/
theorem value_hide (e : Λ.Input F2) (U θ scalar) (b : ∀ p, Λ.Block p) (i : Str Λ.indexBits) :
    value Λ.sum (Λ.hide e (U, θ, scalar) b) i = θ + scalar i * (1 + Λ.parity e b i) := by
  simp only [value, hide, sum_masked, sum_scaled]
  linear_combination CharTwo.add_self_eq_zero (Λ.correction U (Λ.scaled e scalar) b i)

variable {Λ} {e : Λ.Input F2} {b : ∀ p, Λ.Block p} {x : ∀ p, Λ.Position p}

/-- **Lemma 8.8.** The index of the solution has the value `θ`, and every other index `i` has the value `θ + λ_i`. -/
theorem OnlySolution.value_hide (only : Λ.OnlySolution e b x) (U θ scalar) (i : Str Λ.indexBits) :
    value Λ.sum (Λ.hide e (U, θ, scalar) b) i = if Λ.index x = i then θ else θ + scalar i := by
  rw [Λ.value_hide, only.parity_eq]
  split_ifs <;> simp [CharTwo.add_self_eq_zero]

/-- The tables are uniform because the masks are, and the vector `u` is uniform because the values are. -/
theorem OnlySolution.law_hide (only : Λ.OnlySolution e b x) :
    (law fun disguise => Λ.hide e disguise b) = unif (Instance (∀ f, Λ.Table f) Λ.indexBits) := by
  let values : 𝕂 Λ.indexBits × (Str Λ.indexBits → 𝕂 Λ.indexBits) →+ (Str Λ.indexBits → 𝕂 Λ.indexBits) :=
    .mk' (fun s i => if Λ.index x = i then s.1 else s.1 + s.2 i) fun s t => funext fun i => by
      by_cases same : Λ.index x = i <;> simp [same, add_add_add_comm]
  have onto : Function.Surjective values := fun F => ⟨(F (Λ.index x), fun i => F i - F (Λ.index x)), funext fun i => by
    by_cases same : Λ.index x = i <;> simp [values, same]⟩
  let withValues (p : Instance (∀ f, Λ.Table f) Λ.indexBits) : Instance (∀ f, Λ.Table f) Λ.indexBits := (p.1, value Λ.sum p)
  have twice : Function.Involutive withValues := fun p =>
    Prod.ext rfl (funext fun _ => CharTwo.add_cancel_right ..)
  calc (law fun disguise => Λ.hide e disguise b)
      = law fun s : Λ.Disguise => withValues (Λ.part (Λ.scaled e s.2.2) b + s.1, values s.2) :=
        law_congr fun s => twice.eq_iff.1 (Prod.ext rfl (funext (only.value_hide s.1 s.2.1 s.2.2)))
    _ = law fun s : Λ.Disguise => withValues (s.1, values s.2) :=
        law_comp_fst (fun s : _ × _ => law_add_left (Λ.part (Λ.scaled e s.2) b)) fun s => withValues (s.1, values s.2)
    _ = law withValues := law_comp_snd (fun _ => law_of_surjective values onto) withValues
    _ = unif _ := law_bijective twice.bijective

end TriangleKeys.Layout
