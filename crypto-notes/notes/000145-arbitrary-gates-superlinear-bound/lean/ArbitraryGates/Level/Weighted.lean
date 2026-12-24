import ArbitraryGates.Moves.Tools
import ArbitraryGates.Sums.Approximate

/-! # Permuting up to a weight

Once wrong guesses are filtered out, a program outputs nothing but the permuted words. Their weight is the chance of a
right guess, and it depends on the input. The work of one level is to remove this dependence, first on the words and
then on the labels. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {ι ω T A : Type} {E c M : ℕ}

section
variable [Nonempty ι] {π : ι → ι} {X Y : ι → ω}

/-- The paper's aX: the word at `i` has moved to `π i`. -/
def permuted (π : ι → ι) (X : ι → ω) : ι → ω := fun p => X (invFun π p)

theorem permuted_apply (h : Bijective π) (X : ι → ω) (i : ι) : permuted π X (π i) = X i :=
  congrArg X (leftInverse_invFun h.1 i)

theorem permuted_comp (h : Bijective π) (Y : ι → ω) : permuted π (Y ∘ π) = Y :=
  funext fun p => congrArg Y (rightInverse_invFun h.2 p)

theorem eq_permuted (h : Bijective π) : Y = permuted π X ↔ ∀ i, Y (π i) = X i := by
  rw [funext_iff, h.2.forall]
  simp only [permuted_apply h]

theorem moves_eq (π : ι → ι) (X Y : ι → ω) : moves π X Y = 𝟙[Bijective π] * 𝟙[Y = permuted π X] := by
  rw [moves, ind_and]
  exact ind_mul_congr fun h => ind_congr (eq_permuted h).symm

theorem sum_moves_mul [Fintype (ι → ω)] (π : ι → ι) (X : ι → ω) (f : (ι → ω) → ℝ) :
    ∑ Y, moves π X Y * f Y = 𝟙[Bijective π] * f (permuted π X) := by
  simp only [moves_eq, mul_assoc, ← mul_sum, sum_ind_eq]

/-- Uniform words stay uniform when they are permuted. -/
theorem ex_permuted [Finite ι] [Strings ω] (h : Bijective π) (f : (ι → ω) → (ι → ω) → ℝ) :
    (unif _).ex (fun X => f X (permuted π X)) = (unif _).ex fun Y => f (Y ∘ π) Y :=
  (ex_unif_comp (law_bijective h.comp_right) _).symm.trans (by simp only [permuted_comp h])

/-- Two moves in a row. -/
theorem moves_permuted (h : Bijective π) (σ : ι → ι) (X Y : ι → ω) : moves σ (permuted π X) Y = moves (σ ∘ π) X Y :=
  ind_congr (and_congr (Bijective.of_comp_iff σ h).symm
    (h.2.forall.trans (by simp only [permuted_apply h, comp_apply])))

end

theorem bijective_goal [Finite T] [Finite A] {a : Labels T A} :
    Bijective (goal a) ↔ ∀ t, Bijective fun i => a (t, i) := by
  simp only [← Finite.injective_iff_bijective]
  refine ⟨fun h t i j same => congrArg Prod.snd (h (a₁ := (t, i)) (a₂ := (t, j)) (Prod.ext rfl same)), ?_⟩
  rintro h ⟨t, i⟩ ⟨_, j⟩ same
  obtain ⟨rfl, same⟩ := Prod.mk.inj same
  exact congrArg _ (h _ same)

/-- The words are permuted by the labels, and the result has the weight `q`. -/
def weighted (q : Labelled T A ω → ℝ) (x : Labelled T A ω) (Y : T × A → ω) : ℝ := q x * moves (goal x.1) x.2 Y

variable [Nonempty T] [Strings A] {q q' : Labelled T A ω → ℝ}

theorem sum_weighted_mul [Fintype (T × A → ω)] (x : Labelled T A ω) (f : (T × A → ω) → ℝ) :
    ∑ Y, weighted q x Y * f Y = q x * (𝟙[Bijective (goal x.1)] * f (permuted (goal x.1) x.2)) := by
  simp only [weighted, mul_assoc, ← mul_sum, sum_moves_mul]

theorem within_weighted (close : ∀ x, Bijective (goal x.1) → |q x - q' x| ≤ 1 / 2 ^ E) :
    Within E (weighted q) (weighted q') := by
  refine ((normLE_moves (fun x : Labelled T A ω => goal x.1) Prod.snd).of_le (a := 1 / 2 ^ E) (fun x Y => ?_)
    (by positivity)).mono (mul_one _).le
  rw [weighted, weighted, ← sub_mul, abs_mul]
  by_cases bijective : Bijective (goal x.1)
  · exact mul_le_mul_of_nonneg_right (close x bijective) (abs_nonneg _)
  · simp [moves_eq, ind_neg bijective]

/-- A program for long words also moves shorter ones. -/
theorem RunsNear.shorter {O : Oracle} [Fintype T] [Fintype A] [Strings ω] {q : Labels T A → ℝ}
    (h : RunsNear O E (weighted (ω := ω) fun x => q x.1) c M) (ω' : Type) [Strings ω'] (fits : len ω' ≤ len ω)
    (short : len (T × A → ω') < c) : RunsNear O E (weighted (ω := ω') fun x => q x.1) (10 * c) (M + 2) := by
  have := Fintype.ofFinite (T × A → ω)
  have padded := h.pre (γ := Labelled T A ω') (s := 0) fun (a, X) => (a, fun i => recode ω (X i))
  refine (padded.map (s := 0) fun (_, Y) i => recode ω' (Y i)).finish (fun (a, X) Y => ?_) le_rfl (by omega)
  rw [sum_weighted_mul, weighted, moves_eq]
  simp only [permuted, recode_recode fits]
  rfl

end ArbitraryGates
