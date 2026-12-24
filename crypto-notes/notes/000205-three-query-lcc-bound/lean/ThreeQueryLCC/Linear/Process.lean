import ThreeQueryLCC.Linear.NormalForm
import ThreeQueryLCC.Linear.Potential

/-!
# Where the two logarithms come from (Section 6.3)

We keep a list of columns that spans a space `V`, and a sum `S` of random columns. While `V ≠ 0` we make one of three
moves.

1. If many columns lie on one line, then we take the quotient by that line. This turns them into zeros.
2. If `S` is blurred in some direction, then we take the quotient by that direction. This lowers the entropy of `S`.
3. Otherwise we add a summand. This raises the potential, and raises the entropy of `S` by at most `log n`.

The potential never falls and is at most `log n`. So there are `O(log n)` summands, whose `O(log² n)` bits of entropy
must last for all the quotients of the second kind. Instead of counting moves, we show by induction that the dimension
of `V` is at most what is left of these resources.
-/

noncomputable section

namespace ThreeQueryLCC.Linear

open Finset Submodule Classical
open Module (finrank)

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The list of all multiples of the columns by coefficients in `Λ`, from which the summands are drawn. -/
def multiples (Λ : Subgroup Fˣ) (v : ι → V) (p : Λ × ι) : V := (p.1.1 : F) • v p.2

variable [Fintype ι]

variable (F) in
/-- The number of nonzero columns on the line through `d`. -/
def columnsOnLine (v : ι → V) (d : V) : ℕ := #{j | v j ≠ 0 ∧ v j ∈ span F {d}}

/-- The number of nonzero columns. -/
def nonzeroColumns (v : ι → V) : ℕ := #{j | v j ≠ 0}

theorem nonzeroColumns_quotient (v : ι → V) (d : V) :
    nonzeroColumns v = columnsOnLine F v d + nonzeroColumns fun j => (span F {d}).mkQ (v j) := by
  simp only [nonzeroColumns, columnsOnLine, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases zero : v j = 0 <;> by_cases line : v j ∈ span F {d} <;> simp_all

variable [Nonempty ι] (Λ : Subgroup Fˣ) [Fintype Λ] (m : ℕ) (r θ g : ℝ)

/-- The third move is available when the first two are not: if every line holds fewer than `r` columns and no direction
is blurred by more than `θ`, then some summand raises the potential by `g`. -/
def SummandAvailable (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module F V] (v : ι → V) (S : Law V), HasTriples Λ v m → (∃ i, multiples Λ v i ≠ 0) →
    (∀ d ≠ 0, columnsOnLine F v d < r) → (∀ d ≠ 0, blur F S d ≤ θ) →
    ∃ π, potential (multiples Λ v) S + g ≤ potential (multiples Λ v) (addColumn (multiples Λ v) S π)

/-- A bound on the number of summands that can still be added. -/
def summandsLeft (v : ι → V) (S : Law V) : ℝ := (log₂ (Fintype.card (Λ × ι)) - potential (multiples Λ v) S) / g

/-- A bound on the number of quotients that can still be taken. -/
def quotientsLeft (v : ι → V) (S : Law V) : ℝ :=
  nonzeroColumns v / r + (S.entropy + summandsLeft Λ g v S * log₂ (Fintype.card (Λ × ι))) / θ

variable {Λ m r θ g} (hr : 0 < r) (hθ : 0 < θ) (hg : 0 < g) (v : ι → V) (S : Law V)
include hg

theorem summandsLeft_nonneg : 0 ≤ summandsLeft Λ g v S := div_nonneg (sub_nonneg.2 (potential_le _ S)) hg.le

include hθ

/-- A quotient uses up the columns on the line and the entropy along it. -/
theorem quotientsLeft_quotient (d : V) :
    quotientsLeft Λ r θ g (fun j => (span F {d}).mkQ (v j)) (S.map (span F {d}).mkQ) +
      (columnsOnLine F v d / r + blur F S d / θ) ≤ quotientsLeft Λ r θ g v S := by
  have log := (potential_nonneg (multiples Λ v) S).trans (potential_le _ S)
  have fewer : summandsLeft Λ g (fun j => (span F {d}).mkQ (v j)) (S.map (span F {d}).mkQ) ≤ summandsLeft Λ g v S :=
    div_le_div_of_nonneg_right (sub_le_sub_left (potential_le_map (multiples Λ v) S (span F {d}).mkQ) _) hg.le
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right fewer log) hθ.le
  simp only [quotientsLeft, nonzeroColumns_quotient (F := F) v d, blur_eq, Nat.cast_add, add_div, sub_div]
  linarith

/-- A summand brings no more entropy than was set aside for it. -/
theorem quotientsLeft_addColumn {π : Law (Λ × ι)}
    (rise : potential (multiples Λ v) S + g ≤ potential (multiples Λ v) (addColumn (multiples Λ v) S π)) :
    summandsLeft Λ g v (addColumn (multiples Λ v) S π) + 1 ≤ summandsLeft Λ g v S ∧
      quotientsLeft Λ r θ g v (addColumn (multiples Λ v) S π) ≤ quotientsLeft Λ r θ g v S := by
  have fewer : summandsLeft Λ g v (addColumn (multiples Λ v) S π) + 1 ≤ summandsLeft Λ g v S := by
    rw [summandsLeft, div_add_one hg.ne']
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  refine ⟨fewer, add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hθ.le)⟩
  nlinarith [entropy_addColumn_le (multiples Λ v) S π, π.entropy_le_logb_card, π.entropy_nonneg]

include hr

/-- After finitely many summands, one of the two quotients becomes available. -/
theorem exists_quotient (available : SummandAvailable Λ m r θ g ι) (triples : HasTriples Λ v m)
    (nonzero : ∃ j, v j ≠ 0) : ∃ S' : Law V, quotientsLeft Λ r θ g v S' ≤ quotientsLeft Λ r θ g v S ∧
      ∃ d ≠ 0, r ≤ columnsOnLine F v d ∨ θ < blur F S' d := by
  obtain ⟨t, ht⟩ := exists_nat_gt (summandsLeft Λ g v S)
  induction t generalizing S with
  | zero => exact absurd (summandsLeft_nonneg (Λ := Λ) hg v S) (by simpa using ht)
  | succ t ih =>
    by_cases! quotient : ∃ d ≠ 0, r ≤ columnsOnLine F v d ∨ θ < blur F S d
    · exact ⟨S, le_rfl, quotient⟩
    obtain ⟨j, hj⟩ := nonzero
    obtain ⟨π, rise⟩ := available V v S triples ⟨(1, j), by simpa [multiples] using hj⟩
      (fun d hd => (quotient d hd).1) fun d hd => (quotient d hd).2
    obtain ⟨fewer, le⟩ := quotientsLeft_addColumn (r := r) hθ hg v S rise
    obtain ⟨S', le', found⟩ := ih (addColumn (multiples Λ v) S π) (by push_cast at ht; linarith)
    exact ⟨S', le'.trans le, found⟩

/-- The process removes all the dimensions before it runs out of quotients. -/
theorem finrank_le_quotientsLeft [Module.Finite F V] (available : SummandAvailable Λ m r θ g ι)
    (triples : HasTriples Λ v m) (spans : span F (Set.range v) = ⊤) : finrank F V ≤ quotientsLeft Λ r θ g v S := by
  induction dim : finrank F V generalizing V with
  | zero =>
    have := (potential_nonneg (multiples Λ v) S).trans (potential_le _ S)
    have := summandsLeft_nonneg (Λ := Λ) hg v S
    have := S.entropy_nonneg
    rw [Nat.cast_zero, quotientsLeft]
    positivity
  | succ k ih =>
    have nonzero : ∃ j, v j ≠ 0 := by
      by_contra! zero
      rw [← finrank_top, ← spans, span_eq_bot.2 (Set.forall_mem_range.2 zero), finrank_bot] at dim
      omega
    obtain ⟨S', le, d, hd, move⟩ := exists_quotient hr hθ hg v S available triples nonzero
    have rest := ih (fun j => (span F {d}).mkQ (v j)) (S'.map (span F {d}).mkQ) (triples.map _)
      (by rw [Set.range_comp' _ v, ← map_span, spans, Submodule.map_top, range_mkQ])
      (by have := (span F {d}).finrank_quotient_add_finrank; rw [finrank_span_singleton hd] at this; omega)
    have one : 1 ≤ columnsOnLine F v d / r + blur F S' d / θ := by
      obtain many | blurred := move
      · exact le_add_of_le_of_nonneg ((one_le_div hr).2 many) (div_nonneg (Law.condEntropy_nonneg _ _ _) hθ.le)
      · exact le_add_of_nonneg_of_le (by positivity) ((one_le_div hθ).2 blurred.le)
    push_cast
    linarith [quotientsLeft_quotient (Λ := Λ) (r := r) hθ hg v S' d]

/-- The count in the proofs of Theorems 6.6 and 6.8, for the process that starts with the empty sum. -/
theorem SummandAvailable.finrank_le [Module.Finite F V] (available : SummandAvailable Λ m r θ g ι)
    (triples : HasTriples Λ v m) (spans : span F (Set.range v) = ⊤) :
    finrank F V ≤ Fintype.card ι / r + log₂ (Fintype.card (Λ × ι)) ^ 2 / (g * θ) := by
  have start := potential_nonneg (multiples Λ v) (.pure 0)
  have log := start.trans (potential_le _ _)
  have columns : nonzeroColumns v ≤ Fintype.card ι := card_le_univ _
  refine (finrank_le_quotientsLeft hr hθ hg v (.pure 0) available triples spans).trans ?_
  rw [quotientsLeft, summandsLeft, Law.entropy_pure, zero_add, div_mul_eq_mul_div, div_div, sq]
  gcongr
  linarith

end ThreeQueryLCC.Linear
