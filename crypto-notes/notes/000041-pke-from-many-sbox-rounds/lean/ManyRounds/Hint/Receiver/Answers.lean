import ManyRounds.Hint.Receiver.Horner
import ManyRounds.Hint.Receiver.Lines
import ManyRounds.Hint.Receiver.Sizes

/-! # The answers determine the S-boxes

This is Lemma 9.1. The answers say which inputs of a column select the same line. Passing from one spare cell to another
with one partner, and back with the other partner, multiplies the line by a cross ratio. One guessed entry lets us add a
known constant. Horner's rule then names all the lines, and a line determines half of an S-box entry. -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists Observer Observer.Decides

variable {D u R j : ℕ} {C : Design D u} {L : Lists C R} {α : Type} [Bits α] {O : Observer (sizeBase R D u) L.Outcome α}

/-- The observer sees the answers and the right guess of stage j. -/
structure HasAnswers (O : Observer (sizeBase R D u) L.Outcome α) (j : ℕ) : Prop where
  large : Large R D u
  stage : j < R
  fingerprints : ∀ ω, O.good ω → Fingerprints L.references ω.key
  answer : ∀ e : L.Question j, O.Decides 0 fun ω => e.Positive ω.key
  guess : ∀ g, O.Decides 0 fun ω => L.guess ω.key j = g

theorem hasAnswers_view (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) (stage : j < R) :
    HasAnswers (party P (view P R R)) j :=
  ⟨large, stage, fun _ good => good.fingerprints,
    fun e => (decides_onRecord P R R ⟨j, stage⟩ (.answer e)).of_iff fun _ _ => and_iff_right stage,
    fun g => decides_onRecord P R R ⟨j, stage⟩ (.guess g)⟩

private theorem cross_ratio_iff {K : Type} [Field K] {m₀₀ m₀₁ m₁₀ m₁₁ x x' y : K} (h₀₀ : m₀₀ ≠ 0) (h₀₁ : m₀₁ ≠ 0)
    (h₁₀ : m₁₀ ≠ 0) (there : m₀₁ * y = m₀₀ * x) :
    m₁₀ * x' = m₁₁ * y ↔ m₀₀ * x' = m₀₀ * m₁₁ / (m₀₁ * m₁₀) * (m₀₀ * x) := by
  rw [← there, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h₀₁ h₁₀),
    show m₀₀ * x' * (m₀₁ * m₁₀) = m₀₀ * m₀₁ * (m₁₀ * x') by ring,
    show m₀₀ * m₁₁ * (m₀₁ * y) = m₀₀ * m₀₁ * (m₁₁ * y) by ring]
  exact ⟨congrArg _, mul_left_cancel₀ (mul_ne_zero h₀₀ h₀₁)⟩

namespace HasAnswers
variable (has : HasAnswers O j) {τ : Test D (seedLength R D u)} {b b' : State D C.K}
include has

theorem same_line (asks : L.Asks j τ b) (asks' : L.Asks j τ b') :
    O.Decides 10 fun ω => τ.line ω.key j b = τ.line ω.key j b' :=
  (all fun i => (has.answer ⟨{ τ with list := i }, b, asks⟩).iff (has.answer ⟨{ τ with list := i }, b', asks'⟩)).of_iff
    fun ω good => same_answers_iff has.large has.stage (has.fingerprints ω good) asks asks'

/-- The observer can tell when one line is another times a cross ratio. -/
theorem cross_ratio (τ : Test D (seedLength R D u)) : ∃ ϑ : C.K,
    (∀ F : Subfield C.K, ϑ ∈ F → F = ⊤) ∧ ∀ a a' : L.asked j, O.Decides 20 fun ω =>
      τ.line ω.key j (Pi.single (C.spare j τ.column 0) a'.1) =
        ϑ * τ.line ω.key j (Pi.single (C.spare j τ.column 0) a.1) := by
  have large := has.large
  let τ' : Test D (seedLength R D u) := { τ with whichPartner := τ.whichPartner + 1 }
  let β := C.spare j τ.column
  have column (k : Fin 4) : C.column j (β k) = τ.column := large.column_spare ..
  refine ⟨weight C j τ (β 0) * weight C j τ' (β 1) / (weight C j τ (β 1) * weight C j τ' (β 0)),
    (C.suitable j τ.column τ.half).crossRatio τ.partner τ'.partner (β 0 0) (β 1 0)
      ((large.partner_injective τ.column).ne (other_half_ne τ.whichPartner).symm) fun same => ?_, fun a a' => ?_⟩
  · have : β 0 = β 1 := (C.latin j 0).1 (Prod.ext same ((column 0).trans (column 1).symm))
    exact absurd (large.spare_injective j τ.column this) (by decide)
  refine (any fun y : L.asked j => (has.same_line (asks_spare large τ 1 y.2) (asks_spare large τ 0 a.2)).and
    (has.same_line (asks_spare large τ' 0 a'.2) (asks_spare large τ' 1 y.2))).of_iff fun ω good => ?_
  have back (y : Word C.K) (there : τ.line ω.key j (Pi.single (β 1) y) = τ.line ω.key j (Pi.single (β 0) a.1)) :
      τ'.line ω.key j (Pi.single (β 0) a'.1) = τ'.line ω.key j (Pi.single (β 1) y) ↔
        τ.line ω.key j (Pi.single (β 0) a'.1) = weight C j τ (β 0) * weight C j τ' (β 1) /
          (weight C j τ (β 1) * weight C j τ' (β 0)) * τ.line ω.key j (Pi.single (β 0) a.1) := by
    simp only [line_single τ (column _), line_single τ' (column _)] at there ⊢
    exact cross_ratio_iff weight_ne_zero weight_ne_zero weight_ne_zero there
  obtain ⟨y, there⟩ := line_onto has.stage (has.fingerprints ω good) τ (column 1) (τ.line ω.key j (Pi.single (β 0) a.1))
  exact ⟨fun ⟨y, there, h⟩ => (back y.1 there).1 h, fun h => ⟨y, there, (back y.1 there).2 h⟩⟩

theorem line_of_reference (τ : Test D (seedLength R D u)) (a : L.asked j) (v : C.K) :
    O.Decides 80 fun ω => τ.line ω.key j (Pi.single (C.spare j τ.column 0) a.1) = v := by
  have large := has.large
  obtain ⟨ϑ, generates, mul⟩ := has.cross_ratio τ
  refine (of_horner (f := fun ω (a : L.asked j) => τ.line ω.key j (Pi.single (C.spare j τ.column 0) a.1))
    (t := fun ω => τ.line ω.key j (Pi.single (C.spare j τ.column 1) 1)) (O := O) generates
    (fun ω good => line_onto has.stage (has.fingerprints ω good) τ (large.column_spare ..))
    (fun ω good => ?_) (fun v => ?_) (fun a => ?_) (fun a a' => ?_) mul a v).mono
  · rw [line_single τ (large.column_spare ..)]
    exact mul_ne_zero weight_ne_zero ((has.fingerprints ω good).shifts j has.stage _ _)
  · exact (property has.guess fun g => weight C j τ (C.spare j τ.column 1) * g.1 τ.column τ.half = v).of_iff
      fun ω _ => by rw [line_single τ (large.column_spare ..)]; rfl
  · exact (has.same_line (asks_spare large τ 0 a.2) (asks_spare large τ 0 zero_asked)).of_iff
      fun ω _ => by rw [line_single τ (large.column_spare ..) 0, SBox.map_zero, Pi.zero_apply, mul_zero]
  · exact (has.same_line (asks_spare large τ 0 a'.2) (asks_shifted large τ a.2)).of_iff
      fun ω _ => by rw [line_shifted large]

theorem line (asks : L.Asks j τ b) (v : C.K) : O.Decides 90 fun ω => τ.line ω.key j b = v := by
  refine (any fun a : L.asked j =>
    (has.same_line (asks_spare has.large τ 0 a.2) asks).and (has.line_of_reference τ a v)).of_iff fun ω good => ?_
  obtain ⟨a, same⟩ := line_onto has.stage (has.fingerprints ω good) τ (has.large.column_spare j τ.column 0)
    (τ.line ω.key j b)
  exact ⟨fun ⟨_, same, h⟩ => same.symm.trans h, fun h => ⟨a, same, same.trans h⟩⟩

/-- The observer knows every entry that was asked about. -/
theorem entry (β : Cell D) {σ : Word C.K} (asked : σ ∈ L.asked j) (allowed : ∀ s, Special (β s) → σ s = 0) (s : Fin 2)
    (v : C.K) : O.Decides 90 fun ω => (ω.key.layer j β).1 σ s = v := by
  let τ (k : Fin 2) : Test D (seedLength R D u) := ⟨C.column j β, s, 0, k, 0⟩
  obtain ⟨k, free⟩ : ∃ k, (τ k).shiftCell C j ≠ β := by
    by_contra! both
    have : C.spare j (C.column j β) 2 = C.spare j (C.column j β) 3 := (both 0).trans (both 1).symm
    exact absurd (has.large.spare_injective j _ this) (by decide)
  refine (has.line (asks_single (τ := τ k) rfl free asked allowed) (weight C j (τ k) β * v)).of_iff fun ω _ => ?_
  rw [line_single (τ k) rfl]
  exact ⟨mul_left_cancel₀ weight_ne_zero, congrArg _⟩

/-- So it can take a state through round j, if all its words were asked about. -/
theorem round {x : State D C.K} (allowed : Allowed x) (asked : ∀ β, x β ∈ L.asked j) (φ : State D C.K → Prop) :
    O.Decides 110 fun ω => φ (C.round j (ω.key.layer j) x) := by
  have boxes (y : State D C.K) : O.Decides 100 fun ω => substitute (ω.key.layer j) x = y :=
    (all fun β => all fun s => has.entry β (asked β) (allowed β) s (y β s)).of_iff
      fun _ _ => ⟨fun h => funext fun β => funext (h β), fun h β s => congrFun (congrFun h β) s⟩
  exact (property boxes fun y => φ (C.mix j y)).mono

end HasAnswers

end ManyRounds.Receiver
