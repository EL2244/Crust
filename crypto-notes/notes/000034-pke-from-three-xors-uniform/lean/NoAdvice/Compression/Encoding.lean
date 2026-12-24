import NoAdvice.Compression.Flooding
import NoAdvice.Compression.PublicSet

/-! # The noisy encoding hides its input

This is the first half of Proposition 20.2. Absorption lets the reduction flood a hybrid, and translation lets it put
the indicator of a row or a column into the argument of a noise. With these two moves it walks from one input to the
other, row by row and point by point. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice
open Pke Pke.Keys Pke.Keys.W Unif

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X K ι : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (X a)] [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]
  {B : ∀ a, NoiseSystem (X a)} [∀ a j, Coded ((B a).Coins j)] {A : ∀ a, Atom (X a) (K a)}

variable (e B A) in
/-- The two noises of B are computed, the coins of the hybrids can be drawn, and absorption and translation hold on the
public set A. -/
structure SecureNoise : Prop where
  coords : Unif.Listed e X
  few : PBound e fun a => 2 ^ Fintype.card (X a)
  cut : PTime e fun a => (B a).C
  marks : Coins e fun a => (B a).mark
  guesses : Coins e fun a => (B a).guess
  cofactors : ∀ j, Coins e fun a => (B a).cof j
  coins : ∀ j, Coins e fun a => (B a).Coins j
  time : ∀ j, PTime (ext e fun a => Table (X a) × (B a).Coins j) fun p => (B p.1).blk j p.2.1 p.2.2
  /-- The noise hides the product of its argument and a cofactor. -/
  absorbs : ∀ j, AlikeOn e A (fun a (k : Table (X a) × Table (X a)) => k.2 ∈ (B a).cof j)
    (fun a k => law ((B a).blk j k.1)) fun a k => law fun ξ => (B a).blk j k.1 ξ + k.1 * k.2
  /-- Beside a uniform mark, a known summand of the argument goes unnoticed. -/
  translates : ∀ j, AlikeOn e A (fun a t => t ∈ onPart (B a).C j)
    (fun a t => law fun p : (B a).mark × (B a).Coins j => (B a).blk j (p.1 + t) p.2)
    fun a _ => law fun p : (B a).mark × (B a).Coins j => (B a).blk j p.1 p.2

namespace SecureNoise
open Compression
variable (h : SecureNoise e B A)
include h

omit [∀ a, Finite (K a)] in
theorem points : Unif.Listed e fun a => X a → F2 := h.coords.tables h.few

omit [∀ a, Finite (K a)] in
/-- The rows, or the columns, can be listed, and the indicator of a set of them is computed. -/
theorem lines {T : ∀ a, Finset (X a)} (hT : PTime e T) : Unif.Listed e (fun a => T a → F2) ∧
    PTime (ext e fun a => Finset (T a → F2)) fun p => among (T p.1) p.2 :=
  have := h.points
  have listed := Unif.Listed.coeFinset hT
  ⟨listed.tables (h.few.two_pow_of_le fun _ => Fintype.card_subtype_le _), by unfold among; ptime⟩

/-- The two noises absorb uniform multiples of their arguments. -/
theorem floods : AlikeOn e A (fun a (_ : Table (X a) × Table (X a)) => True) (fun a l => law (noises (B a) l))
    fun a l => law (flood (B a) l) := by
  have points := h.points
  obtain ⟨_, _⟩ := Fin.forall_fin_two.1 h.cofactors
  obtain ⟨_, _⟩ := Fin.forall_fin_two.1 h.coins
  obtain ⟨_, _⟩ := Fin.forall_fin_two.1 h.time
  -- For fixed cofactors, each noise absorbs its own multiple, while the reduction draws the other noise.
  have first : AlikeOn e A (fun a (_ : (Table (X a) × Table (X a)) × (B a).cof 0 × (B a).cof 1) => True)
      (fun a k => law (noises (B a) k.1)) fun a k => law fun ξ : (B a).Coins 0 × (B a).Coins 1 =>
        (B a).blk 0 k.1.1 ξ.1 + k.1.1 * k.2.1 + (B a).blk 1 k.1.2 ξ.2 := by
    refine (h.absorbs 0).step points (fun a => (B a).Coins 1) (fun _ k _ => (k.1.1, k.2.1))
      (fun a k => (B a).blk 1 k.1.2) (fun _ k _ _ => k.2.1.2) ?_ ?_ <;>
    exact fun _ _ => (law_prod' _).trans (Law.bind_congr _ fun _ => law_congr fun _ => add_comm ..)
  have both := first.trans (π := fun a k => law fun ξ => flood (B a) k.1 (k.2, ξ)) <|
    (h.absorbs 1).step points (fun a => (B a).Coins 0) (fun _ k _ => (k.1.2, k.2.2))
      (fun a k ξ => (B a).blk 0 k.1.1 ξ + k.1.1 * k.2.1) (fun _ k _ _ => k.2.2.2) (fun _ _ => law_prod _)
      fun _ _ => (law_prod _).trans (Law.bind_congr _ fun _ => law_congr fun _ => by dsimp only [flood, noises]; ring)
  exact both.step points (fun a => (B a).cof 0 × (B a).cof 1) (fun _ l η => (l, η)) (fun _ _ _ => 0)
    (fun _ _ _ _ => trivial) (fun _ _ => by simp only [law_map, zero_add, Law.bind_const])
    fun _ _ => by simp only [law_map, zero_add]; exact law_prod _

section Moves
variable {P : ∀ a, W.Shape (ι a)} (hι : Unif.Listed e ι)
  (body : PTime (ext e fun a => Mixture (X a) (ι a) × Table (X a) × Guesses (B a) (ι a)) fun p =>
    mixedBody (B p.1) (P p.1) p.2.1 p.2.2.1 p.2.2.2)
include hι body

/-- Two hybrids look alike if they are equal once they are flooded. -/
theorem exchange : AlikeOn e A
    (fun a (k : Mixture (X a) (ι a) × Mixture (X a) (ι a) × Table (X a) × Table (X a)) =>
      flooded (B a) (P a) k.1 k.2.2.1 k.2.2.2 = flooded (B a) (P a) k.2.1 k.2.2.1 k.2.2.2)
    (fun a k => hybrid (B a) (P a) k.1 k.2.2.1 k.2.2.2) fun a k => hybrid (B a) (P a) k.2.1 k.2.2.1 k.2.2.2 := by
  have points := h.points
  have := h.marks
  have := h.guesses
  have absorb : AlikeOn e A (fun a (_ : Mixture (X a) (ι a) × Table (X a) × Table (X a)) => True)
      (fun a k => hybrid (B a) (P a) k.1 k.2.1 k.2.2) fun a k => flooded (B a) (P a) k.1 k.2.1 k.2.2 :=
    h.floods.step points (fun a => ((B a).mark × (B a).mark) × Guesses (B a) (ι a))
      (fun _ k q => (q.1.1 + k.2.1, q.1.2 + k.2.2)) (fun a k q => mixedBody (B a) (P a) k.1 q.1.1 q.2)
      (fun _ _ _ _ => trivial) (fun _ _ => hybrid_eq_noises ..) fun _ _ => rfl
  exact .trans (absorb.special (fun _ k => (k.1, k.2.2)) fun _ _ _ => ⟨trivial, rfl, rfl⟩)
    (absorb.symm.special (fun _ k => k.2) fun _ _ eq => ⟨trivial, eq, rfl⟩)

/-- A function of the column may be removed from the argument of the second noise. -/
theorem translate_second : AlikeOn e A
    (fun a (k : Mixture (X a) (ι a) × Table (X a) × Table (X a)) => k.2.2 ∈ Bl (B a).C)
    (fun a k => hybrid (B a) (P a) k.1 k.2.1 k.2.2) fun a k => hybrid (B a) (P a) k.1 k.2.1 0 := by
  have points := h.points
  obtain ⟨_, _, _, _⟩ := And.intro h.marks (And.intro h.guesses (And.intro (h.coins 0) (h.time 0)))
  exact (h.translates 1).step points (fun a => Guesses (B a) (ι a) × (B a).mark × (B a).Coins 0) (fun _ k _ => k.2.2)
    (fun a k q => mixedBody (B a) (P a) k.1 q.2.1 q.1 + (B a).blk 0 (q.2.1 + k.2.1) q.2.2) (fun _ _ _ ok => ok)
    (fun _ _ => hybrid_eq_second ..) fun _ _ => by simp only [hybrid_eq_second, add_zero]

/-- Between two rows, a function of the row may be removed from the argument of the first noise. -/
theorem translate_first : AlikeOn e A
    (fun a (k : TwoInputs (X a) (ι a) × Table (X a) × Table (X a)) => k.2.2 ∈ Bl (B a).Cᶜ)
    (fun a k => hybrid (B a) (P a) (k.1, k.2.1, 0) k.2.2 0) fun a k => hybrid (B a) (P a) (k.1, k.2.1, 0) 0 0 := by
  have points := h.points
  obtain ⟨_, _, _, _⟩ := And.intro h.marks (And.intro h.guesses (And.intro (h.coins 1) (h.time 1)))
  exact (h.translates 0).step points (fun a => Guesses (B a) (ι a) × (B a).mark × (B a).Coins 1) (fun _ k _ => k.2.2)
    (fun a k q => mixedBody (B a) (P a) (k.1, k.2.1, 0) 0 q.1 + (B a).blk 1 q.2.1 q.2.2) (fun _ _ _ ok => ok)
    (fun _ _ => hybrid_eq_first ..) fun _ _ => by simp only [hybrid_eq_first, add_zero]

variable (sp : ∀ a, (B a).Spaces)
include sp

/-- **Along a row,** one point at a time. The parameter consists of the inputs, the row, and the rows before it. -/
theorem along_row : AlikeOn e A
    (fun a (k : TwoInputs (X a) (ι a) × ((B a).C → F2) × Finset ((B a).C → F2)) =>
      SameOutput (B a) (P a) k.1 ∧ k.2.1 ∉ k.2.2)
    (fun a k => hybrid (B a) (P a) (k.1, among _ k.2.2, among (B a).Cᶜ .univ) (among _ {k.2.1}) 0)
    fun a k => hybrid (B a) (P a) (k.1, among _ k.2.2, among (B a).Cᶜ ∅) (among _ {k.2.1}) 0 := by
  obtain ⟨_, _, _⟩ := And.intro h.coords (And.intro h.points h.cut)
  obtain ⟨_, _⟩ := h.lines h.cut
  obtain ⟨columns, _⟩ := h.lines (T := fun a => (B a).Cᶜ) (by ptime)
  have column (a) (z : ↥(B a).Cᶜ → F2) : among _ {z} ∈ Bl (B a).C := by simpa using among_mem (B a).Cᶜ {z}
  have translate := h.translate_second hι body
  refine AlikeOn.chain (fun a (k : TwoInputs (X a) (ι a) × ((B a).C → F2) × Finset ((B a).C → F2)) U =>
    hybrid (B a) (P a) (k.1, among _ k.2.2, among (B a).Cᶜ U) (among _ {k.2.1}) 0) columns ?_
  -- Put the column into the second noise, change the input at the point, and take the column out again.
  exact .trans (.trans
    (translate.symm.special (fun _ k =>
        ((k.1.1, among _ k.1.2.2, among _ (insert k.2.1 k.2.2)), among _ {k.1.2.1}, among _ {k.2.1}))
      fun _ _ _ => ⟨column _ _, rfl, rfl⟩)
    ((h.exchange hι body).special (fun _ k => ((k.1.1, among _ k.1.2.2, among _ (insert k.2.1 k.2.2)),
        (k.1.1, among _ k.1.2.2, among _ k.2.2), among _ {k.1.2.1}, among _ {k.2.1}))
      fun a _ ok => ⟨flooded_point (sp a) ok.1.1 ok.1.2 ok.2, rfl, rfl⟩))
    (translate.special (fun _ k => ((k.1.1, among _ k.1.2.2, among _ k.2.2), among _ {k.1.2.1}, among _ {k.2.1}))
      fun _ _ _ => ⟨column _ _, rfl, rfl⟩)

/-- **One row** passes from the first input to the second. -/
theorem one_row : AlikeOn e A
    (fun a (k : TwoInputs (X a) (ι a) × ((B a).C → F2) × Finset ((B a).C → F2)) =>
      SameOutput (B a) (P a) k.1 ∧ k.2.1 ∉ k.2.2)
    (fun a k => hybrid (B a) (P a) (k.1, among _ (insert k.2.1 k.2.2), 0) 0 0)
    fun a k => hybrid (B a) (P a) (k.1, among _ k.2.2, 0) 0 0 := by
  have := h.points
  obtain ⟨_, _⟩ := h.lines h.cut
  have translate := h.translate_first hι body
  -- Put the row into the first noise, replace its indicator by the mark, walk along it, and take it out again.
  exact .trans (.trans
    (translate.symm.special (fun _ k => (k.1, among _ (insert k.2.1 k.2.2), among _ {k.2.1}))
      fun _ _ _ => ⟨among_mem _ _, rfl, rfl⟩)
    ((h.exchange hι body).special
      (fun _ k => ((k.1, among _ (insert k.2.1 k.2.2), 0), (k.1, among _ k.2.2, 1), among _ {k.2.1}, 0))
      fun a _ ok => ⟨by rw [among_insert ok.2]; exact flooded_row (sp a) ok.1 .., rfl, by rw [among_univ]⟩))
    ((h.along_row hι body sp).trans (translate.special (fun _ k => (k.1, among _ k.2.2, among _ {k.2.1}))
      fun _ _ _ => ⟨among_mem _ _, by rw [among_empty], rfl⟩))

end Moves

/-- **Proposition 20.2, first part.** No algorithm finds two inputs with the same output whose encodings it can tell
apart on the public set. -/
theorem hides_input (sp : ∀ a, (B a).Spaces) {P : ∀ a, W.Shape (ι a)} (hι : Unif.Listed e ι)
    (coef : PTime e fun a => (P a).coef) (out : PTime e fun a => (P a).out) :
    AlikeOn e A (fun a => SameOutput (B a) (P a)) (fun a v => law ((B a).text (P a) v.1))
      fun a v => law ((B a).text (P a) v.2) := by
  have := h.points
  have rows := AlikeOn.chain (c := fun a => SameOutput (B a) (P a))
    (fun a v U => hybrid (B a) (P a) (v, among (B a).C U, 0) 0 0) (h.lines h.cut).1
    (h.one_row hι (by unfold mixedBody W.Shape.body W.Shape.gate; ptime) sp)
  exact rows.symm.special (fun _ v => v) fun _ _ ok =>
    ⟨ok, law_congr fun _ => by simp [mixedBody, NoiseSystem.text, among_empty],
      law_congr fun _ => by simp [mixedBody, NoiseSystem.text, among_univ, ← add_assoc, Table.add_self]⟩

end SecureNoise
end NoAdvice
