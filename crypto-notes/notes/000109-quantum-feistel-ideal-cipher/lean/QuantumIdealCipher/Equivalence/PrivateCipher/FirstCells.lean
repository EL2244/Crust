import QuantumIdealCipher.Oracles.Soundness

/-! # Few entries need only the first cells of a table -/

noncomputable section
namespace QuantumIdealCipher
open Compressed
variable {σ : Shape} {s t k n : ℕ} {V : Type}

namespace Table

/-- The first `t` cells. -/
def front (le : t ≤ s) (T : Table σ s V) : Table σ t V :=
  ((fun i => T.1.1 (i.castLE le), fun i => T.1.2 (i.castLE le)), fun c => T.2 (c.1.castLE le, c.2))

/-- Replaces the first `t` cells. -/
def setFront (new : Table σ t V) (T : Table σ s V) : Table σ s V :=
  ((fun i => if lt : i < t then new.1.1 ⟨i, lt⟩ else T.1.1 i, fun i => if lt : i < t then new.1.2 ⟨i, lt⟩ else T.1.2 i),
    fun c => if lt : c.1 < t then new.2 (⟨c.1, lt⟩, c.2) else T.2 c)

@[simp] theorem front_setFront (le : t ≤ s) (new : Table σ t V) (T : Table σ s V) : (setFront new T).front le = new :=
  Prod.ext (Prod.ext (funext fun i => dite_eq_left i.2) (funext fun i => dite_eq_left i.2)) (funext fun c => dite_eq_left c.1.2)

theorem setFront_setFront (le : t ≤ s) (new : Table σ t V) (T : Table σ s V) :
    setFront (T.front le) (setFront new T) = T := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun c => ?_)
  all_goals
    simp only [setFront]
    split_ifs <;> rfl

variable [AddCommGroup V] {T : Table σ s V}

/-- The cell is empty, and holds nothing but its die and its spare words. -/
def Blank (T : Table σ s V) (i : Fin s) : Prop := T.1.1 i = none ∧ ∀ a, T.2 (i, σ.asked false a) = 0

theorem lt_of_cell (blank : ∀ i : Fin s, t ≤ i → T.Blank i) {i e} (full : T.cell i = some e) : i < t :=
  not_le.1 fun late => by simp [cell, (blank i late).1] at full

theorem content_front (le : t ≤ s) (blank : ∀ i : Fin s, t ≤ i → T.Blank i) : (T.front le).content = T.content := by
  ext e
  rw [mem_content, mem_content]
  exact ⟨fun ⟨i, full⟩ => ⟨_, full⟩, fun ⟨i, full⟩ => ⟨⟨i, lt_of_cell blank full⟩, full⟩⟩

theorem Filled.isBlank (h : T.Filled k) (fits : k ≤ t) (i : Fin s) (late : t ≤ i) : T.Blank i :=
  ⟨h.occupied.eq_none.2 (by omega), h.blank i (by omega)⟩

theorem Filled.front (h : T.Filled k) (fits : k ≤ t) (le : t ≤ s) : (T.front le).Filled k where
  fits := fits
  occupied _ := h.occupied _
  distinct _ _ e full full' := Fin.castLE_injective le (h.distinct _ _ e full full')
  die i := h.die (i.castLE le)
  blank i := h.blank (i.castLE le)

theorem Filled.of_front {le : t ≤ s} (h : (T.front le).Filled k) (blank : ∀ i : Fin s, t ≤ i → T.Blank i) :
    T.Filled k where
  fits := h.fits.trans le
  occupied i := (lt_or_ge i.val t).elim (fun early => h.occupied ⟨i, early⟩)
    fun late => iff_of_false (not_not.2 (blank i late).1) (not_lt.2 (h.fits.trans late))
  distinct i j e full full' :=
    have same := h.distinct ⟨i, Table.lt_of_cell blank full⟩ ⟨j, Table.lt_of_cell blank full'⟩ e full full'
    Fin.ext (Fin.mk.inj same)
  die i used := h.die ⟨i, used.trans_le h.fits⟩ used
  blank i unused := (lt_or_ge i.val t).elim (fun early => h.blank ⟨i, early⟩ unused) fun late => (blank i late).2

end Table

/-- The registers of a compressed oracle between queries. -/
abbrev Table.atRest (T : Table σ s (Word n)) : Memory σ s n := ((T.1, none), T.2)

open Classical in
/-- A state with few entries lives in the first cells, while the others stay blank. -/
theorem Compressed.rep_front (le : t ≤ s) {φ : SetState σ n} (small : ∀ I, t < I.card → φ I = 0)
    (T : Table σ s (Word n)) :
    rep φ T.atRest = if ∀ i : Fin s, t ≤ i → T.Blank i then rep φ (T.front le).atRest else 0 := by
  by_cases filled : ∃ k ≤ t, T.Filled k
  · obtain ⟨k, fits, filled⟩ := filled
    rw [ite_eq_left (filled.isBlank fits), rep, rep, ite_eq_left ⟨rfl, k, filled⟩, ite_eq_left ⟨rfl, k, filled.front fits le⟩]
    exact congrArg φ (Table.content_front le (filled.isBlank fits)).symm
  have whole : rep φ T.atRest = 0 := ite_eq_right_iff.2 fun ⟨_, k, h⟩ =>
    small _ (h.card_content ▸ not_le.1 fun fits => filled ⟨k, fits, h⟩)
  exact whole.trans (ite_eq_right_iff.2 fun blank => ite_eq_right fun ⟨_, k, h⟩ =>
    filled ⟨k, h.fits, Table.Filled.of_front (le := le) h blank⟩).symm

/-- On a state with at most `k` entries, a query needs only `k + 1` cells. -/
theorem Compressed.respond_small (lt : k < s) (z : Point σ (Word n)) {φ : σ.Block (Word n) → SetState σ n}
    (small : AtMost k φ) : respond (k + 1) z φ = respond s z φ := by
  funext y I
  by_cases inner : InBlock (k + 1) z I
  · obtain ⟨J, c, hJ, fits, rfl⟩ := inner
    simp only [respond, lookup, compress_extended hJ fits, blockwise_extended hJ fits,
      compress_extended hJ (fits.trans_le lt), blockwise_extended hJ (fits.trans_le lt)]
  rw [respond, compress_outside inner, compress_outside inner]
  by_cases outer : InBlock s z I
  · obtain ⟨J, c, hJ, fits, rfl⟩ := outer
    have zero (y c') : φ y (extended z J c') = 0 :=
      small y _ ((not_lt.1 fun fits => inner ⟨J, c, hJ, fits, rfl⟩).trans (card_extended z J c').1)
    simp only [respond, compress_extended hJ fits, zero, reflect_zero]
  · simp only [respond, lookup, compress_outside outer, blockwise_outside inner, blockwise_outside outer]

end QuantumIdealCipher
