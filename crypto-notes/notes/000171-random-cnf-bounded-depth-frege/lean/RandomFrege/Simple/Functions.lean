import RandomFrege.Simple.Events
import RandomFrege.Stacks.Predictors
/-!
# Simple functions (Definition 9.1)

A simple function may take quasipolynomially many values here, where the paper allows polynomially many. Then a short
list is itself the value of a simple function, and does not have to be encoded by bits.
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {ι ι' : Type*} {α β : ι → Type}

/-- The functions take quasipolynomially many values, and the events `F x = u` are simple. -/
structure SimpleFun (Φ : ι → SparseCNF κ) (F : ∀ i, Point (Φ i).Var → α i) : Prop where
  range : ∃ R : ∀ i, Finset (α i), Quasipoly Φ (fun i => #(R i)) ∧ ∀ i x, F i x ∈ R i
  eq : SimpleIn Φ fun i u x => F i x = u

variable {Φ : ι → SparseCNF κ}

namespace SimpleFun
variable {F F' : ∀ i, Point (Φ i).Var → α i}

theorem reindex (h : SimpleFun Φ F) (f : ι' → ι) : SimpleFun (fun j => Φ (f j)) fun j x => F (f j) x :=
  let ⟨R, size, mem⟩ := h.range
  ⟨⟨fun j => R (f j), size.reindex f, fun j => mem (f j)⟩, Simple.reindex h.eq fun p : Σ j, α (f j) => ⟨f p.1, p.2⟩⟩

theorem congr (h : SimpleFun Φ F) (same : ∀ i x, F' i x = F i x) : SimpleFun Φ F' :=
  (show F' = F from funext fun i => funext (same i)) ▸ h

theorem const {u : ∀ i, α i} : SimpleFun Φ fun i _ => u i := ⟨⟨fun i => {u i}, .const 1, by simp⟩, .const⟩

/-- Any property of the value is a simple event. -/
theorem test (h : SimpleFun Φ F) (P : ∀ i, α i → Prop) : Simple Φ fun i x => P i (F i x) :=
  let ⟨_, size, mem⟩ := h.range
  (Simple.exists_mem (P := fun i u x => F i x = u ∧ P i u) size (.and h.eq .const)).congr fun i x =>
    ⟨fun holds => ⟨_, mem i x, rfl, holds⟩, fun ⟨_, _, eq, holds⟩ => eq ▸ holds⟩

/-- The value may choose which simple function to apply next. -/
theorem bind (h : SimpleFun Φ F) (G : ∀ i, α i → Point (Φ i).Var → β i)
    (hG : SimpleFun (fun p : Σ i, α i => Φ p.1) fun p x => G p.1 p.2 x) : SimpleFun Φ fun i x => G i (F i x) x := by
  classical
  obtain ⟨R, size, mem⟩ := h.range
  obtain ⟨R', ⟨c, size'⟩, mem'⟩ := hG.range
  refine ⟨⟨fun i => (R i).biUnion fun u => R' ⟨i, u⟩,
    (size.mul (Polylog.width.pow c).two_pow).mono fun i => card_biUnion_le_card_mul _ _ _ fun u _ => size' ⟨i, u⟩,
    fun i x => mem_biUnion.2 ⟨_, mem i x, mem' ⟨i, _⟩ x⟩⟩, ?_⟩
  have through : SimpleIn Φ fun i v x => ∃ u ∈ R i, F i x = u ∧ G i u x = v :=
    .exists_mem (size.reindex _) (.and (h.reindex fun p : Σ i, β i => p.1).eq
      (Simple.reindex hG.eq fun p : Σ p : Σ i, β i, α p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩))
  exact Simple.congr through fun p x => ⟨fun eq => ⟨_, mem p.1 x, rfl, eq⟩, by rintro ⟨_, -, rfl, eq⟩; exact eq⟩

theorem map (h : SimpleFun Φ F) (φ : ∀ i, α i → β i) : SimpleFun Φ fun i x => φ i (F i x) :=
  h.bind (fun i u _ => φ i u) .const

theorem pair {G : ∀ i, Point (Φ i).Var → β i} (h : SimpleFun Φ F) (hG : SimpleFun Φ G) :
    SimpleFun Φ fun i x => (F i x, G i x) :=
  h.bind (fun i u x => (u, G i x)) ((hG.reindex fun p : Σ i, α i => p.1).map fun p v => (p.2, v))

theorem of_bool {F : ∀ i, Point (Φ i).Var → Bool} (h : Simple Φ fun i x => F i x = true) : SimpleFun Φ F := by
  have both : SimpleIn Φ fun i (b : Bool) x => (b = true ∧ F i x = true) ∨ (b = false ∧ ¬ F i x = true) :=
    .or (.and .const (h.reindex _)) (.and .const (h.not.reindex _))
  exact ⟨⟨fun _ => univ, .const _, fun _ _ => mem_univ _⟩, Simple.congr both (by rintro ⟨i, _ | _⟩ <;> simp)⟩

/-- A set of polylogarithmic size with simple membership. -/
theorem of_mem [∀ i, Fintype (α i)] {W : ∀ i, Point (Φ i).Var → Finset (α i)} {w : ι → ℕ}
    (size : Quasipoly Φ fun i => Fintype.card (α i)) (hw : Polylog Φ w) (short : ∀ i x, #(W i x) ≤ w i)
    (h : SimpleIn Φ fun i u x => u ∈ W i x) : SimpleFun Φ W := by
  have mem := Simple.reindex h fun p : Σ p : Σ i, Finset (α i), α p.1 => ⟨p.1.1, p.2⟩
  have both : SimpleIn Φ fun i (T : Finset (α i)) x => ∀ u, (u ∈ W i x → u ∈ T) ∧ (u ∈ T → u ∈ W i x) :=
    .all (size.reindex _) (.and (.imp mem .const) (.imp .const mem))
  exact ⟨⟨_, size.subsets hw, by simpa⟩, Simple.congr both fun p x => by simp only [Finset.ext_iff, ← iff_def]⟩

/-- The position of the first member of a list that has a simple property. -/
theorem findIdx {l : ∀ i, List (α i)} (p : ∀ i, α i → Point (Φ i).Var → Bool) (size : Quasipoly Φ fun i => (l i).length)
    (h : SimpleIn Φ fun i (j : Fin (l i).length) x => p i ((l i).get j) x = true) :
    SimpleFun Φ fun i x => (l i).findIdx (p i · x) := by
  have after (n : ℕ → ℕ) : SimpleIn Φ fun i u x => n u ≤ (l i).findIdx (p i · x) := by
    have scan : SimpleIn Φ fun i u x =>
        n u ≤ (l i).length ∧ ∀ j : Fin (l i).length, j < n u → ¬ p i ((l i).get j) x = true :=
      .and .const (.all (by simpa using size.reindex _) (.imp .const
        (Simple.reindex h fun p : Σ p : Σ _ : ι, ℕ, Fin (l p.1).length => ⟨p.1.1, p.2⟩).not))
    refine Simple.congr scan fun ⟨i, u⟩ x => ⟨fun le => ⟨le.trans List.findIdx_le_length, fun j lt => ?_⟩,
      fun ⟨le, fails⟩ => ?_⟩
    · simpa using List.not_of_lt_findIdx (lt.trans_le le)
    · exact not_lt.1 fun lt => fails ⟨_, lt.trans_le le⟩ lt (List.findIdx_getElem (p := (p i · x)))
  refine ⟨⟨fun i => Finset.range ((l i).length + 1), by simpa using size.add (.const 1),
    fun i x => mem_range.2 (Nat.lt_succ_of_le List.findIdx_le_length)⟩, ?_⟩
  exact (Simple.and (after (·)) (Simple.not (after (· + 1)))).congr fun p x => by dsimp only; omega

theorem firstSet {P : ∀ i, Finset (Φ i).Clause → Point (Φ i).Var → Prop} (h : SimpleIn Φ P) :
    SimpleFun Φ fun i x => firstSet fun J => P i J x := by
  classical
  let sets (i) := (subsetsUpTo κ.r (univ : Finset (Φ i).Clause)).toList
  have position := findIdx (Φ := Φ) (l := sets) (fun i J x => decide (P i J x))
    (by simpa [sets] using Quasipoly.clauses.subsets (.const κ.r))
    ((Simple.reindex h fun p : Σ i, Fin (sets i).length => ⟨p.1, (sets p.1).get p.2⟩).congr fun _ _ => decide_eq_true_iff)
  refine (position.map fun i n => (sets i)[n]?.getD ∅).congr fun i x => ?_
  rw [RandomFrege.firstSet, List.find?_eq_getElem?_findIdx]

/-- The event that a move changes a simple function. -/
theorem changes (h : SimpleFun Φ F) (μ : ∀ i, Move (Φ i)) : Simple Φ fun i x => F i ((μ i).act x) ≠ F i x :=
  let ⟨_, size, mem⟩ := h.range
  (Simple.exists_mem (P := fun i u x => F i x = u ∧ ¬ F i ((μ i).act x) = u) size
    (.and h.eq (Simple.move h.eq fun p => μ p.1).not)).congr fun i x => ⟨fun ne => ⟨_, mem i x, rfl, ne⟩,
      fun ⟨_, _, eq, ne⟩ => eq ▸ ne⟩

end SimpleFun
end RandomFrege
