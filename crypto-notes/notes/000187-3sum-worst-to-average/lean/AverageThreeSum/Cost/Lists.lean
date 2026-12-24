import AverageThreeSum.Cost.Exponents
import AverageThreeSum.Method.Collect

/-!
# The cost of algorithms that output lists

In the calculus of the companion note 000076, `Fast a f` and `Samples a A` say that a deterministic or a randomized map has
cost `N ^ (a + o(1))`, and `Local f` that each word of the output has cost `N ^ o(1)`. Here we add maps whose value is a
set.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles

variable [Scale] [Model] {I J K X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (J N)]
  [∀ N, Stored (K N)] {a b c s t : ℝ} {A : ∀ N, X N → Law (Set (J N))}

/-- An algorithm of cost `N ^ (a + o(1))` prints a list, and `A` is the law of the set of its entries. -/
structure Prints (a : ℝ) (A : ∀ N, X N → Law (Set (J N))) : Prop where
  list : ∃ (length : ℕ → ℕ) (B : ∀ N, X N → Law (Fin (length N) → Option (J N))),
    Param length ∧ Grows length a ∧ Samples a B ∧ ∀ N x, (B N x).map entries = A N x

namespace Prints

theorem input : Prints a A → Sized X a | ⟨_, _, _, _, h, _⟩ => h.input

theorem nonneg (h : Prints a A) : 0 ≤ a := h.input.nonneg

theorem of_eq {A' : ∀ N, X N → Law (Set (J N))} (h : Prints a A) (eq : ∀ N x, A N x = A' N x) : Prints a A' := by
  rwa [show A = A' from funext fun N => funext (eq N)] at h

/-- Prepare the input by a fast map. -/
theorem comp {u : ∀ N, Y N → X N} (h : Prints a A) (hu : Fast a u) : Prints a fun N y => A N (u N y) :=
  let ⟨length, _, param, grows, cost, same⟩ := h
  ⟨length, _, param, grows, cost.comp hu, fun N y => same N (u N y)⟩

/-- Draw from `f`, and go on with the input and the result. -/
protected theorem bind {f : ∀ N, X N → Law (Y N)} {k : ∀ N, X N → Y N → Law (Set (J N))} (hf : Samples a f)
    (h : Prints a fun N (p : X N × Y N) => k N p.1 p.2) : Prints a fun N x => (f N x).bind (k N x) :=
  let ⟨length, B, param, grows, cost, same⟩ := h
  ⟨length, _, param, grows, hf.bind (k := fun N x y => B N (x, y)) cost, fun N x => by simp only [Law.bind_map, same]⟩

/-- Draw a uniform element, and go on. -/
theorem draw [∀ N, Finite (Y N)] [∀ N, Nonempty (Y N)] [Drawable Y t] [Sized X s]
    {k : ∀ N, X N → Y N → Law (Set (J N))} (h : Prints a fun N (p : X N × Y N) => k N p.1 p.2)
    (le : max s t ≤ a := by exponents) : Prints a fun N x => (unif (Y N)).bind (k N x) := .bind (.unif le) h

/-- Apply a local map to each entry of the list. -/
theorem image (h : Prints a A) (g : ∀ N, X N → J N → K N) [Sized K t]
    (hg : Local fun N (p : X N × J N) => g N p.1 p.2 := by locality) (le : t ≤ 0 := by exponents) :
    Prints a fun N x => (A N x).map (Set.image (g N x)) := by
  obtain ⟨length, B, param, grows, cost, same⟩ := h
  refine ⟨length, _, param, grows, cost.step fun N x list i => (list i).map fun j => g N x j, fun N x => ?_⟩
  rw [← same, Law.map_map, Law.map_map]
  refine Law.map_congr _ fun list => Set.ext fun k => ?_
  simp only [entries, Set.mem_ofPred_eq, Option.map_eq_some_iff, Set.mem_image]
  exact ⟨fun ⟨i, j, entry, eq⟩ => ⟨j, ⟨i, entry⟩, eq⟩, fun ⟨j, ⟨i, entry⟩, eq⟩ => ⟨i, j, entry, eq⟩⟩

variable [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [places : Count I c] [Sized J t]

/-- The places of a list may be numbered in any way. -/
theorem of_samples {B : ∀ N, X N → Law (I N → Option (J N))} (h : Samples a B) (le : c + t ≤ a := by exponents) :
    Prints a fun N x => (B N x).map entries := by
  have := Sized.nonneg ‹Sized J t›
  refine ⟨fun N => count (I N), _, Index.param, places.grows.mono,
    h.step fun N _ list (i : Fin (count (I N))) => list (number.symm i), fun N x => ?_⟩
  rw [Law.map_map]
  exact Law.map_congr _ fun list => Set.ext fun j =>
    (number (J := I N)).symm.surjective.exists (p := (list · = some j)).symm

/-- Call `A` on every entry of a table, and collect the lists. -/
theorem each [∀ N, Finite (I N)] {u : ∀ N, Y N → I N → X N} (hu : Fast a u) (h : Prints b A)
    (le : c + b + t ≤ a := by exponents) : Prints a fun N y => collect fun i => A N (u N y i) := by
  obtain ⟨length, B, _, _, cost, same⟩ := h
  have := Sized.nonneg ‹Sized J t›
  have joined := (Samples.each hu cost).step fun N _ lists (i : I N × Fin (length N)) => lists i.1 i.2
  refine (of_samples joined).of_eq fun N y => ?_
  simp only [collect, ← same, Law.pi_map, Law.map_map]
  exact Law.map_congr _ fun lists => Set.ext fun j => by simp [entries]

end Prints
end AverageThreeSum
