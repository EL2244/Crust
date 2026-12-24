import ShiftConjugacy.Obstruction.Readings
/-!
# Graphs whose vertices are numbers

A graph is a finite set of edges, of any type whose members have two ends and a name. This leaves room for edges that
are pairs of other edges. A path is read by ordering the edges first by their ends and then by their names.
-/
namespace ShiftConjugacy.SignGyration
open Finset SymbolicDynamics.FullShift

/-- A type of edges. Parallel edges have different names. -/
class Edges (E : Type) where
  src : E → ℕ
  tgt : E → ℕ
  name : E → ℕ
  ext : ∀ {e f}, src e = src f → tgt e = tgt f → name e = name f → e = f
  nonempty : Nonempty E

export Edges (src tgt name)

variable {E F : Type} [Edges E] [Edges F] {G : Finset E} {x : ℤ → E} {j : ℕ}

/-- The letter of an edge, when parallel edges are told apart by `naming`. Letters are ordered lexicographically. -/
def label (naming : E → ℕ) (e : E) : List ℕ := [src e, tgt e, naming e]

theorem label_injective : Function.Injective (label (name : E → ℕ)) := fun e f h => by
  simp only [label, List.cons.injEq] at h
  exact Edges.ext h.1 h.2.1 h.2.2.1

/-- A path is spelled by the letters of its edges. -/
def reading (naming : E → ℕ) (x : ℤ → E) : ℤ → List ℕ := fun s => label naming (x s)

/-- The two edges have the same ends. -/
def Parallel (e : E) (f : F) : Prop := src e = src f ∧ tgt e = tgt f

/-- `x` is a bi-infinite path in `G`. -/
def IsPath (G : Finset E) (x : ℤ → E) : Prop := ∀ s, x s ∈ G ∧ tgt (x s) = src (x (s + 1))

protected theorem IsPath.shift (h : IsPath G x) (i : ℤ) : IsPath G (shift i x) := fun s => by
  simpa only [shift_apply, add_assoc] using h (i + s)

/-- Any edges of a path may be replaced by parallel ones. -/
theorem IsPath.parallel {H : Finset F} {y : ℤ → F} (h : IsPath G x) (hy : ∀ s, y s ∈ H ∧ Parallel (y s) (x s)) :
    IsPath H y := fun s => ⟨(hy s).1, by rw [(hy s).2.2, (hy (s + 1)).2.1, (h s).2]⟩

theorem finite_cycles (G : Finset E) (j : ℕ) : {x | IsPath G x ∧ Period x j}.Finite :=
  .of_finite_image (f := fun x (s : Fin j) => x (s : ℕ))
    ((Set.Finite.pi' fun _ => G.finite_toSet).subset (by rintro _ ⟨x, hx, rfl⟩ s; exact (hx.1 _).1))
    fun _ hx _ hy e => hx.2.eq_of_forall_lt hy.2 fun s hs => congrFun e ⟨s, hs⟩

/-- The bi-infinite paths of least period `j`. -/
noncomputable def cycles (G : Finset E) (j : ℕ) : Finset (ℤ → E) := (finite_cycles G j).toFinset

theorem mem_cycles : x ∈ cycles G j ↔ IsPath G x ∧ Period x j := Set.Finite.mem_toFinset _

/-- A spelling of the paths that is injective and commutes with the shift is a reading of the periodic ones. -/
theorem reads_cycles {L : Type} {f : (ℤ → E) → ℤ → L} (map_shift : ∀ i x, f (shift i x) = shift i (f x))
    (inj : Set.InjOn f {x | IsPath G x}) (j : ℕ) : Reads j (cycles G j) f where
  period hx := (mem_cycles.1 hx).2
  closed hx i := mem_cycles.2 ⟨(mem_cycles.1 hx).1.shift i, (mem_cycles.1 hx).2.shift i⟩
  map_shift := map_shift
  inj hx hy := inj (mem_cycles.1 hx).1 (mem_cycles.1 hy).1

theorem reads_reading {n : E → ℕ} (hn : Set.InjOn (label n) G) (j : ℕ) : Reads j (cycles G j) (reading n) :=
  reads_cycles (fun _ _ => rfl) (fun _ hx _ hy e => funext fun s => hn (hx s).1 (hy s).1 (congrFun e s)) j

/-- The definition of `sign`, with the test for the order of words that Lean finds for this alphabet. -/
theorem sign_eq {α M : Type} [AddCommGroup M] (j : ℕ) (P : Finset (ℤ → α)) (f g : (ℤ → α) → ℤ → List ℕ) (w : M) :
    sign j P f g w = ∑ x ∈ bases j P f, ∑ y ∈ bases j P f,
      if necklace j (f x) < necklace j (f y) ∧ necklace j (g y) < necklace j (g x) then w else 0 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> rfl

end ShiftConjugacy.SignGyration
