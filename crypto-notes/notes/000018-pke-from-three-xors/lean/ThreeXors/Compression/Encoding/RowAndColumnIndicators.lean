import ThreeXors.Compression.Encoding.ChangingOnePoint

/-! # Indicators of sets of rows and columns

The hybrids in the proof of Theorem 13.5 are described by the indicators [A₁] and [A₂] of the rows and of the columns
that have been switched so far. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {X : Type}

/-- The indicator of a set `U` of rows, where the row of a point is its restriction to the coordinates `T`. -/
def among (T : Finset X) (U : Finset (T → F2)) : Table X :=
  fun x => if (fun c : T => x c) ∈ U then 1 else 0

/-- The indicator depends only on the coordinates in `T`. -/
theorem among_mem [Fintype X] [DecidableEq X] (T : Finset X) (U : Finset (T → F2)) :
    among T U ∈ Bl Tᶜ := fun x x' h => by
  have : (fun c : T => x c) = fun c : T => x' c := funext fun c => h c (by simp)
  simp only [among, this]

theorem among_insert {T : Finset X} {U : Finset (T → F2)} {z : T → F2} (h : z ∉ U) :
    among T (insert z U) = among T U + among T {z} := funext fun x => by
  by_cases hx : (fun c : T => x c) = z <;> simp [among, hx, h]

theorem among_single [Fintype X] [DecidableEq X] (T : Finset X) (y : X → F2) :
    among T {fun c : T => y c} = agree T y :=
  funext fun _ => if_congr (by simp [funext_iff]) rfl rfl

/-- The indicator vanishes on a row that is not in the set. -/
theorem among_eq_zero {T : Finset X} {U : Finset (T → F2)} {y : X → F2} (h : (fun c : T => y c) ∉ U)
    (x : X → F2) (hx : ∀ c ∈ T, x c = y c) : among T U x = 0 :=
  ite_eq_right ((funext fun c : T => hx c c.2 : (fun c : T => x c) = fun c : T => y c) ▸ h)

theorem among_empty (T : Finset X) : among T ∅ = 0 := funext fun _ => by simp [among]
theorem among_univ [DecidableEq X] (T : Finset X) : among T Finset.univ = 1 := funext fun _ => by simp [among]

/-- Every row meets every column. -/
theorem exists_restrict_eq [Fintype X] [DecidableEq X] {T : Finset X} (z₀ : T → F2) (z₁ : ↥Tᶜ → F2) :
    ∃ y : X → F2, (z₀ = fun c : T => y c) ∧ z₁ = fun c : ↥Tᶜ => y c :=
  ⟨fun c => if h : c ∈ T then z₀ ⟨c, h⟩ else z₁ ⟨c, Finset.mem_compl.2 h⟩, funext fun c => by simp,
    funext fun c => by simp [Finset.mem_compl.1 c.2]⟩

end Pke.Keys.W
