import OilAndVinegar.Mosaic.TimeRules

/-!
# The pattern and the noise take polynomial time

So do the images and the cross terms, which the reduction has to compute.
-/

-- The index types are long products, and so are the instances that say how they are written down.
set_option synthInstance.maxSize 1024

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity

variable {F : Type} [Field F] [Coded F] {m Q : ℕ} {d z D s t : ℕ → ℕ}

/-- The sizes can be computed, and the dimensions of the two boxes are logarithmic. -/
structure SmallSizes (d z D s t : ℕ → ℕ) : Prop where
  d_computed : PTime enc d
  z_computed : PTime enc z
  D_computed : PTime enc D
  s_computed : PTime enc s
  t_computed : PTime enc t
  d_small : PBound enc fun n => 2 ^ d n
  D_small : PBound enc fun n => 2 ^ D n

/-- The choices of a family of designs can be made in polynomial time. -/
structure Tractable (design : ∀ n, Design F m (d n) (z n) Q (D n) (s n) (t n)) : Prop where
  sizes : SmallSizes d z D s t
  name : PTime enc fun n => (design n).name
  split : PTime enc fun n => (design n).split
  tall : PTime (ext enc fun n => Contribution F (m + 1) (d n) (s n) (t n)) fun p => (design p.1).tall p.2
  wide : PTime (ext enc fun n => Contribution F (m + 1) (d n) (s n) (t n)) fun p => (design p.1).wide p.2

variable (F m) in
/-- Such designs exist if there are enough code words for all the cells. -/
theorem exists_design [Fintype F] (sizes : SmallSizes d z D s t)
    (enough : ∀ n, Fintype.card (Cell Q (D n)) ≤ Real.exp (d n / 8)) :
    ∃ design : ∀ n, Design F m (d n) (z n) Q (D n) (s n) (t n), Tractable design := by
  have ⟨hd, hz, _, _, _, _, _⟩ := sizes
  obtain ⟨name, fast_name, far⟩ := exists_names (J := fun n => Cell Q (D n)) (by polytime) hd (by polytime) enough
  obtain ⟨split, fast_split, split_isLeft⟩ := exists_splittings hd hz (by polytime)
  obtain ⟨tall, wide, fast_tall, fast_wide, product⟩ := exists_factoring (F := F)
    (R := fun n => Fin (t n) × Box (m + 1) (d n)) (C := fun n => Fin 6 × Fin (s n) × Box (m + 1) (d n))
    (h := fun n => interferenceRank (m + 1) (d n) (s n) (t n)) (by polytime) (by polytime) (by polytime)
  exact ⟨fun n => ⟨name n, far n, split n, split_isLeft n, tall n, wide n, product n⟩, sizes, fast_name, fast_split,
    fast_tall, fast_wide⟩

namespace Tractable
variable {design : ∀ n, Design F m (d n) (z n) Q (D n) (s n) (t n)} (fast : Tractable design)
include fast

theorem pattern : PTime enc fun n => (design n).pattern := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.name, fast.split]

theorem keptRow : PTime enc fun n => (design n).keptRow := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.name, fast.split]

variable [Fintype F]

theorem keptImage :
    PTime (ext enc fun n => Cell Q (D n) × Operator F (Fin (s n)) (Fin (t n)) × Tiled F (Fin (s n)) (Box (m + 1) (d n)))
      fun p => (design p.1).keptImage p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.keptRow.unlam]

theorem A : PTime (ext enc fun n => Keys F Q (D n) (s n) (t n)) fun p => (design p.1).A p.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.keptRow.unlam, fast.name, fast.tall]

theorem B : PTime (ext enc fun n => Keys F Q (D n) (s n) (t n)) fun p => (design p.1).B p.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.keptRow.unlam, fast.name, fast.tall]

theorem Γ : PTime (ext enc fun n => Keys F Q (D n) (s n) (t n) × Tiled F (Fin (s n)) (Box (m + 1) (d n)))
    fun p => (design p.1).Γ p.2.1 p.2.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.keptRow.unlam, fast.name, fast.wide]

theorem H : PTime (ext enc fun n => Keys F Q (D n) (s n) (t n) × Tiled F (Fin (s n)) (Box (m + 1) (d n)))
    fun p => (design p.1).H p.2.1 p.2.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.keptRow.unlam, fast.name, fast.wide]

theorem noise : PTime (ext enc fun n => Keys F Q (D n) (s n) (t n) × Tiled F (Fin (s n)) (Box (m + 1) (d n)))
    fun p => (design p.1).noise p.2.1 p.2.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.A, fast.Γ, fast.H, fast.B]

theorem cross :
    PTime (ext enc fun n => Keys F Q (D n) (s n) (t n) × Tiled F (Fin (s n)) (Box (m + 1) (d n)) × Cell Q (D n))
      fun p => (design p.1).cross p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨⟩ := fast.sizes
  polytime [fast.A, fast.Γ, fast.H, fast.B]

end Tractable
end OilAndVinegar.Mosaic
