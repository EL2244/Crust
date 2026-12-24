import NoAdvice.Pads.FewerFactors

/-! # Laying a generator out on the cube

A point of the cube is read as an address, one block for each player, and a row. The address lies in the moving window
`Z 1`, block l in the moving window `D l`, and the row is all the rest. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Chart
open Pke Pke.Keys Pke.BiasedNoise.Node Unif Finset

variable {n f : ℕ} {Pl : Type} [Fintype Pl] (D : Pl → V n → Finset (Fin n)) (Z : Fin 2 → V n → Finset (Fin n))
  (place : Fin n → Fin f)

def address (x : V n) : V n := fun c => if c ∈ Z 1 x then x c else 0
def block (x : V n) (l : Pl) : V f := fun j => ∑ c ∈ D l x, if place c = j then x c else 0
def row (x : V n) : V n := fun c => if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c

/-- The windows D lie in P, the windows Z lie in P', and both are determined by coordinates outside P, P' and G. -/
structure Fits (P P' G : Finset (Fin n)) : Prop where
  blocks : IsRule (P ∪ P' ∪ G)ᶜ P D
  addresses : IsRule (P ∪ P' ∪ G)ᶜ P' Z
  apart : Disjoint P P'
  spare : Disjoint (P ∪ P') G
  places : ∀ c ∈ P, ∀ c' ∈ P, place c = place c' → c = c'

variable {D Z place} {P P' G : Finset (Fin n)} (h : Fits D Z place P P' G) {x x' : V n} {W : Finset (Fin n)}
include h

/-- A change inside W leaves alone every part that W does not meet. -/
theorem Fits.change (sub : W ⊆ P ∪ P' ∪ G) (same : ∀ c ∉ W, x c = x' c) :
    (Disjoint (Z 1 x) W → address Z x = address Z x') ∧
    (∀ l, Disjoint (D l x) W → block D place x l = block D place x' l) ∧
    ((∀ c ∈ W, c ∈ Z 1 x ∨ ∃ l, c ∈ D l x) → row D Z x = row D Z x') := by
  have outside : ∀ c ∈ (P ∪ P' ∪ G)ᶜ, x' c = x c := fun c mem => (same c (mt (@sub c) (mem_compl.1 mem))).symm
  have sameD (l) := h.blocks.reads l x' x outside
  have sameZ := h.addresses.reads 1 x' x outside
  refine ⟨fun apart => funext fun c => ?_, fun l apart => funext fun j => ?_, fun inside => funext fun c => ?_⟩
  · simp only [address, sameZ]
    exact ite_congr rfl (fun mem => same c (disjoint_left.1 apart mem)) fun _ => rfl
  · simp only [block, sameD]
    exact sum_congr rfl fun c mem => by rw [same c (disjoint_left.1 apart mem)]
  · simp only [row, sameZ, sameD]
    exact ite_congr rfl (fun _ => rfl) fun out => same c (mt (inside c) out)

/-- A change inside the window of player l alters only block l. -/
theorem Fits.in_block (l : Pl) (same : ∀ c ∉ D l x, x c = x' c) : address Z x = address Z x' ∧ row D Z x = row D Z x' ∧
    ∀ l' ≠ l, block D place x l' = block D place x' l' :=
  let ⟨a, b, r⟩ := h.change ((h.blocks.subset l x).trans (subset_union_left.trans subset_union_left)) same
  ⟨a (h.apart.symm.mono (h.addresses.subset ..) (h.blocks.subset ..)), r fun _ mem => .inr ⟨l, mem⟩,
    fun l' ne => b l' (h.blocks.disjoint x l' l ne)⟩

/-- A change inside `Z 0` alters only the row, and one inside `Z 1` only the address. -/
theorem Fits.in_window (i : Fin 2) (same : ∀ c ∉ Z i x, x c = x' c) : block D place x = block D place x' ∧
    (i = 0 → address Z x = address Z x') ∧ (i = 1 → row D Z x = row D Z x') :=
  let ⟨a, b, r⟩ := h.change ((h.addresses.subset i x).trans (subset_union_right.trans subset_union_left)) same
  ⟨funext fun l => b l (h.apart.mono (h.blocks.subset ..) (h.addresses.subset ..)),
    fun eq => a (h.addresses.disjoint x 1 i (by simp [eq])), fun eq => r fun _ mem => .inl (eq ▸ mem)⟩

/-- A change inside G alters only the row. -/
theorem Fits.in_spare (same : ∀ c ∉ G, x c = x' c) : address Z x = address Z x' ∧ block D place x = block D place x' :=
  let ⟨a, b, _⟩ := h.change subset_union_right same
  ⟨a (h.spare.mono_left ((h.addresses.subset ..).trans subset_union_right)),
    funext fun l => b l (h.spare.mono_left ((h.blocks.subset ..).trans subset_union_left))⟩

/-- The three parts determine the point. -/
theorem Fits.ext (addresses : address Z x = address Z x') (blocks : block D place x = block D place x')
    (rows : row D Z x = row D Z x') : x = x' := by
  have outside : ∀ c ∈ (P ∪ P' ∪ G)ᶜ, x' c = x c := fun c mem => by
    simp only [mem_compl, mem_union, not_or] at mem
    have read (x) : row D Z x c = x c := ite_eq_right fun inside => inside.elim
      (fun inside => mem.1.2 (h.addresses.subset _ _ inside)) fun ⟨_, inside⟩ => mem.1.1 (h.blocks.subset _ _ inside)
    rw [← read x, rows, read]
  have sameD (l) := h.blocks.reads l x' x outside
  have sameZ := h.addresses.reads 1 x' x outside
  have read (x l c) (mem : c ∈ D l x) : block D place x l (place c) = x c :=
    (sum_eq_single_of_mem c mem fun c' mem' ne =>
      ite_eq_right fun eq => ne (h.places _ (h.blocks.subset _ _ mem') _ (h.blocks.subset _ _ mem) eq)).trans (ite_eq_left rfl)
  funext c
  by_cases mem : c ∈ Z 1 x
  · simpa [address, sameZ, mem] using congrFun addresses c
  by_cases some : ∃ l, c ∈ D l x
  · obtain ⟨l, mem⟩ := some
    rw [← read x l c mem, blocks, read x' l c (sameD l ▸ mem)]
  · simpa only [row, sameZ, sameD, mem, some, or_self, ite_false] using congrFun rows c

end NoAdvice.Chart
