import Choiceless.Model.Structures
import Choiceless.Tests.Programming.Loops
/-! A choiceless test of solvability with exponentially many objects. It builds all sets of atoms, and then tries all
assignments. An assignment is given by `p` sets, and the value of an unknown is the number of these that contain it. -/
namespace Choiceless.Tests
open Finset HF
noncomputable section

variable {τ : Vocabulary} {p : ℕ} [NeZero p] {A : Type}

/-- Add one atom to each set in `X`, in all possible ways, and start again from the empty set. -/
def grow (𝔄 : FinStructure τ) (X : HF 𝔄.Elem) : HF 𝔄.Elem :=
  set (insert 0 (X.elems.biUnion fun s => (atoms 𝔄).image fun a => set (insert a s.elems)))

theorem mem_grow {𝔄 : FinStructure τ} {i : ℕ} {y : HF 𝔄.Elem} :
    y ∈ ((grow 𝔄)^[i] 0).elems ↔ ∃ s ⊆ atoms 𝔄, s.card < i ∧ set s = y := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', grow]
    simp only [elems_set, mem_insert, mem_biUnion, mem_image, ih]
    constructor
    · rintro (rfl | ⟨_, ⟨s, sub, lt, rfl⟩, a, ha, rfl⟩)
      · exact ⟨∅, empty_subset _, by simp, rfl⟩
      · exact ⟨insert a s, insert_subset ha sub, by have := card_insert_le a s; omega, by rw [elems_set]⟩
    · rintro ⟨s, sub, lt, rfl⟩
      obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
      · exact .inl rfl
      · exact .inr ⟨_, ⟨s.erase a, (erase_subset ..).trans sub, by have := card_erase_lt_of_mem ha; omega, rfl⟩,
          a, sub ha, by rw [elems_set, insert_erase ha]⟩

/-- The set of all atoms is the last to appear. -/
theorem all_subsets {𝔄 : FinStructure τ} {i : ℕ} (h : set (atoms 𝔄) ∈ ((grow 𝔄)^[i] 0).elems) :
    ∀ s ⊆ atoms 𝔄, set s ∈ ((grow 𝔄)^[i] 0).elems := fun s sub =>
  let ⟨_, _, lt, e⟩ := mem_grow.1 h
  mem_grow.2 ⟨s, sub, (card_le_card sub).trans_lt (set_inj.1 e ▸ lt), rfl⟩

/-- The value that the sets `s` give to the unknown `u`. -/
def assigned (s : Fin p → HF A) (u : HF A) : ℕ := ∑ j, if u ∈ (s j).elems then 1 else 0

open Classical in
/-- The left-hand side of the equation `q`. -/
def leftSide (𝔄 : FinStructure (linear p)) (s : Fin p → HF 𝔄.Elem) (q : HF 𝔄.Elem) : ℕ :=
  ∑ u ∈ atoms 𝔄, (∑ γ, if Related 𝔄 (.coeff γ) ![q, u] then γ.1.val else 0) * assigned s u

/-- Some sets in `X` give a solution. -/
def HasSolution (𝔄 : FinStructure (linear p)) (X : HF 𝔄.Elem) : Prop :=
  ∃ s : Fin p → HF 𝔄.Elem, (∀ j, s j ∈ X.elems) ∧
    ∀ q ∈ atoms 𝔄, ∀ γ, Related 𝔄 (.rhs γ) (fun _ => q) → (leftSide 𝔄 s q : ZMod p) = γ

theorem expressible_hasSolution : ExpressibleProp fun (𝔄 : FinStructure (linear p)) α => HasSolution 𝔄 (α ()) := by
  unfold HasSolution leftSide assigned
  express []
  exacts [.related (τ := linear p) fun _ => .var none, .related₂ (τ := linear p) (.var (some none)) (.var none)]

variable (L : LinearSystem p)

theorem related_rhs (x : L.toStructure.Elem) (γ : ZMod p) :
    Related L.toStructure (.rhs γ) (fun _ => atom x) ↔ ∃ q, x = .inr q ∧ L.rhs q = γ :=
  related_atom (𝔄 := L.toStructure) (R := .rhs γ) (a := fun _ => x)

theorem related_coeff (q : L.Equation) (y : L.toStructure.Elem) (γ : {γ : ZMod p // γ ≠ 0}) :
    Related L.toStructure (.coeff γ) ![atom (.inr q), atom y] ↔ ∃ u, y = .inl u ∧ L.coeff q u = γ :=
  (related_pair (𝔄 := L.toStructure)).trans ⟨fun ⟨_, u, rfl, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨q, u, rfl, h⟩⟩

theorem leftSide_eq (s : Fin p → HF L.toStructure.Elem) (q : L.Equation) :
    (leftSide L.toStructure s (atom (.inr q)) : ZMod p) = ∑ u, L.coeff q u * assigned s (atom (.inl u)) := by
  have coeff (c : ZMod p) : (∑ γ : {γ : ZMod p // γ ≠ 0}, if c = γ then γ.1 else 0) = c := by
    by_cases h : c = 0
    · exact (sum_eq_zero fun γ _ => ite_eq_right fun e => γ.2 (e ▸ h)).trans h.symm
    · exact (Fintype.sum_eq_single ⟨c, h⟩ fun γ ne => ite_eq_right fun e => ne (Subtype.ext e.symm)).trans (ite_eq_left rfl)
  rw [leftSide, atoms, sum_image atom_injective.injOn]
  simp [Fintype.sum_sum_type, related_coeff L, coeff]

theorem hasSolution_iff {X : HF L.toStructure.Elem} (all : ∀ s ⊆ atoms L.toStructure, set s ∈ X.elems) :
    HasSolution L.toStructure X ↔ L.Solvable := by
  classical
  rw [L.solvable_def]
  constructor
  · rintro ⟨s, -, h⟩
    exact ⟨_, fun q => (leftSide_eq L s q).symm.trans (h _ (by simp [atoms]) _ ((related_rhs L ..).2 ⟨q, rfl, rfl⟩))⟩
  · rintro ⟨x, h⟩
    -- The `j`th set has the unknowns whose value exceeds `j`.
    let s (j : Fin p) : HF L.toStructure.Elem := set ((univ.filter fun u => j < (x u).val).image fun u => atom (.inl u))
    have value (u) : assigned s (atom (.inl u)) = (x u).val := by
      simp [assigned, s, Fin.card_filter_val_lt, (x u).val_le]
    refine ⟨s, fun j => all _ (by simp [image_subset_iff, atoms]), fun _ mem γ related => ?_⟩
    obtain ⟨y, -, rfl⟩ := mem_image.1 mem
    obtain ⟨q, rfl, rfl⟩ := (related_rhs L ..).1 related
    simpa [leftSide_eq L, value] using h q

end
end Choiceless.Tests
