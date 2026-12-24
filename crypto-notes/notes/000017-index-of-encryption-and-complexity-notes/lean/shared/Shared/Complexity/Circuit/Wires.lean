import Shared.Complexity.Math.F2

/-! Circuits as sets of wires: appending one circuit to another, and two ways to pull a circuit back along
a map. -/

noncomputable section

namespace Complexity

section Wires
variable {X Y : Type} {A S : Set (X → F2)} {B T : Set (Y → F2)} {n m t : ℕ}

theorem AddGates.subset (h : AddGates A n S) : A ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- If the input wires of a circuit, composed with `f`, are wires of a second circuit, then the first can be
appended to the second. -/
theorem AddGates.append (hA : AddGates A n S) (hB : AddGates B m T) (f : X → Y)
    (hf : ∀ w ∈ B, (fun x => w (f x)) ∈ S) :
    ∃ S', AddGates A (n + m) S' ∧ S ⊆ S' ∧ ∀ w ∈ T, (fun x => w (f x)) ∈ S' := by
  induction hB with
  | start => exact ⟨S, hA, subset_rfl, hf⟩
  | gate op _ ha hb ih =>
    obtain ⟨S', hS', hsub, hT⟩ := ih
    refine ⟨_, hS'.gate op (hT _ ha) (hT _ hb), hsub.trans (Set.subset_insert _ _), ?_⟩
    rintro w (rfl | hw)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hT w hw)

/-- Two circuits with common inputs are combined in parallel. -/
theorem AddGates.union {T : Set (X → F2)} (hS : AddGates A n S) (hT : AddGates A m T) :
    ∃ S', AddGates A (n + m) S' ∧ S ⊆ S' ∧ T ⊆ S' :=
  hS.append hT (fun x => x) fun _ hw => hS.subset hw

/-- When every input wire of a circuit, composed with `f`, takes `t` gates, every wire of it takes at most `m + (2 m + 1) t` gates: `2 t + 1` for each of its `m` gates, and `t` for the last read. -/
theorem AddGates.pull_local (hB : AddGates B m T) (f : X → Y)
    (hf : ∀ w ∈ B, ∃ k ≤ t, ∃ U, AddGates A k U ∧ (fun x => w (f x)) ∈ U) :
    ∀ w ∈ T, ∃ k ≤ m + (2 * m + 1) * t, ∃ U, AddGates A k U ∧ (fun x => w (f x)) ∈ U := by
  have read : ∀ {k : ℕ} {U : Set (X → F2)} {w : Y → F2}, AddGates A k U → w ∈ B ∨ (fun x => w (f x)) ∈ U →
      ∃ k' ≤ k + t, ∃ U', AddGates A k' U' ∧ U ⊆ U' ∧ (fun x => w (f x)) ∈ U' := by
    rintro k U w hU (hw | hw)
    · obtain ⟨l, hl, V, hV, hwV⟩ := hf w hw
      obtain ⟨U', hU', h1, h2⟩ := hU.union hV
      exact ⟨_, by omega, U', hU', h1, h2 hwV⟩
    · exact ⟨k, by omega, U, hU, subset_rfl, hw⟩
  have main : ∃ k ≤ m + 2 * m * t, ∃ U, AddGates A k U ∧ ∀ w ∈ T, w ∈ B ∨ (fun x => w (f x)) ∈ U := by
    induction hB with
    | start => exact ⟨0, by omega, A, .start, fun _ hw => .inl hw⟩
    | gate op _ ha hb ih =>
      obtain ⟨k, hk, U, hU, hT⟩ := ih
      obtain ⟨k₁, hk₁, U₁, hU₁, h₁, ha₁⟩ := read hU (hT _ ha)
      obtain ⟨k₂, hk₂, U₂, hU₂, h₂, hb₂⟩ := read hU₁ ((hT _ hb).imp_right fun h => h₁ h)
      refine ⟨k₂ + 1, ?_, _, hU₂.gate op (h₂ ha₁) hb₂, ?_⟩
      · rw [Nat.mul_add 2, Nat.add_mul]; omega
      · rintro w (rfl | hw)
        · exact .inr (Set.mem_insert _ _)
        · exact (hT w hw).imp_right fun h => Set.mem_insert_of_mem _ (h₂ (h₁ h))
  intro w hw
  obtain ⟨k, hk, U, hU, hT⟩ := main
  obtain ⟨k', hk', U', hU', -, h⟩ := read hU (hT w hw)
  exact ⟨k', by rw [Nat.add_mul]; omega, U', hU', h⟩

/-- A constant added to a wire is absorbed by the gates that read the wire. -/
theorem AddGates.pull_shift (hB : AddGates B m T) (f : X → Y)
    (hf : ∀ w ∈ B, ∃ u ∈ A, ∃ c, ∀ x, w (f x) = u x + c) :
    ∃ U, AddGates A m U ∧ ∀ w ∈ T, ∃ u ∈ U, ∃ c, ∀ x, w (f x) = u x + c := by
  induction hB with
  | start => exact ⟨A, .start, hf⟩
  | gate op _ ha hb ih =>
    obtain ⟨U, hU, hT⟩ := ih
    obtain ⟨u, hu, c, hc⟩ := hT _ ha
    obtain ⟨v, hv, d, hd⟩ := hT _ hb
    refine ⟨_, hU.gate (fun y z => op (y + c) (z + d)) hu hv, ?_⟩
    rintro w (rfl | hw)
    · exact ⟨_, Set.mem_insert _ _, 0, fun x => by simp only [hc, hd, add_zero]⟩
    · obtain ⟨u', hu', h⟩ := hT w hw
      exact ⟨u', Set.mem_insert_of_mem _ hu', h⟩

end Wires

end Complexity
