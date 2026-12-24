import Shared.Cryptography.ExtraGates.Definitions

/-! # Joining circuits with extra gates, wire by wire -/

noncomputable section
namespace Cryptography
open Complexity

variable {G : GateSet} {X Y : Type} {A S : Set (X → F2)} {B T : Set (Y → F2)} {n m t : ℕ}

theorem _root_.Complexity.AddGates.with (h : AddGates A n S) : AddGatesWith G A n S := by
  induction h with
  | start => exact .start
  | gate op _ ha hb ih => exact ih.gate op ha hb

theorem AddGatesWith.subset (h : AddGatesWith G A n S) : A ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | extra _ _ _ _ _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- A second circuit is fed from wires of the first. -/
theorem AddGatesWith.append (hA : AddGatesWith G A n S) (hB : AddGatesWith G B m T) (f : X → Y)
    (hf : ∀ w ∈ B, (fun x => w (f x)) ∈ S) :
    ∃ S', AddGatesWith G A (n + m) S' ∧ S ⊆ S' ∧ ∀ w ∈ T, (fun x => w (f x)) ∈ S' := by
  induction hB with
  | start => exact ⟨S, hA, subset_rfl, hf⟩
  | gate op _ ha hb ih =>
    obtain ⟨S', hS', hsub, hT⟩ := ih
    refine ⟨_, hS'.gate op (hT _ ha) (hT _ hb), hsub.trans (Set.subset_insert _ _), ?_⟩
    rintro w (rfl | hw)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hT w hw)
  | extra w k g a neg _ hg ha ih =>
    obtain ⟨S', hS', hsub, hT⟩ := ih
    refine ⟨_, Nat.add_assoc .. ▸ hS'.extra w k g (fun i x => a i (f x)) neg hg (fun i => hT _ (ha i)),
      hsub.trans (Set.subset_insert _ _), ?_⟩
    rintro w (rfl | hw)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hT w hw)

theorem AddGatesWith.union {T : Set (X → F2)} (hS : AddGatesWith G A n S) (hT : AddGatesWith G A m T) :
    ∃ S', AddGatesWith G A (n + m) S' ∧ S ⊆ S' ∧ T ⊆ S' :=
  hS.append hT (fun x => x) fun _ hw => hS.subset hw

/-- A circuit of cost `m` and one output read at most `2 * m + 1` inputs, so only these have to be computed. -/
theorem AddGatesWith.pull_local (hB : AddGatesWith G B m T) (f : X → Y)
    (hf : ∀ w ∈ B, ∃ k ≤ t, ∃ U, AddGatesWith G A k U ∧ (fun x => w (f x)) ∈ U) :
    ∀ w ∈ T, ∃ k ≤ m + (2 * m + 1) * t, ∃ U, AddGatesWith G A k U ∧ (fun x => w (f x)) ∈ U := by
  have read : ∀ {k : ℕ} {U : Set (X → F2)} {w : Y → F2}, AddGatesWith G A k U → w ∈ B ∨ (fun x => w (f x)) ∈ U →
      ∃ k' ≤ k + t, ∃ U', AddGatesWith G A k' U' ∧ U ⊆ U' ∧ (fun x => w (f x)) ∈ U' := by
    rintro k U w hU (hw | hw)
    · obtain ⟨l, hl, V, hV, hwV⟩ := hf w hw
      obtain ⟨U', hU', h1, h2⟩ := hU.union hV
      exact ⟨_, by omega, U', hU', h1, h2 hwV⟩
    · exact ⟨k, by omega, U, hU, subset_rfl, hw⟩
  have reads : ∀ {k r : ℕ} {U : Set (X → F2)} (a : Fin r → Y → F2), AddGatesWith G A k U →
      (∀ i, a i ∈ B ∨ (fun x => a i (f x)) ∈ U) → ∀ j,
      ∃ k' ≤ k + j * t, ∃ U', AddGatesWith G A k' U' ∧ U ⊆ U' ∧ ∀ i : Fin r, i.val < j → (fun x => a i (f x)) ∈ U' := by
    intro k r U a hU ha j
    induction j with
    | zero => exact ⟨k, by omega, U, hU, subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨k', hk', U', hU', sub, hi⟩ := ih
      by_cases hj : j < r
      · obtain ⟨k₂, hk₂, U₂, hU₂, h₂, hb₂⟩ := read hU' ((ha ⟨j, hj⟩).imp_right fun h => sub h)
        refine ⟨k₂, by rw [Nat.succ_mul]; omega, U₂, hU₂, sub.trans h₂, fun i lt => ?_⟩
        by_cases e : i.val = j
        · obtain rfl : i = ⟨j, hj⟩ := Fin.ext e
          exact hb₂
        · exact h₂ (hi i (by omega))
      · exact ⟨k', by rw [Nat.succ_mul]; omega, U', hU', sub, fun i _ => hi i (by have := i.2; omega)⟩
  have main : ∃ k ≤ m + 2 * m * t, ∃ U, AddGatesWith G A k U ∧ ∀ w ∈ T, w ∈ B ∨ (fun x => w (f x)) ∈ U := by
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
    | @extra n S w r g a neg _ hg ha ih =>
      obtain ⟨k, hk, U, hU, hT⟩ := ih
      obtain ⟨k₁, hk₁, U₁, hU₁, h₁, ha₁⟩ := reads a hU (fun i => hT _ (ha i)) r
      refine ⟨k₁ + (w + r), ?_, _, hU₁.extra w r g (fun i x => a i (f x)) neg hg (fun i => ha₁ i i.2), ?_⟩
      · have : r * t ≤ 2 * (w + r) * t := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add 2, Nat.add_mul]; omega
      · rintro u (rfl | hw)
        · exact .inr (Set.mem_insert _ _)
        · exact (hT u hw).imp_right fun h => Set.mem_insert_of_mem _ (h₁ h)
  intro w hw
  obtain ⟨k, hk, U, hU, hT⟩ := main
  obtain ⟨k', hk', U', hU', -, h⟩ := read hU (hT w hw)
  exact ⟨k', by rw [Nat.add_mul]; omega, U', hU', h⟩

/-- Negations of the inputs are absorbed into the gates. -/
theorem AddGatesWith.pull_shift (hB : AddGatesWith G B m T) (f : X → Y)
    (hf : ∀ w ∈ B, ∃ u ∈ A, ∃ c, ∀ x, w (f x) = u x + c) :
    ∃ U, AddGatesWith G A m U ∧ ∀ w ∈ T, ∃ u ∈ U, ∃ c, ∀ x, w (f x) = u x + c := by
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
  | extra w k g a neg _ hg ha ih =>
    obtain ⟨U, hU, hT⟩ := ih
    choose u hu c hc using fun i => hT _ (ha i)
    refine ⟨_, hU.extra w k g u (fun i => c i + neg i) hg hu, ?_⟩
    rintro w (rfl | hw)
    · exact ⟨_, Set.mem_insert _ _, 0, fun x => by simp only [hc, add_zero, add_assoc]⟩
    · obtain ⟨u', hu', h⟩ := hT w hw
      exact ⟨u', Set.mem_insert_of_mem _ hu', h⟩

theorem addGatesWith_noGates : AddGatesWith noGates A n S ↔ AddGates A n S := by
  constructor <;> intro h
  · induction h with
    | start => exact .start
    | gate op _ ha hb ih => exact ih.gate op ha hb
    | extra _ _ _ _ _ _ hg => exact hg.elim
  · induction h with
    | start => exact .start
    | gate op _ ha hb ih => exact ih.gate op ha hb

end Cryptography
