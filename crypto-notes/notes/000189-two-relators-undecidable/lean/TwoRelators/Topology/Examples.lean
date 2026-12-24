import TwoRelators.Topology.Contractible

/-!
# The definitions give the familiar answers

A solid simplex is contractible and acyclic. A hollow simplex of any dimension is not acyclic, and the hollow triangle is not
contractible.
-/

noncomputable section

namespace TwoRelators.FiniteComplex

open Realization
open Finsupp (single)

/-- The solid simplex with the vertices `0, …, n`. -/
def solid (n : ℕ) : FiniteComplex := generatedBy {.range (n + 1)}

/-- The simplex with the vertices `0, …, n`, without its interior. It is a sphere of dimension `n - 1`. -/
def hollow (n : ℕ) : FiniteComplex := generatedBy (.powersetCard n (.range (n + 1)))

theorem mem_solid {n : ℕ} {s : Finset ℕ} : s ∈ (solid n).faces ↔ s.Nonempty ∧ s ⊆ .range (n + 1) := by
  simp [solid, mem_generatedBy]

theorem solid_hasDimension (n : ℕ) : (solid n).HasDimension n :=
  ⟨fun s hs => by simpa using Finset.card_le_card (mem_solid.1 hs).2, .range (n + 1), by simp [mem_solid]⟩

theorem realization_solid (n : ℕ) : (solid n).realization = simplex (.range (n + 1)) :=
  subset_antisymm (fun _ h => have ⟨_, hs, hx⟩ := mem_realization.1 h; simplex_mono (mem_solid.1 hs).2 hx)
    (simplex_subset_realization (by simp [mem_solid]))

theorem solid_contractible (n : ℕ) : ContractibleSpace (solid n).realization := by
  rw [realization_solid]
  exact (convex_simplex _).contractibleSpace ⟨vertex 0, vertex_mem (by simp)⟩

/-- A cycle is the boundary of its cone with the apex `0`. -/
theorem solid_isAcyclic (n : ℕ) : (solid n).IsAcyclic := by
  obtain ⟨cone, hcone⟩ : ∃ cone : Chain →ₗ[ℤ] Chain,
      ∀ s m, cone (single s m) = if 0 ∈ s then 0 else single (insert 0 s) m :=
    ⟨Finsupp.linearCombination ℤ fun s => if 0 ∈ s then 0 else single (insert 0 s) 1, by simp⟩
  have homotopy (z : Chain) : boundary (cone z) + cone (boundary z) = z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z z' hz hz' => simp only [map_add]; rw [add_add_add_comm, hz, hz']
    | single s m =>
      rw [hcone, boundary_single, map_sum]
      split
      next h =>
        rw [Finset.sum_eq_single_of_mem 0 h fun v _ hv => by simp [hcone, h, hv.symm, -Finsupp.single_mul]]
        simp [hcone, h, -Finsupp.single_mul]
      next h =>
        rw [boundary_single, Finset.sum_insert h, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero]
        · simp [h]
        · intro v hv
          have pos : 0 < v := Nat.pos_of_ne_zero fun e => h (e ▸ hv)
          simp [hcone, h, Finset.erase_insert_of_ne pos.ne, Finset.filter_insert, pos, pow_succ, -Finsupp.single_mul]
  refine fun z hz cycle => ⟨cone z, map_mem_of_mem_supported cone hz fun s hs => ?_, by simpa [cycle] using homotopy z⟩
  have sub : s ⊆ .range (n + 1) := hs.elim (· ▸ Finset.empty_subset _) fun hs => (mem_solid.1 hs).2
  rw [hcone]
  split
  exacts [zero_mem _, single_mem_chains (mem_solid.2 ⟨by simp, Finset.insert_subset (by simp) sub⟩)]

/-- The boundary of the missing face is a cycle that does not bound. -/
theorem hollow_not_isAcyclic (n : ℕ) : ¬(hollow n).IsAcyclic := fun h => by
  let σ := Finset.range (n + 1)
  have sides : boundary (single σ 1) ∈ (hollow n).chains := by
    rw [boundary_single]
    refine sum_mem fun v hv => Finsupp.single_mem_supported ℤ _ ((σ.erase v).eq_empty_or_nonempty.imp_right fun ne => ?_)
    exact ⟨ne, _, Finset.mem_powersetCard.2 ⟨σ.erase_subset v, by simp [Finset.card_erase_of_mem hv, σ]⟩, subset_rfl⟩
  obtain ⟨c, hc, e⟩ := h _ sides (boundary_boundary _)
  have first : 0 ∈ σ := by simp [σ]
  have zero : boundary c (σ.erase 0) = 0 := boundary_apply_eq_zero hc fun _ ⟨_, t, ht, sub⟩ => by
    simpa [σ, (Finset.mem_powersetCard.1 ht).2] using Finset.card_le_card sub
  rw [e, boundary_single, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem 0 first fun v _ hv =>
    Finsupp.single_eq_of_ne fun e => by simpa [first, hv.symm] using congrArg (0 ∈ ·) e] at zero
  simp at zero

/-- Counting the crossings of one side of the hollow triangle is a cocycle that is not a coboundary. -/
theorem hollow_triangle_not_contractible : ¬ContractibleSpace (hollow 2).realization := fun h => by
  let crossing (u v : ℕ) : ℤ := if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 0 then -1 else 0
  obtain ⟨b, hb⟩ := hasTrivialEdgePathGroups_of_contractible h (Multiplicative ℤ) (fun u v => .ofAdd (crossing u v))
    fun u v w ⟨_, t, ht, sub⟩ => by
      have : ∀ t ∈ Finset.powersetCard 2 (.range 3), ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
        crossing u v + crossing v w = crossing u w := by decide
      exact congrArg Multiplicative.ofAdd (this t ht u (sub (by simp)) v (sub (by simp)) w (sub (by simp)))
  have side (u v) (h : {u, v} ∈ Finset.powersetCard 2 (.range 3)) := hb u v ⟨by simp, _, h, subset_rfl⟩
  have around : (b 0)⁻¹ * b 1 * ((b 1)⁻¹ * b 2) = (b 0)⁻¹ * b 2 := by group
  rw [← side 0 1 (by decide), ← side 1 2 (by decide), ← side 0 2 (by decide)] at around
  simp [crossing] at around

end TwoRelators.FiniteComplex
