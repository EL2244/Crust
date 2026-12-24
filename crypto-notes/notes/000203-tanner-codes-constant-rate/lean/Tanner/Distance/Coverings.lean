import Tanner.Distance.Volume

/-!
# Maps that respect the steps

Such a map to a connected hypergraph has fibres of equal size, because a step carries one fibre onto the next. So a set
of vertices lifts to a set with the same proportions, and a graph expands if some graph above it does.
-/

namespace Tanner.Hypergraph
open Finset

variable {F Ω Ω' : Type} {s : ℕ}

/-- `π` takes the steps of `H'` to the steps of `H`. -/
def RespectsSteps (H' : Hypergraph F s Ω') (H : Hypergraph F s Ω) (π : Ω' → Ω) : Prop :=
  ∀ i ω t, π (H'.line i ω t) = H.line i (π ω) t

variable {H : Hypergraph F s Ω} {H' : Hypergraph F s Ω'} {π : Ω' → Ω}

theorem Connected.induction (connected : H.Connected) {P : Ω → Prop} {ω₀ : Ω} (start : P ω₀)
    (step : ∀ i ω t, P ω → P (H.line i ω t)) (ω : Ω) : P ω := by
  induction connected ω₀ ω with
  | refl => exact start
  | tail _ next ih =>
    obtain ⟨i, t, rfl⟩ := next
    exact step i _ t ih

variable [Field F]

theorem IsAdditive.connected_component (hH : H.IsAdditive) (ω₀ : Ω) : (H.component ω₀).Connected := by
  have joined (ω : Ω) (h : H.Reachable ω₀ ω) :
      (H.component ω₀).Reachable ⟨ω, h⟩ ⟨ω₀, .refl⟩ ∧ (H.component ω₀).Reachable ⟨ω₀, .refl⟩ ⟨ω, h⟩ := by
    induction h with
    | refl => exact ⟨.refl, .refl⟩
    | tail _ next ih =>
      obtain ⟨i, t, rfl⟩ := next
      refine ⟨ih.1.head ⟨i, -t, ?_⟩, ih.2.tail ⟨i, t, rfl⟩⟩
      exact Subtype.ext (hH.line_neg i _ t)
  exact fun ω ω' => (joined ω.1 ω.2).1.trans (joined ω'.1 ω'.2).2

/-- Over a connected hypergraph, all the fibres have the same size. -/
theorem RespectsSteps.ncard_preimage [Finite Ω] [Finite Ω'] (hπ : RespectsSteps H' H π) (hH' : H'.IsAdditive)
    (connected : H.Connected) (ω₀ : Ω) (X : Set Ω) : (π ⁻¹' X).ncard = {x | π x = ω₀}.ncard * X.ncard := by
  classical
  have := Fintype.ofFinite Ω'
  have le (ω ω' : Ω) : #{x | π x = ω} ≤ #{x | π x = ω'} :=
    connected.induction (P := fun ω' => #{x | π x = ω} ≤ #{x | π x = ω'}) le_rfl (fun i _ t ih => ih.trans <|
      card_le_card_of_injOn (H'.line i · t) (fun x hx => by simp_all [hπ i x t])
        (Function.LeftInverse.injective (g := (H'.line i · (-t))) (hH'.line_neg i · t)).injOn) ω'
  obtain ⟨T, rfl⟩ := X.toFinite.exists_finset_coe
  show {x | π x ∈ T}.ncard = _
  rw [ncard_setOf, ncard_setOf, ← sum_card_fiberwise_eq_card_filter,
    sum_congr rfl fun ω _ => (le ω ω₀).antisymm (le ω₀ ω)]
  simp [mul_comm]

/-- Expansion passes down to every connected graph below. -/
theorem ExpandsByVolume.descend [Fintype F] [Finite Ω] [Finite Ω'] [Nonempty Ω'] {H : Hypergraph F 2 Ω}
    {H' : Hypergraph F 2 Ω'} {μ : ℝ} (expands : H'.ExpandsByVolume μ) (hπ : RespectsSteps H' H π)
    (hH' : H'.IsAdditive) (connected : H.Connected) : H.ExpandsByVolume μ := fun S => by
  obtain ⟨x₀⟩ := ‹Nonempty Ω'›
  have fibres := hπ.ncard_preimage hH' connected (π x₀)
  have n0 : (0 : ℝ) < {x | π x = π x₀}.ncard := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨x₀, rfl⟩)
  generalize {x | π x = π x₀}.ncard = n at fibres n0
  let S' : Set (Fin 2 × Set Ω') := {v | (v.1, π '' v.2) ∈ S}
  have lifts (i x) : H'.vertex i x ∈ S' ↔ H.vertex i (π x) ∈ S := by
    show (i, π '' Set.range _) ∈ S ↔ _
    rw [← Set.range_comp, Function.comp_def, funext (hπ i x), vertex]
  have edges : (H'.edgesWithin S').ncard = n * (H.edgesWithin S).ncard := by
    simp only [edgesWithin, lifts]
    exact fibres (H.edgesWithin S)
  have volumes : H'.volume S' = n * H.volume S := by
    simp only [volume, mul_sum, lifts]
    exact sum_congr rfl fun i _ => fibres {ω | H.vertex i ω ∈ S}
  have total : Nat.card Ω' = n * Nat.card Ω := by simpa using fibres Set.univ
  have bound := expands S'
  rw [edges, volumes, total] at bound
  push_cast at bound
  rw [mul_left_comm 2, mul_left_comm 2, mul_div_mul_left _ _ n0.ne', mul_assoc] at bound
  exact le_of_mul_le_mul_left bound n0

end Tanner.Hypergraph
