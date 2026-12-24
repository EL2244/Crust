import MappingClasses.Cover.Defs

/-!
# Nielsen's invariants (Definition 7.1)

We read them off the circle at infinity, as the paper does after its definition. The points that a power of `g` fixes
correspond to its lifts of finite order, up to conjugation by deck transformations.

The paper lists the rotation types of the points that have short orbits. We record instead, for each power of `g`, the
number of points about which it turns by the least positive angle. These numbers determine the paper's list (`Centres`).
-/

noncomputable section

namespace MappingClasses

open Equiv

section

variable {G H : Type*} [Group G] [Group H] {K : Subgroup G} {g : G}

/-- The least `n > 0` with `g ^ n ∈ K`, or `0` if there is none. -/
def orderMod (K : Subgroup G) (g : G) : ℕ := MulAction.period g ((1 : G) : G ⧸ K)

theorem zpow_mem_iff_orderMod_dvd {n : ℤ} : g ^ n ∈ K ↔ (orderMod K g : ℤ) ∣ n := by
  rw [orderMod, ← MulAction.zpow_smul_eq_iff_period_dvd, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]

theorem pow_mem_iff_orderMod_dvd {n : ℕ} : g ^ n ∈ K ↔ orderMod K g ∣ n :=
  mod_cast zpow_mem_iff_orderMod_dvd (K := K) (g := g) (n := n)

theorem isLeast_orderMod (h : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K) : IsLeast {n | 0 < n ∧ g ^ n ∈ K} (orderMod K g) := by
  simp only [pow_mem_iff_orderMod_dvd] at h ⊢
  obtain ⟨n, pos, dvd⟩ := h
  exact ⟨⟨Nat.pos_of_dvd_of_pos dvd pos, dvd_rfl⟩, fun _ h => Nat.le_of_dvd h.1 h.2⟩

theorem orderMod_congr {L : Subgroup H} {h : H} (same : ∀ n : ℕ, g ^ n ∈ K ↔ h ^ n ∈ L) : orderMod K g = orderMod L h :=
  Nat.dvd_right_iff_eq.1 (by simpa only [pow_mem_iff_orderMod_dvd] using same)

end

namespace Triangulation

variable (T : Triangulation) (g : Perm Cusp)

/-- The order of a periodic class. -/
def order : ℕ := orderMod T.deck g

/-- The puncture under `x` first returns after `j` steps, and has then turned by `θ` turns, up to whole turns. -/
structure HasRotationType (x : Cusp) (j : ℕ) (θ : ℚ) : Prop where
  isLeast : IsLeast {n | 0 < n ∧ T.puncture ((g ^ n) x) = T.puncture x} j
  nonneg : 0 ≤ θ
  lt_one : θ < 1
  turns : ∃ δ ∈ T.deck, T.Turns (δ * g ^ j) x θ

/-- The rotation type of a puncture. -/
def rotationType (x : Cusp) : ℕ × ℚ := Classical.epsilon fun t => T.HasRotationType g x t.1 t.2

/-- The number of points, other than punctures, about which `g ^ j` turns by one `n`-th of a full turn, where `n ≥ 2` is
its order. It is `0` if `g ^ j` is trivial. -/
def centres (j : ℕ) : ℕ :=
  {C : Set (Perm Cusp) | ∃ ψ n, ψ * (g ^ j)⁻¹ ∈ T.deck ∧ IsRotation ψ n ∧
    C = {ψ' | ∃ δ ∈ T.deck, δ * ψ * δ⁻¹ = ψ'}}.ncard

/-- Nielsen's invariants, apart from the rotation types of the punctures. The number of oriented edges is `-6 χ`, and
takes the place of the genus. The length of the list is the order. -/
def invariants : ℕ × List ℕ := (T.size, (List.range (T.order g)).map (T.centres g))

end Triangulation

end MappingClasses
