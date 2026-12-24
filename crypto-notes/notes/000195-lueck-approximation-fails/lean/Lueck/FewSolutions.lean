import Lueck.Background.PolynomialFunctions
import Lueck.Groups.Congruence
import Lueck.Nullity.Basic
import Shared.Algebra.Fields.Trace

/-!
# Section 4: quotients with few solutions

A line through a block has more than `d` points in that block. So a solution that vanishes on one block vanishes on the
neighbouring blocks, and then everywhere.
-/

noncomputable section

open Filter Module Monoid

namespace Lueck.Setting

variable {S : Setting}

@[simp] theorem π_u₁ (t : S.F) : S.π (S.u₁ t) = S.u₁ (S.trace t) := rfl
@[simp] theorem π_u₂ (t : S.F) : S.π (S.u₂ t) = S.u₂ (S.trace t) := rfl

theorem K_antitone : Antitone S.K := fun _ _ h => Subgroup.comap_mono (N_antitone h)

theorem hasPowerIndex_K (j : ℕ) : HasPowerIndex S.p (S.K j) := (hasPowerIndex_N j).comap _

/-- The number of blocks tends to infinity, since the image of `π` contains a free generator of `H`. -/
theorem tendsto_index_K : Tendsto (fun j => (S.K j).index) atTop atTop := by
  classical
  obtain ⟨a, ha⟩ := FiniteField.exists_trace_eq_one (ZMod S.p) S.F
  have ha : S.trace a = 1 := (congrArg (algebraMap _ S.F) ha).trans (map_one _)
  have mem : (S.γ 1 1).val ∈ S.π.range := ⟨S.γ a a, by simp [γ, ha]⟩
  obtain ⟨count, hcount⟩ := exists_hom (S := S) (fun a b => if a = 0 ∨ b = 0 then 1 else Multiplicative.ofAdd (1 : ℤ))
    fun _ _ h => ite_eq_left h
  have : Infinite S.π.range := .of_injective (fun n : ℕ => ⟨(S.γ 1 1 ^ n).val, pow_mem mem n⟩) fun m n e => by
    have e : S.γ 1 1 ^ m = S.γ 1 1 ^ n := Subtype.ext (Subtype.mk.inj e)
    simpa [hcount] using congrArg (fun g => (count g).toAdd) e
  simp only [Subgroup.index_comap]
  exact (S.congruenceSubgroups.comap S.π.range.subtype Subtype.val_injective).tendsto_index

open Classical in
/-- There are `q / p > d` elements of trace zero. -/
theorem d_lt_card_trace_zero : S.d < Finset.card {t : S.F | S.trace t = 0} := by
  have same : ({t | S.trace t = 0} : Finset S.F) = ({t | Algebra.trace (ZMod S.p) S.F t = 0} : Finset S.F) := by
    ext; simp [trace]
  have card := card_eq_pow_finrank (K := ZMod S.p) (V := S.F)
  rw [same, FiniteField.card_trace_eq]
  refine Nat.lt_of_mul_lt_mul_right (a := Fintype.card (ZMod S.p)) ?_
  rw [← pow_succ, Nat.sub_add_cancel finrank_pos, ← card, card_F, ZMod.card, d, mul_right_comm, sq]
  exact Nat.mul_lt_mul_of_pos_right S.h_large (Nat.pos_of_ne_zero S.h_ne_zero)

variable {N : Subgroup S.G} [N.Normal] {j : ℕ}

/-- A solution that vanishes on one block vanishes everywhere. -/
theorem eq_zero_of_vanishes_on_block {f : S.G ⧸ N → S.F} (hf : f ∈ S.solutions N) (h : ∀ κ ∈ S.K j, f κ = 0) :
    f = 0 := by
  classical
  have spread (u : S.F → S.G) (inBlock : ∀ t, S.trace t = 0 → u t ∈ S.K j)
      (low : ∀ g, (fun t => f (g * u t)) ∈ degreeAtMost S.F S.d) (g : S.G) (t : S.F)
      (ih : ∀ κ ∈ S.K j, f (κ * g : S.G) = 0) : ∀ κ ∈ S.K j, f (κ * (g * u t) : S.G) = 0 := fun κ hκ => by
    rw [← mul_assoc]
    refine degreeAtMost.eq_zero (low (κ * g : S.G)) d_lt_card_trace_zero (fun s hs => ?_) t
    have conj := Subgroup.Normal.conj_mem inferInstance _ (inBlock s (by simpa using hs)) g
    simpa [mul_assoc] using ih _ (mul_mem hκ conj)
  have everywhere (g : S.G) : ∀ κ ∈ S.K j, f (κ * g : S.G) = 0 := by
    induction g using walk_induction with
    | one => simpa only [mul_one] using h
    | row g t ih => exact spread S.u₁ (fun t ht => by simp [ht]) (fun g => (hf g).1) g t ih
    | column g t ih => exact spread S.u₂ (fun t ht => by simp [ht]) (fun g => (hf g).2) g t ih
  exact funext (QuotientGroup.forall_mk.2 fun g => by simpa using everywhere g 1 (one_mem _))

/-- There are no more independent solutions than points in a block. -/
theorem finrank_solutions_le [N.FiniteIndex] : finrank S.F (S.solutions N) ≤ N.relIndex (S.K j) := by
  let block := (S.K j).map (QuotientGroup.mk' N)
  have := Fintype.ofFinite block
  let restrict : S.solutions N →ₗ[S.F] block → S.F := LinearMap.funLeft S.F S.F Subtype.val ∘ₗ (S.solutions N).subtype
  have injective : Function.Injective restrict := (injective_iff_map_eq_zero _).2 fun f hf =>
    Subtype.ext (eq_zero_of_vanishes_on_block f.2 fun κ hκ => congrFun hf ⟨κ, κ, hκ, rfl⟩)
  rw [← card_map_mk', Nat.card_eq_fintype_card (α := block), ← finrank_pi S.F]
  exact LinearMap.finrank_le_finrank_of_injective injective

/-- **Proposition 4.1.** -/
theorem ν_le [N.FiniteIndex] (hH : N ≤ S.H) (hK : N ≤ S.K j) : S.ν N ≤ (S.q : ℝ) ^ 2 / (S.K j).index := by
  have points : N.relIndex (S.K j) * (S.K j).index = S.q ^ 2 * N.relIndex S.H := by
    rw [Subgroup.relIndex_mul_index hK, ← Subgroup.relIndex_mul_index hH, index_H, mul_comm]
  refine (div_le_div_iff₀ (index_cast_pos (N.subgroupOf S.H)) (index_cast_pos _)).2 ?_
  exact_mod_cast (Nat.mul_le_mul_right _ finrank_solutions_le).trans points.le

end Lueck.Setting
