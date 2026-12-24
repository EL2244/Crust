import LpnToLwe.Circuits.Testing
import LpnToLwe.Matching.Moves

/-!
# A move as a set of gates

The quadric contains a plane for each element of `L`, and any three of these planes span the ambient space. If an affine
function to `F₃` is known at each point of the quadric, then its restriction to each plane is known without any gates,
because 3 is invertible modulo `Q`. Gates of order 2, with one check for each plane, then make the whole function known.
-/

noncomputable section
namespace LpnToLwe.Matching
open Complexity Finset Pricing

variable {R Y X K L : Type} [CommRing R] [Finite Y] {V : Submodule R (Y → R)} [AddCommGroup X] [Fintype X] [Field K]
  [Field L] {h : ℕ}

/-- A non-constant affine function takes each value equally often. -/
theorem sum_ind_affine (β : ZMod 3) (ξ : X →+ ZMod 3) :
    ∑ z, (𝟙[β + ξ z = 0] - 𝟙[ξ z = 1] : R) = Fintype.card X * 𝟙[β = 0 ∧ ξ = 0] := by
  by_cases zero : ξ = 0
  · simp [zero, show (0 : ZMod 3) ≠ 1 by decide]
  obtain ⟨z₀, hz₀⟩ : ∃ z, ξ z ≠ 0 := not_forall.1 fun h => zero (AddMonoidHom.ext h)
  obtain ⟨k, hk⟩ := (by decide : ∀ a b : ZMod 3, a ≠ 0 → ∃ k : Fin 3, k.val • a = b) (ξ z₀) (β + 1) hz₀
  simp only [zero, and_false, ind_false, mul_zero, sum_sub_distrib, sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.addLeft (k.val • z₀)) _ _ fun z => congrArg ind (propext ?_)
  show _ ↔ ξ (k.val • z₀ + z) = 1
  rw [map_add, map_nsmul, hk, add_right_comm, add_eq_right]

variable [Module (ZMod 3) X]

/-- **Lemma 16.6.** An affine function to `F₃` is known if each of its values and of those of its linear part is. -/
theorem known_affine (three : IsUnit (3 : R)) (β : Y → ZMod 3) (ξ : Y → X →+ ZMod 3) (linear : ∀ z, Known V (ξ · z))
    (values : ∀ z, Known V fun y => β y + ξ y z) : Known V fun y => (β y, ξ y) := by
  rintro ⟨β', ξ'⟩
  have odd : IsUnit (Fintype.card X : R) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, Nat.cast_pow]
    exact three.pow _
  obtain ⟨inverse, cancel⟩ := odd.exists_left_inv
  convert V.smul_mem inverse (V.sum_mem (t := univ) fun z _ =>
    sub_mem ((values z).mem fun v => 𝟙[v - (β' + ξ' z) = 0]) ((linear z).mem fun v => 𝟙[v - ξ' z = 1])) using 1
  ext y
  have count := sum_ind_affine (R := R) (β y - β') (ξ y - ξ')
  simp only [AddMonoidHom.sub_apply, sub_add_sub_comm] at count
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
  rw [count, ← mul_assoc, cancel, one_mul, sub_eq_zero, sub_eq_zero, Prod.mk.injEq]

/-! ## The planes on the quadric -/

/-- The directions of the plane `Π_μ`. -/
def direction (μ : L) : L × L →+ Ambient L :=
  .mk' (fun w => ((w.1, μ * w.1), (μ * w.2, w.2), μ ^ 2 * w.1)) fun _ _ => by simp [mul_add]

/-- A point of the plane `Π_μ`. -/
def origin (μ : L) : Ambient L := (0, (μ ^ 2, 0), 0)

theorem plane_on_quadric (μ : L) (w : L × L) :
    origin μ + direction μ w = quadric (w.1, μ * w.1) (μ ^ 2 + μ * w.2, w.2) := by
  simp [origin, direction, quadric]
  ring

/-- The directions of any three planes span the space, by Lagrange's formula. -/
theorem three_planes_span {a b c : L} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (w : Ambient L) :
    ∃ x y z, direction a x + direction b y + direction c z = w := by
  obtain ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩, z⟩ := w
  rw [← sub_ne_zero] at ab ac bc
  refine ⟨((z - (b + c) * u₂ + b * c * u₁) / ((a - b) * (a - c)), (v₁ - b * v₂) / (a - b)),
    (-(z - (a + c) * u₂ + a * c * u₁) / ((a - b) * (b - c)), (a * v₂ - v₁) / (a - b)),
    ((z - (a + b) * u₂ + a * b * u₁) / ((a - c) * (b - c)), 0), ?_⟩
  simp only [direction, AddMonoidHom.mk'_apply, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> field_simp <;> ring

variable [Fintype L] [Module (ZMod 3) L] (three : IsUnit (3 : R)) (checks : h ≤ Fintype.card L)
include three checks

/-- **Lemma 16.7.** `3 q⁵` gates of order 2 extend an affine function from the quadric to the whole space. -/
theorem builds_move (β : Y → ZMod 3) (ξ : Y → Ambient L →+ ZMod 3) (linear : ∀ w, Known V (ξ · w))
    (onQuadric : ∀ u v, Known V fun y => β y + ξ y (quadric u v)) :
    (balancedGates h 2).Builds V (3 * Fintype.card L ^ 5) (Known · fun y => (β y, ξ y)) := by
  classical
  obtain ⟨μ⟩ : Nonempty (Fin h ↪ L) := Function.Embedding.nonempty_of_card_le (by simpa)
  have dual : Ambient L ≃ (Ambient L →+ ZMod 3) :=
    (Module.finBasis (ZMod 3) _).toDualEquiv.toEquiv.trans (AddMonoidHom.toZModLinearMapEquiv 3).toEquiv.symm
  let _ := Fintype.ofEquiv _ dual
  let restrict (i : Fin h) : ZMod 3 × (Ambient L →+ ZMod 3) →+ ZMod 3 × (L × L →+ ZMod 3) :=
    .mk' (fun f => (f.1 + f.2 (origin (μ i)), f.2.comp (direction (μ i)))) fun _ _ =>
      Prod.ext (add_add_add_comm _ _ _ _) rfl
  refine (known_of_tests restrict (fun f ne => not_lt.1 fun many => ne ?_) _ fun i =>
    known_affine three _ _ (fun w => linear _) fun w => ?_).le ?_
  · obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1 many
    have vanishes {i} (hi : i ∈ ({i | restrict i f = 0} : Finset _)) (w) : f.2 (direction (μ i) w) = 0 :=
      congrArg (·.2 w) (mem_filter.1 hi).2
    have linear (w) : f.2 w = 0 := by
      obtain ⟨x, y, z, rfl⟩ := three_planes_span (μ.injective.ne ab) (μ.injective.ne ac) (μ.injective.ne bc) w
      rw [map_add, map_add, vanishes ha, vanishes hb, vanishes hc, add_zero, add_zero]
    have constant : f.1 + f.2 (origin (μ a)) = 0 := congrArg Prod.fst (mem_filter.1 ha).2
    exact Prod.ext (by rwa [linear, add_zero] at constant) (AddMonoidHom.ext linear)
  · simp only [AddMonoidHom.comp_apply, add_assoc, ← map_add, plane_on_quadric]
    exact onQuadric _ _
  · rw [Fintype.card_prod, ZMod.card, ← Fintype.card_congr dual, card_ambient]

/-- A derivation becomes a circuit. A vector `a` is called known if `value y a` is. -/
theorem Derives.builds {W : Type} [Algebra K L] [AddCommGroup W] [Module K W] {A S Z : Set W} {n : ℕ}
    (derives : Derives K L A S n Z) (value : Y → W →+ ZMod 3) (hA : ∀ a ∈ A, Known V (value · a))
    (hS : ∀ a ∈ S, Known V (value · a)) :
    (balancedGates h 2).Builds V (n * (3 * Fintype.card L ^ 5)) fun V' => ∀ a ∈ Z, Known V' (value · a) := by
  induction derives generalizing V with
  | done sub => exact .done fun V' le a ha => (hS a (sub ha)).mono le
  | @move _ _ n b ψ linear applies _ ih =>
    rw [Nat.succ_mul n, add_comm]
    refine (builds_move three checks (value · b) (fun y => (value y).comp ψ.toAddMonoidHom) (fun w => hA _ (linear w))
      fun u v => by simpa using hS _ (applies u v)).andThen fun V' le known => ih (fun a ha => (hA a ha).mono le) ?_
    rintro a (old | ⟨w, rfl⟩)
    exacts [(hS a old).mono le, by simpa using known.comp fun f => f.1 + f.2 w]

end LpnToLwe.Matching
