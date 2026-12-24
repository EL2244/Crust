import MappingClasses.Periodic.ConePoints
import MappingClasses.Periodic.Invariance

/-!
# The numbers of centres determine the cone points

This file connects our form of Nielsen's invariants with that of Definition 7.1. A cone point whose least rotation has
monodromy `a ∈ ℤ/q` lies under one point for each coset of `⟨a⟩`. These points are counted in `centres g j` if `j` is
`a` times a proper divisor of the order of `a`. So we have a system of linear equations for the numbers of cone points
with each monodromy, and it is triangular if we arrange the elements of `ℤ/q` by their orders.
-/

noncomputable section

namespace MappingClasses

open Equiv

open Triangulation Subgroup

/-- `b = a ^ k` for a divisor `k` of the order of `a`. If `a` turns about a point by the least angle that its order
allows, then so does `b`. -/
def IsLeastTurnOf {A : Type} [Group A] (a b : A) : Prop := ∃ k m, k * m = orderOf a ∧ a ^ k = b

open Classical in
/-- What a cone point with monodromy `a` contributes to the number of centres of `b`. -/
def centresOver {A : Type} [Group A] (a b : A) : ℕ := if IsLeastTurnOf a b then Nat.card (A ⧸ zpowers a) else 0

/-- The triangular system has only one solution. -/
theorem exists_equiv_of_sum_centresOver {A ι ι' : Type} [Group A] [Fintype A] [Fintype ι] [Fintype ι']
    {a : ι → A} {a' : ι' → A} (ne : ∀ i, a i ≠ 1) (ne' : ∀ i, a' i ≠ 1)
    (sums : ∀ b ≠ 1, ∑ i, centresOver (a i) b = ∑ i, centresOver (a' i) b) :
    ∃ e : ι ≃ ι', ∀ i, a' (e i) = a i := by
  classical
  suffices ∀ b, Nat.card {i // a i = b} = Nat.card {i // a' i = b} from
    ⟨_, Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (this b)).some⟩
  have collect {ι : Type} [Fintype ι] (a : ι → A) (b : A) :
      ∑ i, centresOver (a i) b = ∑ c, Nat.card {i // a i = c} * centresOver c b := by
    rw [← Fintype.sum_fiberwise' a (centresOver · b)]
    simp
  intro b
  induction gap : Fintype.card A - orderOf b using Nat.strong_induction_on generalizing b with | _ n ih
  by_cases one : b = 1
  · simp [one, ne, ne']
  have sum := sums b one
  rw [collect, collect, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    Finset.sum_congr rfl (g := fun c => Nat.card {i // a' i = c} * centresOver c b), Nat.add_right_cancel_iff,
    centresOver, ite_eq_left ⟨1, _, one_mul _, pow_one b⟩] at sum
  · exact Nat.eq_of_mul_eq_mul_right Nat.card_pos sum
  intro c other
  by_cases power : IsLeastTurnOf c b
  · obtain ⟨k, m, order, rfl⟩ := power
    have : 1 < k := by rcases k with _ | _ | k <;> simp at one other ⊢
    have : orderOf (c ^ k) < orderOf c :=
      orderOf_pow_of_dvd (by omega) ⟨m, order.symm⟩ ▸ Nat.div_lt_self (orderOf_pos c) this
    have := orderOf_le_card_univ (x := c)
    rw [ih _ (by omega) c rfl]
  · simp [centresOver, power]

variable {T T' : Triangulation} {g g' : Perm Cusp} {q : ℕ} {ι ι' : Type} {x : ι → T.overgroup g}
  {ρ : T.overgroup g →* Multiplicative (ZMod q)}

namespace IsConeSystem

variable (cones : IsConeSystem (T.overgroup g) fun i => (x i).1) (hρ : IsMonodromy ρ)
include cones hρ

theorem orderOf_monodromy (i : ι) : orderOf (ρ (x i)) = orderOf (x i).1 := by
  have order := orderOf_coe (x i)
  have := (cones.isRotation i).two_le
  rw [hρ.orderOf_eq (orderOf_pos_iff.1 (by omega)), order]

theorem monodromy_ne_one (i : ι) : ρ (x i) ≠ 1 := fun one => by
  simpa [← cones.orderOf_monodromy hρ, one] using (cones.isRotation i).two_le

/-- The points over a cone point correspond to the cosets of its monodromy. -/
theorem conjClass_eq_iff {i j : ι} {k : ι → ℕ} (ne : ρ (x i) ^ k i ≠ 1) (γ δ : T.overgroup g) :
    T.conjClass (γ * x i ^ k i * γ⁻¹).1 = T.conjClass (δ * x j ^ k j * δ⁻¹).1 ↔
      i = j ∧ (ρ δ)⁻¹ * ρ γ ∈ zpowers (ρ (x i)) := by
  rw [Triangulation.conjClass_eq_iff]
  constructor
  · rintro ⟨β, deck, conj⟩
    obtain ⟨β, rfl⟩ : ∃ β' : T.overgroup g, β'.1 = β := ⟨⟨β, deck_le_overgroup deck⟩, rfl⟩
    obtain ⟨same, m, eq⟩ := cones.malnormal (i := i) (j := j) (k := k i) (l := k j) (δ⁻¹ * β * γ).2
      (fun one => ne (by rw [← map_pow, show x i ^ k i = 1 from Subtype.ext one, map_one]))
      (by simpa [mul_assoc] using congrArg (δ.1⁻¹ * · * δ.1) conj)
    exact ⟨same, m, by simpa [(hρ.eq_one_iff β).2 deck] using congrArg ρ (show x i ^ m = _ from Subtype.ext eq.symm)⟩
  · rintro ⟨rfl, m, eq⟩
    refine ⟨(δ * x i ^ m * γ⁻¹).1, (hρ.eq_one_iff _).1 (by simp [eq]), ?_⟩
    simp [mul_assoc, (((Commute.refl (x i).1).zpow_left m).pow_right (k i)).left_comm]

/-- The rotations with a given monodromy, in terms of the cone points. -/
theorem mem_rotationLifts_iff (hg : IsLift T T g) {j : ℕ} (ne : Multiplicative.ofAdd (j : ZMod q) ≠ 1) {φ : Perm Cusp} :
    φ ∈ T.rotationLifts g j ↔ ∃ (i : ι) (γ : T.overgroup g) (k m : ℕ),
      (k * m = orderOf (ρ (x i)) ∧ ρ (x i) ^ k = .ofAdd (j : ZMod q)) ∧ (γ * x i ^ k * γ⁻¹).1 = φ := by
  have order (γ : T.overgroup g) := (isLift_of_mem_overgroup hg γ.2).preservesOrder
  constructor
  · rintro ⟨coset, m, r⟩
    obtain ⟨i, γ, mem, k, rfl⟩ := cones.complete φ ((mem_overgroup hg).2 ⟨j, coset⟩)
      (orderOf_pos_iff.1 (by have := r.two_le; have := r.orderOf_eq; omega)) r.ne_one
    refine ⟨i, ⟨γ, mem⟩, k % orderOf (ρ (x i)), m, ⟨?_, ?_⟩, by simp [cones.orderOf_monodromy hρ]⟩
    · rw [cones.orderOf_monodromy hρ, ← (cones.isRotation i).pow_iff (order _)]
      simpa [mul_assoc] using r.conj (order ⟨γ, mem⟩).inv
    · simpa using (hρ.eq_natCast_iff (⟨γ, mem⟩ * x i ^ k * ⟨γ, mem⟩⁻¹) j).2 coset
  · rintro ⟨i, γ, k, m, ⟨product, power⟩, rfl⟩
    refine ⟨(hρ.eq_natCast_iff _ j).1 (by simpa using power), m,
      (((cones.isRotation i).pow_iff (k := k) (order _)).2 ?_).conj (order γ)⟩
    have := (cones.isRotation i).two_le
    rw [← cones.orderOf_monodromy hρ] at this ⊢
    rwa [Nat.mod_eq_of_lt ((Nat.le_of_dvd (by omega) ⟨m, product.symm⟩).lt_of_ne
      fun eq => ne (by rw [← power, eq, pow_orderOf_eq_one]))]

/-- The number of centres of a non-trivial power is a sum over the cone points. -/
theorem centres_eq_sum [NeZero q] [Fintype ι] (hg : IsLift T T g) {j : ℕ} (ne : Multiplicative.ofAdd (j : ZMod q) ≠ 1) :
    T.centres g j = ∑ i, centresOver (ρ (x i)) (.ofAdd (j : ZMod q)) := by
  classical
  let Over (i : ι) := IsLeastTurnOf (ρ (x i)) (.ofAdd (j : ZMod q))
  choose! k m spec using fun i (h : Over i) => h
  choose lift lift_spec using hρ.surjective
  let centre (c : Σ i : Subtype Over, _ ⧸ zpowers (ρ (x i))) : Set (Perm Cusp) :=
    T.conjClass (lift c.2.out * x c.1 ^ k c.1 * (lift c.2.out)⁻¹).1
  have same (i : Subtype Over) (i' : ι) := cones.conjClass_eq_iff hρ (j := i') ((spec i i.2).2.trans_ne ne)
  have injective : centre.Injective := by
    rintro ⟨i, c⟩ ⟨⟨i', _⟩, c'⟩ eq
    obtain ⟨rfl, mem⟩ := (same i i' _ _).1 eq
    rw [lift_spec, lift_spec, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at mem
    exact congrArg (Sigma.mk i) mem.symm
  have range : T.conjClass '' T.rotationLifts g j = Set.range centre := by
    refine Set.ext fun _ => ⟨?_, fun ⟨⟨i, c⟩, eq⟩ =>
      ⟨_, (cones.mem_rotationLifts_iff hρ hg ne).2 ⟨i, _, _, _, spec i i.2, rfl⟩, eq⟩⟩
    rintro ⟨φ, mem, rfl⟩
    obtain ⟨i, γ, l, n, hl, rfl⟩ := (cones.mem_rotationLifts_iff hρ hg ne).1 mem
    have lies : Over i := ⟨l, n, hl⟩
    have power : x i ^ l = x i ^ k i := Subtype.ext <| pow_eq_pow_iff_modEq.2 <|
      cones.orderOf_monodromy hρ i ▸ pow_eq_pow_iff_modEq.1 (hl.2.trans (spec i lies).2.symm)
    refine ⟨⟨⟨i, lies⟩, QuotientGroup.mk (ρ γ)⟩, power ▸ (same ⟨i, lies⟩ i _ _).2 ⟨rfl, ?_⟩⟩
    rw [lift_spec, ← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [centres_eq_ncard, range, Set.ncard_range_of_injective injective, Nat.card_sigma,
    ← Finset.sum_subtype (Finset.univ.filter Over) (by simp [Over]) fun i => Nat.card (_ ⧸ zpowers (ρ (x i))),
    Finset.sum_filter]
  rfl

/-- If two periodic classes have the same numbers of centres, then their cone points have the same monodromies. -/
theorem exists_equiv [NeZero q] [Finite ι] [Finite ι'] {x' : ι' → T'.overgroup g'}
    {ρ' : T'.overgroup g' →* Multiplicative (ZMod q)} (cones' : IsConeSystem (T'.overgroup g') fun i => (x' i).1)
    (hρ' : IsMonodromy ρ') (hg : IsLift T T g) (hg' : IsLift T' T' g')
    (same : ∀ j < q, T.centres g j = T'.centres g' j) : ∃ e : ι ≃ ι', ∀ i, ρ' (x' (e i)) = ρ (x i) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  refine exists_equiv_of_sum_centresOver (cones.monodromy_ne_one hρ) (cones'.monodromy_ne_one hρ') fun b ne => ?_
  obtain ⟨j, lt, rfl⟩ : ∃ j < q, Multiplicative.ofAdd (j : ZMod q) = b := ⟨b.toAdd.val, ZMod.val_lt _, by simp⟩
  rw [← cones.centres_eq_sum hρ hg ne, ← cones'.centres_eq_sum hρ' hg' ne, same j lt]

end IsConeSystem

end MappingClasses
