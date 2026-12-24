import MappingClasses.Closed.Periodic.Branched.HalfTwists
import MappingClasses.Periodic.Rank

/-!
# Filling in all punctures but one

A class that respects the remaining puncture descends to the filled surface, by the theorem of Dehn, Nielsen and Baer.
Each puncture that is filled in lowers the rank of the deck group by one.
-/

noncomputable section

namespace MappingClasses.Branched

open Equiv Triangulation

variable {S S' T T' : Triangulation} {φ : Perm Cusp} {x y : Cusp} {m : S.deck →* T.deck} {γ : S.deck}

/-- `m` is induced by filling in all punctures of `S` except the one under `x`. -/
structure Keeps (m : S.deck →* T.deck) (x : Cusp) : Prop where
  surjective : Function.Surjective m
  ker : m.ker = Subgroup.closure (around S '' {y | S.puncture y ≠ S.puncture x})
  loop : ∃ p, m (around S x) = around T p

namespace Keeps

theorem congr (h : Keeps m x) (same : S.puncture x = S.puncture y) : Keeps m y := by
  refine ⟨h.surjective, same ▸ h.ker, ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := puncture_eq_iff.1 same
  obtain ⟨p, eq⟩ := h.loop
  exact ⟨(m ⟨γ, hγ⟩).1 p, by rw [around_apply ⟨γ, hγ⟩, around_apply, map_mul, map_mul, map_inv, eq]⟩

theorem eq_one (h : Keeps m x) (other : S.puncture y ≠ S.puncture x) (fixed : γ.1 y = y) : m γ = 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_zpow_around fixed
  exact m.ker.zpow_mem (h.ker.ge (Subgroup.subset_closure (Set.mem_image_of_mem _ other))) k

theorem comp_deckEquiv (hφ : IsLift S' S φ) (h : Keeps m (φ x)) : Keeps (m.comp hφ.deckEquiv.toMonoidHom) x := by
  refine ⟨h.surjective.comp hφ.deckEquiv.surjective, ?_, by simpa [deckEquiv_around] using h.loop⟩
  apply Subgroup.map_injective (f := hφ.deckEquiv.toMonoidHom) hφ.deckEquiv.injective
  rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective hφ.deckEquiv.surjective, h.ker,
    MonoidHom.map_closure, Set.image_image]
  refine congrArg _ (Set.ext fun γ => φ.surjective.exists.trans ?_)
  simp [deckEquiv_around, hφ.puncture_eq_iff]

theorem deckEquiv_comp (hφ : IsLift T T' φ) (h : Keeps m x) : Keeps (hφ.deckEquiv.toMonoidHom.comp m) x :=
  have ⟨p, eq⟩ := h.loop
  ⟨hφ.deckEquiv.surjective.comp h.surjective, (m.ker_mulEquiv_comp hφ.deckEquiv).trans h.ker, φ p,
    by simp [eq, deckEquiv_around]⟩

/-- A class that takes one remaining puncture to the other descends to the filled surfaces. -/
theorem exists_descent {m' : S'.deck →* T'.deck} (h : Keeps m x) (hφ : IsLift S S' φ) (h' : Keeps m' (φ x))
    (one : ∀ p q, ∃ γ ∈ T.deck, γ p = q) :
    ∃ (ψ : Perm Cusp) (hψ : IsLift T T' ψ), ∀ γ, hψ.deckEquiv (m γ) = m' (hφ.deckEquiv γ) := by
  replace h' := h'.comp_deckEquiv hφ
  obtain ⟨θ, square⟩ : ∃ θ : T.deck ≃* T'.deck, ∀ γ, θ (m γ) = m' (hφ.deckEquiv γ) :=
    let e := QuotientGroup.liftEquiv m.ker h.surjective rfl
    let e' := QuotientGroup.liftEquiv m.ker h'.surjective (h.ker.trans h'.ker.symm)
    ⟨e.symm.trans e', fun γ => congrArg e' (e.symm_apply_apply γ)⟩
  obtain ⟨p, hp⟩ := h.loop
  obtain ⟨p', hp' : m' (hφ.deckEquiv _) = _⟩ := h'.loop
  obtain ⟨ψ, hψ, conj⟩ := exists_isLift_of_mulEquiv θ fun γ q eq => by
    obtain ⟨δ, hδ, rfl⟩ := one p q
    refine ⟨(θ ⟨δ, hδ⟩).1 p', congrArg Subtype.val (?_ : _ = around T' _)⟩
    rw [(Subtype.ext eq : γ = around T _), around_apply ⟨δ, hδ⟩, around_apply, map_mul, map_mul, map_inv, ← hp, square,
      hp']
  exact ⟨ψ, hψ, fun γ => (Subtype.ext (conj _)).trans (square γ)⟩

/-- Filling in a puncture raises the Euler characteristic by one. We count homomorphisms to the group of order two. -/
theorem size_eq (h : Keeps m x) : S.size / 6 + 1 = T.size / 6 + S.vertices := by
  classical
  obtain ⟨s, hs⟩ := S.exists_isTransversal
  obtain ⟨v, ⟨hv, same⟩, only⟩ := hs x
  let restrict : (S.deck →* Multiplicative (ZMod 2)) →* s.erase v → Multiplicative (ZMod 2) :=
    .pi fun p => .eval (around S p)
  have other (p : s.erase v) : S.puncture p ≠ S.puncture x := fun eq =>
    Finset.ne_of_mem_erase p.2 (only p ⟨Finset.mem_of_mem_erase p.2, eq⟩)
  -- The values on the loops around the other punctures can be prescribed freely.
  have joined (y) : ∃ χ : S.deck →* Multiplicative (ZMod 2), ∀ p, (χ (around S p)).toAdd =
      (if S.puncture p = S.puncture y then 1 else 0) - if S.puncture p = S.puncture x then 1 else 0 := by
    induction farey_connected x y with
    | refl => exact ⟨1, fun p => (sub_self _).symm⟩
    | tail _ edge ih =>
      obtain ⟨χ, hχ⟩ := ih
      obtain ⟨η, add, hη⟩ := S.exists_count_crossings edge
      refine ⟨χ * .mk' (fun γ => .ofAdd (η γ.1 : ZMod 2)) fun γ δ => by simp [add _ γ.2 _ δ.2], fun p => ?_⟩
      show (χ (around S p)).toAdd + (η (S.loop p) : ZMod 2) = _
      simp [hχ, hη]
  choose χ hχ using joined
  have onto : Function.Surjective restrict := fun a =>
    ⟨.mk' (fun γ => .ofAdd (∑ p, (a p).toAdd * (χ p γ).toAdd)) fun γ δ => by
      simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib, ofAdd_add], funext fun q => by
      have (p : s.erase v) : S.puncture q = S.puncture p ↔ q = p := ⟨fun eq => Subtype.ext
        ((hs p).unique ⟨Finset.mem_of_mem_erase q.2, eq⟩ ⟨Finset.mem_of_mem_erase p.2, rfl⟩), fun eq => eq ▸ rfl⟩
      show ∑ p, (a p).toAdd * (χ p (around S q)).toAdd = (a q).toAdd
      simp [hχ, other q, this]⟩
  -- The homomorphisms that vanish on these loops are those of the filled surface.
  have kernel : Nat.card (T.deck →* Multiplicative (ZMod 2)) = Nat.card restrict.ker := by
    refine Nat.card_congr <| (m.liftOfSurjective h.surjective).symm.trans <| subtypeEquivRight fun η =>
      ⟨fun le => funext fun p => le (h.eq_one (other p) (S.loop_apply_self p)), fun hη => ?_⟩
    rw [h.ker, Subgroup.closure_le]
    rintro _ ⟨y, ne, rfl⟩
    obtain ⟨p, hp, eq⟩ := (hs y).exists
    have : η (around S p) = 1 := congrFun hη ⟨p, Finset.mem_erase.2 ⟨fun e => ne (by rw [← eq, e, same]), hp⟩⟩
    obtain ⟨γ, hγ, rfl⟩ := puncture_eq_iff.1 eq
    simp [around_apply ⟨γ, hγ⟩, this]
  have count := restrict.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ onto).toEquiv, ← kernel, S.card_hom_deck,
    T.card_hom_deck, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_multiplicative,
    ZMod.card, ← pow_add] at count
  have := Nat.pow_right_injective le_rfl count
  have := Finset.card_erase_add_one hv
  have := hs.card_eq
  omega

end Keeps

end MappingClasses.Branched
