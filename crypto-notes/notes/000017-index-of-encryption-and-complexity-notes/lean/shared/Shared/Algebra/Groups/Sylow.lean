import Shared.Algebra.Groups.Index
import Shared.Algebra.Groups.Pointwise

/-!
# Around Sylow's theorems

Forms of Sylow's theorems and of Frattini's argument for plain subgroups, by counting fixed points modulo `p`.
-/

open Finset MulAction Pointwise

variable {G α : Type*} [Group G] [MulAction G α] {p : ℕ}

/-- If `p` divides the size of every orbit inside an invariant set, then it divides the size of the set. -/
theorem MulAction.dvd_ncard_of_dvd_ncard_orbit [Finite α] {s : Set α} (hs : ∀ (g : G), ∀ a ∈ s, g • a ∈ s)
    (h : ∀ a ∈ s, p ∣ (orbit G a).ncard) : p ∣ s.ncard := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨s, rfl⟩ := s.toFinite.exists_finset_coe
  rw [Set.ncard_coe_finset, card_eq_sum_card_image (Quotient.mk (orbitRel G α))]
  refine dvd_sum (forall_mem_image.2 fun a ha => ?_)
  refine (h a ha).trans (Eq.dvd (.symm ?_))
  rw [← card_filter_mk_eq]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun e => let ⟨g, hg⟩ := Quotient.exact e; hg ▸ hs g a ha

variable (G) in
theorem Subgroup.exists_card_eq_pow_not_dvd_index [Finite G] (hp : p.Prime) :
    ∃ (H : Subgroup G) (k : ℕ), Nat.card H = p ^ k ∧ ¬p ∣ H.index :=
  have := Fact.mk hp
  let P : Sylow p G := default
  ⟨P, _, P.card_eq_multiplicity, P.not_dvd_index⟩

namespace IsPGroup

variable [hp : Fact p.Prime] [Finite G]

/-- **Sylow's second theorem.** A `p`-subgroup can be conjugated into any subgroup of index prime to `p`. -/
theorem exists_conj_mem {H K : Subgroup G} (h : IsPGroup p H) (hK : ¬p ∣ K.index) : ∃ g : G, ∀ x ∈ H, g⁻¹ * x * g ∈ K := by
  obtain ⟨⟨g⟩, hg⟩ := h.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ K) hK
  exact ⟨g, fun x hx => mul_assoc g⁻¹ x g ▸ QuotientGroup.eq.1 (hg ⟨x, hx⟩).symm⟩

/-- A nontrivial normal subgroup of a finite `p`-group meets the centre. -/
theorem exists_mem_center (h : IsPGroup p G) {N : Subgroup G} [hN : N.Normal] (hne : N ≠ ⊥) :
    ∃ g ∈ N, g ≠ 1 ∧ g ∈ Subgroup.center G := by
  let : MulAction G N :=
    { smul g x := ⟨g * x * g⁻¹, hN.conj_mem x x.2 g⟩
      one_smul x := Subtype.ext (show 1 * x.1 * 1⁻¹ = x by simp)
      mul_smul g k x := Subtype.ext (show g * k * x.1 * (g * k)⁻¹ = g * (k * x * k⁻¹) * g⁻¹ by simp [mul_assoc]) }
  by_contra! hc
  have e : fixedPoints G N = {1} := Set.eq_singleton_iff_unique_mem.2
    ⟨fun g => Subtype.ext (show g * 1 * g⁻¹ = 1 by simp), fun x hx => Subtype.ext <| not_not.1 fun h1 =>
      hc x x.2 h1 (Subgroup.mem_center_iff.2 fun g => mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hx g)))⟩
  obtain ⟨n, hn⟩ := iff_card.1 (h.to_subgroup N)
  have hd : p ∣ Nat.card N := hn ▸ dvd_pow_self p (by rintro rfl; exact hne (Subgroup.card_eq_one.1 hn))
  have := Nat.modEq_zero_iff_dvd.1 ((h.card_modEq_card_fixedPoints N).symm.trans (Nat.modEq_zero_iff_dvd.2 hd))
  exact hp.out.ne_one (by simpa [e] using this)

/-- **Frattini's argument.** If `P` is a Sylow subgroup of the normal subgroup `N`, then `G = N · N_G(P)`. -/
theorem normalizer_sup_eq_top {P N : Subgroup G} [hN : N.Normal] (h : IsPGroup p P) (hle : P ≤ N)
    (hP : ¬p ∣ P.relIndex N) : Subgroup.normalizer (P : Set G) ⊔ N = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have hg : IsPGroup p ((P.map (MulAut.conj g).toMonoidHom).subgroupOf N) := (h.map _).of_injective
    (N.subtype.subgroupComap _) fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  obtain ⟨n, hn⟩ := hg.exists_conj_mem hP
  have e : P.map (MulAut.conj (n.1⁻¹ * g)).toMonoidHom = P := by
    refine Subgroup.eq_of_le_of_card_ge ?_ (Subgroup.card_map_of_injective (MulAut.conj _).injective).ge
    rintro _ ⟨x, hx, rfl⟩
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using hn ⟨_, hN.conj_mem x (hle hx) g⟩ ⟨x, hx, rfl⟩
  have : n.1⁻¹ * g ∈ Subgroup.normalizer (P : Set G) := fun x =>
    (Subgroup.mem_map_iff_mem (f := (MulAut.conj (n.1⁻¹ * g)).toMonoidHom) (MulAut.conj _).injective).symm.trans (by rw [e]; rfl)
  simpa using mul_mem (Subgroup.mem_sup_right n.2) (Subgroup.mem_sup_left this)

end IsPGroup
