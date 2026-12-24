import GraphIsomorphism.Groups.Definitions
import GraphIsomorphism.Groups.PartialHom

/-!
# Minimal normal subgroups

A minimal normal subgroup is abelian, or is the direct product of nonabelian simple groups of equal order. This, with
Schreier's conjecture, is all that we need in place of the O'Nan–Scott theorem (Theorem 5.2).
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Subgroup Pointwise

/-- By Schreier's conjecture, a perfect group acts on a finite nonabelian simple group by inner automorphisms. -/
theorem Schreier.exists_conj_eq (schreier : Schreier) {H T : Type} [Group H] [Group.IsPerfect H] [Group T] [Finite T]
    [IsSimpleGroup T] (nonabelian : ¬IsMulCommutative T) (f : H →* MulAut T) (g : H) : ∃ t, MulAut.conj t = f g :=
  let ⟨i, trivial⟩ := schreier T nonabelian
  (QuotientGroup.eq_one_iff (N := MulAut.conj.range) (f g)).1 <| mem_bot.1 <| trivial.le <|
    map_derivedSeries_le_derivedSeries ((QuotientGroup.mk' _).comp f) i ⟨g, by simp, rfl⟩

variable {P : Type} [Group P] {H K T : Subgroup P} {𝒯 I : Finset (Subgroup P)} {g : P} {n : ℕ}

theorem exists_of_mem_sup (n : H ≤ normalizer K) (hg : g ∈ H ⊔ K) : ∃ k ∈ K, k⁻¹ * g ∈ H := by
  rw [sup_comm, ← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left K H n] at hg
  obtain ⟨k, hk, h, hh, rfl⟩ := hg
  exact ⟨k, hk, by simpa using hh⟩

theorem card_sup_le (n : H ≤ normalizer K) : Nat.card ↥(K ⊔ H) ≤ Nat.card K * Nat.card H := by
  have := Set.natCard_mul_le (s := (K : Set P)) (t := H)
  rwa [← coe_mul_of_right_le_normalizer_left K H n] at this

theorem normal_sup (h : ∀ g : P, ∀ T ∈ 𝒯, MulAut.conj g • T ∈ 𝒯) : (𝒯.sup id).Normal := ⟨fun _ hx g =>
  Finset.sup_le (a := (𝒯.sup id).comap (MulAut.conj g).toMonoidHom)
    (fun T hT t ht => Finset.le_sup (f := id) (h g T hT) ⟨t, ht, rfl⟩) hx⟩

/-- The simple factors of a nonabelian minimal normal subgroup. Each has `n` elements. -/
structure SimpleFactors (𝒯 : Finset (Subgroup P)) (n : ℕ) : Prop where
  nonempty : 𝒯.Nonempty
  conjugate_mem : ∀ g : P, ∀ T ∈ 𝒯, MulAut.conj g • T ∈ 𝒯
  simple : ∀ T ∈ 𝒯, IsSimpleGroup T
  nonabelian : ∀ T ∈ 𝒯, ¬IsMulCommutative T
  commute : ∀ T ∈ 𝒯, ∀ U ∈ 𝒯, T ≠ U → T ≤ centralizer U
  card_eq : ∀ T ∈ 𝒯, Nat.card T = n

/-- If no nontrivial normal subgroup is abelian, then each of them contains such a product. -/
theorem exists_simpleFactors [Finite P] (semisimple : ∀ Z : Subgroup P, Z.Normal → Z ≤ centralizer Z → Z = ⊥)
    (normal : K.Normal) (ne : K ≠ ⊥) : ∃ 𝒯 n, SimpleFactors 𝒯 n ∧ 𝒯.sup id ≤ K := by
  obtain ⟨N, le, ⟨normal, ne⟩, minimal⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun N : Subgroup P => N.Normal ∧ N ≠ ⊥) K ⟨normal, ne⟩
  -- The factors are the nontrivial normal subgroups of `N` of least order.
  obtain ⟨T₀, least⟩ := exists_minimalFor_of_wellFoundedLT (fun T => T ≤ N ∧ N ≤ normalizer T ∧ T ≠ ⊥)
    (fun T : Subgroup P => Nat.card T) ⟨N, le_rfl, le_normalizer, ne⟩
  have h₀ := least.prop
  obtain ⟨𝒯, mem⟩ : ∃ 𝒯 : Finset (Subgroup P), ∀ T, T ∈ 𝒯 ↔ T ≤ N ∧ N ≤ normalizer T ∧ Nat.card T = Nat.card T₀ :=
    (Set.toFinite {T | T ≤ N ∧ N ≤ normalizer T ∧ Nat.card T = Nat.card T₀}).exists_finset
  have first : T₀ ∈ 𝒯 := (mem _).2 ⟨h₀.1, h₀.2.1, rfl⟩
  have nontrivial {T} (hT : T ∈ 𝒯) : T ≠ ⊥ := by rw [Ne, ← card_eq_one, ((mem T).1 hT).2.2, card_eq_one]; exact h₀.2.2
  have small {T U} (hT : T ∈ 𝒯) (le : U ≤ T) (n : N ≤ normalizer U) : U = ⊥ ∨ U = T :=
    or_iff_not_imp_left.2 fun ne => eq_of_le_of_card_ge le
      (((mem T).1 hT).2.2.trans_le (least.le ⟨le.trans ((mem T).1 hT).1, n, ne⟩))
  have conj (g : P) (T) (hT : T ∈ 𝒯) : MulAut.conj g • T ∈ 𝒯 := by
    obtain ⟨le, n, card⟩ := (mem T).1 hT
    rw [mem, ← Normal.conj_smul_eq_self g N, ← Nat.card_congr (equivSMul (MulAut.conj g) T).toEquiv]
    exact ⟨map_mono le, (map_mono n).trans (le_normalizer_map _), card⟩
  -- Two of them meet trivially, so they commute. Together they generate `N`.
  have commute (T) (hT : T ∈ 𝒯) (U) (hU : U ∈ 𝒯) (ne : T ≠ U) : T ≤ centralizer U := by
    obtain ⟨le, n, -⟩ := (mem T).1 hT
    obtain ⟨le', n', -⟩ := (mem U).1 hU
    have trivial : T ⊓ U = ⊥ := (small hT inf_le_left (le_normalizer_inf n n')).elim id fun e =>
      (small hU inf_le_right (le_normalizer_inf n n')).resolve_right fun e' => ne (e.symm.trans e')
    rw [← commutator_eq_bot_iff_le_centralizer, eq_bot_iff, ← trivial]
    exact le_inf (le_normalizer_iff_commutator_le_left.1 (le'.trans n))
      (le_normalizer_iff_commutator_le_right.1 (le.trans n'))
  have inside : 𝒯.sup id ≤ N := Finset.sup_le fun T hT => ((mem T).1 hT).1
  have generate : N ≤ 𝒯.sup id :=
    minimal ⟨normal_sup conj, ne_bot_of_le_ne_bot h₀.2.2 (Finset.le_sup (f := id) first)⟩ inside
  refine ⟨𝒯, _, ⟨⟨T₀, first⟩, conj, fun T hT => ?_, fun T hT abelian => ?_, commute, fun T hT => ((mem T).1 hT).2.2⟩,
    inside.trans le⟩
  · -- A normal subgroup of a factor is normal in `N`.
    refine Subgroup.isSimpleGroup_iff.2
      ⟨nontrivial hT, fun U le hU => small hT le (generate.trans (Finset.sup_le fun T' hT' => ?_))⟩
    obtain rfl | ne := eq_or_ne T' T
    · exact (normal_subgroupOf_iff_le_normalizer le).1 hU
    · exact (commute T' hT' T hT ne).trans ((centralizer_le le).trans (centralizer_le_normalizer _))
  · -- An abelian factor would lie in the center of `N`.
    have central : N ≤ centralizer T := generate.trans <| Finset.sup_le fun T' hT' => by
      obtain rfl | ne := eq_or_ne T' T
      exacts [le_centralizer T', commute T' hT' T hT ne]
    exact nontrivial hT (le_bot_iff.1 ((le_inf ((mem T).1 hT).1 (le_centralizer_iff.1 central)).trans_eq
      (semisimple (N ⊓ centralizer N) inferInstance fun x hx y hy => hx.2 y hy.1)))

namespace SimpleFactors

variable (h : SimpleFactors 𝒯 n)
include h

theorem sup_le_centralizer (sub : I ⊆ 𝒯) (hT : T ∈ 𝒯) (other : T ∉ I) : I.sup id ≤ centralizer T :=
  Finset.sup_le fun U hU => h.commute U (sub hU) T hT fun e => other (e ▸ hU)

theorem sup_le_normalizer (sub : I ⊆ 𝒯) : 𝒯.sup id ≤ normalizer (I.sup id : Subgroup P) :=
  Finset.sup_le fun T hT => by
    by_cases mem : T ∈ I
    · exact (Finset.le_sup (f := id) mem).trans le_normalizer
    · exact (le_centralizer_iff.1 (h.sup_le_centralizer sub hT mem)).trans (centralizer_le_normalizer _)

theorem disjoint_centralizer (hT : T ∈ 𝒯) : Disjoint T (centralizer T) := disjoint_def.2 fun {t} ht central => by
  have := h.simple T hT
  have trivial : center T = ⊥ :=
    (Normal.eq_bot_or_eq_top inferInstance).resolve_right (mt center_eq_top_iff.1 (h.nonabelian T hT))
  have mem : ⟨t, ht⟩ ∈ center T := mem_center_iff.2 fun y => Subtype.ext (central y y.2)
  simpa [trivial] using mem

/-- The product is direct. -/
theorem card_sup (sub : I ⊆ 𝒯) : Nat.card ↥(I.sup id) = n ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact card_bot
  | insert T I other ih =>
    obtain ⟨hT, sub⟩ := Finset.insert_subset_iff.1 sub
    have le := h.sup_le_centralizer sub hT other
    have commute (t u) : Commute (T.subtype t) ((I.sup id).subtype u) := le u.2 t t.2
    have inj := (MonoidHom.noncommCoprod_injective _ _ commute).2
      ⟨subtype_injective _, subtype_injective _, by simpa using (h.disjoint_centralizer hT).mono_right le⟩
    have card := Nat.card_congr (MonoidHom.ofInjective inj).toEquiv
    rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype, Nat.card_prod, ih sub, h.card_eq T hT] at card
    rw [Finset.sup_insert, id, ← card, Finset.card_insert_of_notMem other, _root_.pow_succ']

/-- The group permutes the factors. -/
theorem exists_perm : ∃ f : P →* Perm 𝒯, ∀ T ∈ 𝒯, f.ker ≤ normalizer T :=
  let _ : MulAction P (Subgroup P) := .compHom _ MulAut.conj
  let factors : SubMulAction P (Subgroup P) := ⟨𝒯, fun g T => h.conjugate_mem g T⟩
  ⟨MulAction.toPermHom P factors, fun T hT _ hg =>
    mem_normalizer_iff_map_conj_eq.2 (congrArg (fun σ : Perm 𝒯 => (σ ⟨T, hT⟩).1) (MonoidHom.mem_ker.1 hg))⟩

/-- A perfect group that normalizes every factor acts on the product by inner automorphisms. -/
theorem le_sup_centralizer [Finite P] (schreier : Schreier) [Group.IsPerfect H] (each : ∀ T ∈ 𝒯, H ≤ normalizer T) :
    H ≤ 𝒯.sup id ⊔ centralizer (𝒯.sup id : Subgroup P) := by
  classical
  -- On each factor, an element of `H` acts as an element of that factor does.
  have inner {T} (hT : T ∈ 𝒯) {g} (hg : g ∈ H) : ∃ t ∈ T, t⁻¹ * g ∈ centralizer T := by
    have := h.simple T hT
    obtain ⟨t, e⟩ :=
      schreier.exists_conj_eq (h.nonabelian T hT) (T.normalizerMonoidHom.comp (inclusion (each T hT))) ⟨g, hg⟩
    refine ⟨t, t.2, fun x hx => ?_⟩
    have same : t.1 * x * t.1⁻¹ = g * x * g⁻¹ := congrArg (fun a : MulAut T => (a ⟨x, hx⟩).1) e
    simpa [mul_assoc] using congrArg (t.1⁻¹ * · * g) same
  -- Dividing by these elements, one factor after another, leaves an element that centralizes them all.
  intro g hg
  have (I : Finset (Subgroup P)) (sub : I ⊆ 𝒯) : ∃ k ∈ I.sup id, ∀ T ∈ I, k⁻¹ * g ∈ centralizer T := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | insert T I other ih =>
      obtain ⟨hT, sub⟩ := Finset.insert_subset_iff.1 sub
      obtain ⟨k, hk, rest⟩ := ih sub
      obtain ⟨t, ht, here⟩ := inner hT hg
      have commute := h.sup_le_centralizer sub hT other hk
      refine ⟨t * k, by rw [Finset.sup_insert]; exact mul_mem_sup ht hk,
        (Finset.forall_mem_insert ..).2 ⟨?_, fun U hU => ?_⟩⟩
      · simpa [mul_assoc] using mul_mem (inv_mem commute) here
      · rw [commute t ht]
        simpa [mul_assoc] using mul_mem (inv_mem (h.commute T hT U (sub hU) (fun e => other (e ▸ hU)) ht)) (rest U hU)
  obtain ⟨k, hk, rest⟩ := this 𝒯 fun _ h => h
  have central : 𝒯.sup id ≤ centralizer {k⁻¹ * g} := Finset.sup_le fun T hT t ht =>
    mem_centralizer_singleton_iff.2 (rest T hT t ht)
  simpa using mul_mem_sup hk (mem_centralizer_iff.2 fun x hx => mem_centralizer_singleton_iff.1 (central hx))

end SimpleFactors

end GraphIsomorphism
