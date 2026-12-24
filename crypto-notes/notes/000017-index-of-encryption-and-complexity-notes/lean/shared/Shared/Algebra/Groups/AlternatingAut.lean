import Mathlib
import Shared.Algebra.Groups.Alternating
import Shared.Algebra.Groups.Sign
import Shared.Algebra.Groups.Subgroups

/-!
# Isomorphisms of alternating groups come from bijections of the points

On seven or more points, the 3-cycles are the elements of order three whose commutators all have order dividing `6!`. So an
isomorphism sends 3-cycles to 3-cycles. The images of the 3-cycles `(a b c)`, with `a` and `b` fixed, then have the form
`(p q r)` with `p` and `q` fixed, and `c ↦ r` is the bijection.
-/

open Finset Equiv Equiv.Perm
open scoped commutatorElement

variable {α β ι : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

namespace Equiv.Perm

variable {σ τ : Perm α}

/-- The order of a permutation that moves at most `k` points divides `k!`. -/
theorem pow_factorial_eq_one {k : ℕ} (h : #σ.support ≤ k) : σ ^ k.factorial = 1 := by
  obtain ⟨τ, e⟩ := (mem_range_ofSubtype_iff_forall (p := (· ∈ σ.support)) (σ := σ)).2 fun _ => mem_support.2
  have hτ : τ ^ k.factorial = 1 := orderOf_dvd_iff_pow_eq_one.1 <| orderOf_dvd_card.trans <| by
    rw [Fintype.card_perm, Fintype.card_coe]; exact Nat.factorial_dvd_factorial h
  simpa only [map_pow, e, map_one] using congrArg ofSubtype hτ

theorem IsThreeCycle.pow_three (h : σ.IsThreeCycle) : σ ^ 3 = 1 := h.orderOf ▸ pow_orderOf_eq_one σ

/-- A 3-cycle can be written down starting from any of its points. -/
theorem IsThreeCycle.exists_eq_threeCycle (h : σ.IsThreeCycle) {p q : α} (hpq : p ≠ q) (e : σ p = q) :
    ∃ r, p ≠ r ∧ q ≠ r ∧ σ = threeCycle p q r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := isThreeCycle_iff.1 h
  rw [threeCycle_apply hab hac hbc] at e
  split_ifs at e with ha hb hc
  · rw [ha, ← e]; exact ⟨c, hac, hbc, rfl⟩
  · rw [hb, ← e]; exact ⟨a, hab.symm, hac.symm, threeCycle_rotate hab hac hbc⟩
  · rw [hc, ← e]; exact ⟨b, hbc.symm, hab, (threeCycle_rotate hac.symm hbc.symm hab).symm⟩
  · exact (hpq e).elim

/-! ## Recognizing 3-cycles -/

/-- A commutator of order seven on an invariant set extends to a commutator whose order does not divide `6!`. -/
private theorem exists_commutator [DecidableEq ι] [Fintype ι] {x : ι → α} (hx : x.Injective) (s t : Perm ι)
    (hs : ∀ i, σ (x i) = x (s i)) (ht : sign t = 1) (h7 : ∀ i, (⁅s, t⁆ ^ 7) i = i) (h1 : ∃ i, ⁅s, t⁆ i ≠ i) :
    ∃ τ ∈ alternatingGroup α, ⁅σ, τ⁆ ^ Nat.factorial 6 ≠ 1 := by
  classical
  let H : Subgroup (Perm ι × Perm α) :=
    { carrier := {p | ∀ i, p.2 (x i) = x (p.1 i)}
      one_mem' _ := rfl
      mul_mem' {p _} h h' i := (congrArg p.2 (h' i)).trans (h _)
      inv_mem' {p} h i := inv_eq_iff_eq.2 (by simpa using (h (p.1⁻¹ i)).symm) }
  obtain ⟨τ, hτ, hH⟩ : ∃ τ, sign τ = 1 ∧ (t, τ) ∈ H :=
    ⟨t.extendDomain (.ofInjective x hx), (sign_extendDomain ..).trans ht, extendDomain_apply_image t (.ofInjective x hx)⟩
  refine ⟨τ, mem_alternatingGroup.2 hτ, fun e => ?_⟩
  have hs : (s, σ) ∈ H := hs
  have hc : (⁅s, t⁆, ⁅σ, τ⁆) ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hs hH) (H.inv_mem hs)) (H.inv_mem hH)
  have key (n : ℕ) (e : ⁅σ, τ⁆ ^ n = 1) : orderOf ⁅s, t⁆ ∣ n :=
    orderOf_dvd_of_pow_eq_one (Equiv.ext fun i => hx ((H.pow_mem hc n i).symm.trans (DFunLike.congr_fun e (x i))))
  have := Nat.eq_one_of_dvd_coprimes (by decide) (key _ e) (orderOf_dvd_of_pow_eq_one (Equiv.ext h7))
  simp [orderOf_eq_one_iff.1 this] at h1

theorem isThreeCycle_iff_commutator (h7 : 7 ≤ Fintype.card α) :
    σ.IsThreeCycle ↔ σ ≠ 1 ∧ σ ^ 3 = 1 ∧ ∀ τ ∈ alternatingGroup α, ⁅σ, τ⁆ ^ Nat.factorial 6 = 1 := by
  refine ⟨fun h => ⟨h.ne_one, h.pow_three, fun τ _ => pow_factorial_eq_one ?_⟩, fun ⟨h1, h3, h⟩ => ?_⟩
  · have := card_support_mul_le σ (τ * σ⁻¹ * τ⁻¹)
    rwa [card_support_conj, support_inv, h.card_support, ← mul_assoc, ← mul_assoc] at this
  have h3 (x : α) : σ (σ (σ x)) = x := by simpa [pow_succ] using DFunLike.congr_fun h3 x
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by simpa [Equiv.ext_iff] using h1
  have ha3 := h3 a
  contrapose! h
  obtain ⟨b, hb, hba⟩ : ∃ b, σ b ≠ b ∧ b ∉ [a, σ a, σ (σ a)] := by
    contrapose! h
    clear h3
    refine card_support_eq_three_iff.1 <| card_eq_three.2 ⟨a, σ a, σ (σ a), by grind, by grind, by grind, Finset.ext fun x => ?_⟩
    have := h x
    clear h
    simp only [mem_support, mem_insert, mem_singleton]
    grind
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
    ([a, σ a, σ (σ a), b, σ b, σ (σ b)].toFinset_card_le.trans_lt h7)
  have hb3 := h3 b
  have hc3 := h3 c
  clear h3
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or] at hba hc
  by_cases hc1 : σ c = c
  · have hl : [a, σ a, σ (σ a), b, σ b, σ (σ b), c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      and_intros <;> grind only
    exact exists_commutator (ι := Fin 7) (List.nodup_iff_injective_get.1 hl) (threeCycle 0 1 2 * threeCycle 3 4 5)
      (swap 2 5 * swap 3 4 * swap 0 4 * swap 0 6) (fun i => by fin_cases i; exacts [rfl, rfl, ha3, rfl, rfl, hb3, hc1])
      (by simp) (by decide +kernel) (by decide +kernel)
  · have hl : [a, σ a, σ (σ a), b, σ b, σ (σ b), c, σ c, σ (σ c)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      and_intros <;> grind only
    exact exists_commutator (ι := Fin 9) (List.nodup_iff_injective_get.1 hl)
      (threeCycle 0 1 2 * threeCycle 3 4 5 * threeCycle 6 7 8) (swap 0 3 * swap 5 7 * swap 2 7 * swap 1 5)
      (fun i => by fin_cases i; exacts [rfl, rfl, ha3, rfl, rfl, hb3, rfl, rfl, hc3])
      (by simp) (by decide +kernel) (by decide +kernel)

/-! ## 3-cycles with a common step -/

/-- Two 3-cycles whose product has order two have a step `p ↦ q` in common. -/
theorem IsThreeCycle.exists_common_step (hσ : σ.IsThreeCycle) (hτ : τ.IsThreeCycle) (h1 : σ * τ ≠ 1)
    (h2 : σ * τ * (σ * τ) = 1) : ∃ p, σ p ≠ p ∧ τ p = σ p := by
  by_cases h : ∃ u, σ u ≠ u ∧ τ u = u
  · obtain ⟨u, hu, hu'⟩ := h
    have h2 : σ (τ (σ u)) = u := by simpa [hu'] using DFunLike.congr_fun h2 u
    have h3 : σ (σ (σ u)) = u := by simpa [pow_succ] using DFunLike.congr_fun hσ.pow_three u
    exact ⟨σ u, σ.injective.ne hu, σ.injective (h2.trans h3.symm)⟩
  have e : σ.support = τ.support :=
    eq_of_subset_of_card_le (fun u hu => mem_support.2 fun e => h ⟨u, mem_support.1 hu, e⟩)
      (hτ.card_support.trans hσ.card_support.symm).le
  contrapose! h1
  ext p
  by_cases hp : p ∈ σ.support
  · have hpq := (mem_support.1 hp).symm
    obtain ⟨r, hpr, hqr, hr⟩ := hσ.exists_eq_threeCycle hpq rfl
    have hm : τ p ∈ σ.support := e ▸ apply_mem_support.2 (e ▸ hp)
    rw [hr, support_threeCycle hpq hpr hqr] at hm
    have : τ p = r := by simpa [mem_support.1 (e ▸ hp), h1 p hpq.symm] using hm
    rw [mul_apply, this, hr, threeCycle_apply hpq hpr hqr]
    simp [hpr.symm, hqr.symm]
  · have hp' : p ∉ τ.support := e ▸ hp
    rw [mul_apply, notMem_support.1 hp', notMem_support.1 hp, one_apply]

/-- If every two of five or more 3-cycles have a step in common, then all of them have. -/
private theorem exists_common_step {s : Finset ι} (hs : 5 ≤ #s) {T : ι → Perm α} (hT : Set.InjOn T s)
    (h3 : ∀ i ∈ s, (T i).IsThreeCycle) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ p, T i p ≠ p ∧ T j p = T i p) :
    ∃ p q, p ≠ q ∧ ∀ i ∈ s, T i p = q := by
  classical
  obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #s by omega)
  have : Nonempty α := let ⟨a, _⟩ := isThreeCycle_iff.1 (h3 i hi); ⟨a⟩
  choose! P hP hP' using h i hi
  obtain ⟨j, hj, k, hk, hjk, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := s.erase i) (t := (T i).support) (f := P)
    (by rw [card_erase_of_mem hi, (h3 i hi).card_support]; omega)
    fun j hj => mem_support.2 (hP j (mem_erase.1 hj).2 (mem_erase.1 hj).1.symm)
  obtain ⟨hji, hj⟩ := mem_erase.1 hj
  obtain ⟨hki, hk⟩ := mem_erase.1 hk
  have hpq := (hP j hj hji.symm).symm
  refine ⟨_, _, hpq, fun l hl => not_not.1 fun hne => ?_⟩
  have key (m) (hm : m ∈ s) (e : T m (P j) = T i (P j)) :
      T m = threeCycle (P j) (T i (P j)) (T l (T i (P j))) ∨ T m = threeCycle (P j) (T i (P j)) ((T l)⁻¹ (P j)) := by
    obtain ⟨r, hpr, hqr, hr⟩ := (h3 m hm).exists_eq_threeCycle hpq e
    obtain ⟨u, hu, hu'⟩ := h m hm l hl (by rintro rfl; exact hne e)
    rw [hr, threeCycle_apply hpq hpr hqr] at hu hu'
    split_ifs at hu hu' with h₁ h₂ h₃
    · exact (hne (by rwa [h₁] at hu')).elim
    · exact .inl (by rw [h₂] at hu'; rwa [hu'])
    · exact .inr (by rw [h₃] at hu'; rwa [inv_eq_iff_eq.2 hu'.symm])
    · exact (hu rfl).elim
  have h₁ := key i hi rfl
  have h₂ := key j hj (hP' j hj hji.symm)
  have h₃ := key k hk (e ▸ hP' k hk hki.symm)
  have hd : T j ≠ T i ∧ T k ≠ T i ∧ T j ≠ T k := ⟨mt (hT hj hi) hji, mt (hT hk hi) hki, mt (hT hj hk) hjk⟩
  clear * - h₁ h₂ h₃ hd
  grind only

end Equiv.Perm

namespace alternatingGroup

/-- An embedding of the alternating group that sends 3-cycles to 3-cycles comes from an embedding of the points. -/
theorem exists_injective_of_isThreeCycle (h7 : 7 ≤ Fintype.card α) (F : alternatingGroup α →* Perm β)
    (hF : Function.Injective F) (h3 : ∀ g, g.1.IsThreeCycle → (F g).IsThreeCycle) :
    ∃ e : α → β, e.Injective ∧ ∀ g x, F g (e x) = e (g.1 x) := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (show 1 < Fintype.card α by omega)
  let s : Finset α := {a, b}ᶜ
  have hs {c : α} : c ∈ s ↔ a ≠ c ∧ b ≠ c := by simp [s, eq_comm]
  have cycle (c) (hc : c ∈ s) := isThreeCycle_threeCycle hab (hs.1 hc).1 (hs.1 hc).2
  have app (c) (hc : c ∈ s) := threeCycle_apply hab (hs.1 hc).1 (hs.1 hc).2
  choose! t ht using fun c (hc : c ∈ s) =>
    (⟨⟨_, (cycle c hc).mem_alternatingGroup⟩, rfl⟩ : ∃ g : alternatingGroup α, g.1 = threeCycle a b c)
  have hT (c) (hc : c ∈ s) : (F (t c)).IsThreeCycle := h3 _ (ht c hc ▸ cycle c hc)
  have inj : Set.InjOn (fun c => F (t c)) s := fun c hc d hd e => by
    simpa [ht c hc, ht d hd, app c hc, app d hd, hab.symm] using congrArg (fun g : alternatingGroup α => g.1 b) (hF e)
  obtain ⟨p, q, hpq, step⟩ := exists_common_step (by rw [card_compl, card_pair hab]; omega) inj hT fun c hc d hd hcd => by
    obtain ⟨hac, hbc⟩ := hs.1 hc
    obtain ⟨had, hbd⟩ := hs.1 hd
    refine (hT c hc).exists_common_step (hT d hd) ?_ ?_ <;> simp only [← map_mul, Ne, map_eq_one_iff F hF]
    · intro e
      simpa [ht c hc, ht d hd, app c hc, app d hd, hab.symm, hac.symm] using congrArg (fun g : alternatingGroup α => g.1 a) e
    · refine Subtype.ext (Equiv.ext fun x => ?_)
      simp only [Subgroup.coe_mul, Subgroup.coe_one, mul_apply, one_apply, ht c hc, ht d hd]
      obtain rfl | rfl | rfl | rfl | h : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
        clear * -; grind only
      all_goals simp [app _ hc, app _ hd, hab.symm, hac.symm, hbc.symm, had.symm, hbd.symm, hcd, hcd.symm, *]
  have : Nonempty β := ⟨p⟩
  choose! r hpr hqr hr using fun c hc => (hT c hc).exists_eq_threeCycle hpq (step c hc)
  obtain ⟨e, ha, hb, hc⟩ : ∃ e : α → β, e a = p ∧ e b = q ∧ ∀ c ∈ s, e c = r c :=
    ⟨fun c => if a = c then p else if b = c then q else r c, by simp, by simp [hab], fun c hc => by simp [hs.1 hc]⟩
  have he : e.Injective := fun x y h => by
    have out (c) : c = a ∨ c = b ∨ c ∈ s ∧ p ≠ e c ∧ q ≠ e c := by
      by_cases h : c ∈ s
      · exact .inr (.inr ⟨h, hc c h ▸ hpr c h, hc c h ▸ hqr c h⟩)
      · rw [hs] at h; clear * - h; grind only
    have both (hx : x ∈ s) (hy : y ∈ s) : x = y := inj hx hy (by simp only [hr _ hx, hr _ hy, ← hc _ hx, ← hc _ hy, h])
    have hx := out x
    have hy := out y
    clear * - hx hy both h ha hb hpq
    grind only
  let H : Subgroup (alternatingGroup α) :=
    { carrier := {g | ∀ x, F g (e x) = e (g.1 x)}
      one_mem' _ := by simp
      mul_mem' {g g'} h h' x := by rw [map_mul, mul_apply, h', h]; rfl
      inv_mem' {g} h x := by rw [map_inv, inv_eq_iff_eq, h]; simp }
  have mem (c) (h : c ∈ s) : threeCycle a b c ∈ H.map (alternatingGroup α).subtype := by
    refine ⟨t c, fun x => ?_, ht c h⟩
    simp only [hr c h, ht c h, threeCycle, mul_apply, he.map_swap, ha, hb, hc c h]
  have linked (x : α) : ThreeCycleLinked (H.map (alternatingGroup α).subtype) a x := by
    obtain ⟨c, h, hx⟩ : ∃ c ∈ s, x ∈ ({a, b, c} : Finset α) := by
      by_cases h : x ∈ s
      · exact ⟨x, h, by simp⟩
      obtain ⟨c, hc⟩ := card_pos.1 (show 0 < #s by rw [card_compl, card_pair hab]; omega)
      exact ⟨c, hc, by rw [hs] at h; simp only [mem_insert, mem_singleton]; clear * - h; grind only⟩
    rw [← support_threeCycle hab (hs.1 h).1 (hs.1 h).2] at hx
    exact .inr ⟨_, mem c h, cycle c h, by simp [app c h, hab.symm], mem_support.1 hx⟩
  have E := equivalence_threeCycleLinked (H.map (alternatingGroup α).subtype)
  have le := alternatingGroup_le_of_threeCycle_connected fun x y => .single (E.trans (E.symm (linked x)) (linked y))
  exact ⟨e, he, fun g => (Subgroup.mem_map_iff_mem (K := H) (Subgroup.subtype_injective _)).1 (le g.2)⟩

/-- **On seven or more points, an isomorphism of alternating groups is a renaming of the points.** -/
theorem exists_equiv_of_mulEquiv (h : 7 ≤ Fintype.card α) (f : alternatingGroup α ≃* alternatingGroup β) :
    ∃ e : α ≃ β, ∀ g a, (f g).1 (e a) = e (g.1 a) := by
  have hβ : 7 ≤ Fintype.card β := by
    by_contra! hβ
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have h₁ := Fintype.card_le_of_injective _ (Subtype.val_injective.comp f.injective)
    rw [card_alternatingGroup, Fintype.card_perm] at h₁
    have h₂ : 5040 ≤ _ := Nat.factorial_le h
    have h₃ : _ ≤ 720 := Nat.factorial_le (Nat.le_of_lt_succ hβ)
    omega
  have h3 (g : alternatingGroup α) : g.1.IsThreeCycle → (f g).1.IsThreeCycle := by
    rw [isThreeCycle_iff_commutator h, isThreeCycle_iff_commutator hβ]
    generalize Nat.factorial 6 = n
    have key (x : alternatingGroup α) (n : ℕ) : (f x).1 ^ n = 1 ↔ x.1 ^ n = 1 := by
      simp only [← Subgroup.coe_pow, OneMemClass.coe_eq_one, ← map_pow, f.map_eq_one_iff]
    refine fun ⟨h1, h3, hc⟩ => ⟨fun e => h1 (by simpa using (key g 1).1 (by simp [e])), (key g 3).2 h3, fun τ hτ => ?_⟩
    have := (key ⁅g, f.symm ⟨τ, hτ⟩⁆ n).2 (hc _ (f.symm ⟨τ, hτ⟩).2)
    rwa [map_commutatorElement, f.apply_symm_apply] at this
  obtain ⟨e, he, hf⟩ := exists_injective_of_isThreeCycle h ((alternatingGroup β).subtype.comp f.toMonoidHom)
    (Subtype.val_injective.comp f.injective) h3
  refine ⟨.ofBijective e ⟨he, fun y => ?_⟩, hf⟩
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card α by omega)
  obtain ⟨τ, hτ, hy⟩ := exists_eqOn (swap (e a) y) (s := {e a}) (by rw [card_singleton]; omega)
  exact ⟨_, (hf (f.symm ⟨τ, hτ⟩) a).symm.trans (by simpa using hy)⟩

end alternatingGroup
