import CommittedClaimTrees
import Support.GoodSetReduction
import FlatHelperRounds

/-! PinP: PinOK with the pins met and s + |U| ≤ t, for raw coins with refusal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K] {x : ι → F} {v : ι → R → F} {κ : ℕ} {E : Finset ι} {π : PG F R}

lemma kerd (hE : Tr x E) (ha : κ < E.card) (r : Red π) {l} (hl : l ∈ dual x κ E) (l0 : l ≠ 0)
    (hc : cross π (pg x v E l) = 0) {T : Finset ι} (hT : T ⊆ E) (h : ∀ s ∈ T, s ∉ Ag x v π ∨ l s = 0) :
    T.card + κ + nrm κ π + 1 ≤ E.card := by
  obtain ⟨d, hd⟩ := PinRoundKnowledge.red_dvd r hc
  have p0 := r.1.ne_zero
  have g : ∀ i, (pg x v E l).2 i = π.2 i * d := fun i => mul_right_cancel₀ p0 (by
    have := congrFun hc i
    simp only [cross, Pi.zero_apply, hd] at this
    linear_combination -this)
  obtain ⟨s, hs⟩ := Function.ne_iff.1 l0
  have sE : s ∈ E := by_contra fun n => hs (hl.1 s n)
  have d0 : d ≠ 0 := fun e => by
    have := P_eval (x := x) sE l
    rw [show P x E l = π.1 * d from hd, e, mul_zero, eval_zero] at this
    exact mul_ne_zero hs (Z_ne hE sE) this.symm
  obtain ⟨m, hm⟩ : ∃ m, E.card = κ + m + 1 := ⟨E.card - κ - 1, by omega⟩
  obtain ⟨n1, n2⟩ := nrm_le.1 (pg_nrm (v := v) hl hm.le)
  rw [hd, natDegree_mul p0 d0] at n1
  have n3 : nrm κ π ≤ m - d.natDegree := nrm_le.2 ⟨by omega, fun i => by
    by_cases z : π.2 i = 0
    · simp [z]
    · have := n2 i
      rw [g, natDegree_mul z d0] at this; omega⟩
  have := natDegree_le_of_dvd (Z_dvd (hE.mono hT) (b := d) fun s hs => by
    by_cases a : s ∈ Ag x v π
    · have := P_eval (x := x) (hT hs) l
      rw [show P x E l = π.1 * d from hd, (h s hs).resolve_left (not_not.2 a), zero_mul, eval_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (r.ne a)
    · by_contra n
      refine a (mem_Ag.2 fun i => mul_right_cancel₀ n ?_)
      have := mem_Ag.1 (pg_Ag (x := x) (v := v) l (hT hs)) i
      rw [g, hd, eval_mul, eval_mul] at this
      linear_combination this) d0
  rw [Z_deg] at this
  omega

section
variable {A G : Type} [CommRing A] [Algebra F A] [Finite A] [AddCommGroup G] [Module F G] [Fintype G]
  {Θ Y : A} {Φ : R → A}
/-- the tested vector -/
noncomputable def Wq (x : ι → F) (v : ι → R → F) (Θ : A) (Φ : R → A) (Y : A) (s : ι) : A := quo Θ Φ Y (x s) (v s)

lemma chk_kill {W : ι → A} {γ : A →ₗ[F] G} {z : Fin κ → G} (h : ∀ s ∈ E, Chk x W γ z s) :
    ∀ b ∈ I x κ W E, γ b = 0 := by
  rintro _ ⟨l, hl, rfl⟩
  rw [Fintype.linearCombination_apply, map_sum]
  have : ∀ s, γ (l s • W s) = ∑ t : Fin κ, (l s * x s ^ (t : ℕ)) • z t := fun s => by
    by_cases e : s ∈ E
    · rw [map_smul, ← h s e, smul_sum]; simp only [mul_smul]
    · simp [hl.1 s e]
  simp only [this]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => by rw [← sum_smul, hl.2 t t.2, zero_smul]

/-- rank ≥ s + |U| -/
theorem unfit {a t : ℕ} (ha : κ < a) (r : Red π) (ht : nrm κ π ≤ t) (hΘ : Gen F Θ 2) :
    Pr (fun γ : A →ₗ[F] G => ∃ (z : Fin κ → G) (E : Finset ι), Tr x E ∧ E.card = a ∧
      (∀ s ∈ E, Chk x (Wq x v Θ Φ Y) γ z s) ∧ Fit Θ Φ Y π ∧ Ker x v κ (Wq x v Θ Φ Y) E π ∧
      t < nrm κ π + (E \ Ag x v π).card) ≤
      (Fintype.card ι).choose (t + 1 - nrm κ π) / (Fintype.card G : ℚ) ^ (t + 1) := by
  have : Module.Finite F A := Module.Finite.of_finite
  refine (union (powersetCard (t + 1 - nrm κ π) univ)
    (fun U => KR x κ (Wq x v Θ Φ Y) (Ag x v π ∪ U) (t + 1)) _ (fun U _ => Pr_KR x κ _ _ _) _ ?_).trans
    (by simp [div_eq_mul_inv])
  rintro γ ⟨z, E, hE, rfl, hc, hf, hk, hu⟩
  obtain ⟨l, l1, l2, l3⟩ := hk.1
  have k1 := kerd hE ha r l1 l2 (hk.2 l l1 l3) sdiff_subset fun s hs => .inl (mem_sdiff.1 hs).2
  have := card_sdiff_add_card_inter E (Ag x v π)
  obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := E ∩ Ag x v π) (n := κ + nrm κ π) (by omega)
  obtain ⟨U, u1, u2⟩ := exists_subset_card_eq (s := E \ Ag x v π) (n := t + 1 - nrm κ π) (by omega)
  have sE := s1.trans inter_subset_left
  have sA := s1.trans inter_subset_right
  have tE : S ∪ U ⊆ E := union_subset sE (u1.trans sdiff_subset)
  refine ⟨U, by simp [u2], ?_, fun b hb => chk_kill hc b (I_mono tE (extend (fun y hy => ?_) hb))⟩
  · refine le_trans ?_ (Submodule.finrank_mono (I_mono (union_subset_union_left sA)))
    have c : (S ∪ U).card = κ + (t + 1) := by
      rw [card_union_of_disjoint (disjoint_left.2 fun s a b => (mem_sdiff.1 (u1 b)).2 (sA a))]; omega
    refine (dual_ge (x := x) c).trans (le_of_eq ?_)
    have h1 := LinearMap.finrank_range_of_inj (f := Fintype.linearCombination F (Wq x v Θ Φ Y) ∘ₗ
      (dual x κ (S ∪ U)).subtype) ((injective_iff_map_eq_zero _).2 fun m hm => by_contra fun n => by
        have m1 := dual_mono tE m.2
        have := kerd hE ha r m1 (fun e => n (Subtype.ext e)) (hk.2 _ m1 (by
          simpa [Fintype.linearCombination_apply] using hm)) (T := E \ S) sdiff_subset fun s hs => by
            by_cases a : s ∈ U
            · exact .inl (mem_sdiff.1 (u1 a)).2
            · exact .inr (m.2.1 s (by simp [a, (mem_sdiff.1 hs).2]))
        rw [card_sdiff_of_subset sE] at this
        omega)
    rw [LinearMap.range_comp, Submodule.range_subtype] at h1
    exact h1.symm
  · simp only [mem_sdiff, mem_union, not_or] at hy
    obtain ⟨μ, a, b, c⟩ := canon (W := Wq x v Θ Φ Y) (κ := κ) (fun s => quo_mul (hΘ.unit le_rfl _) _)
      (hΘ.unit le_rfl) r one_ne_zero (by rw [Dl, show ∑ i, _ = _ from hf]; simp) (hE.mono sE) sA
      (by simp [s2]) (hy.1.resolve_right hy.2.2) hy.2.1
    refine ⟨μ, dual_mono (insert_subset_insert _ subset_union_left) a, b, ?_⟩
    rw [Fintype.linearCombination_apply, c]; exact zero_mem _

lemma quo_map {B : Type} [CommRing B] [Algebra F B] (f : A →ₐ[F] B) (hΘ : Gen F Θ 2) (a : F) (w : R → F) :
    f (quo Θ Φ Y a w) = quo (f Θ) (fun i => f (Φ i)) (f Y) a w := by
  have u := hΘ.unit le_rfl a
  have u' : IsUnit (algebraMap F B a - f Θ) := by simpa using u.map f
  refine u'.mul_right_cancel ?_
  rw [quo_mul u']
  simpa using congrArg f (quo_mul (Φ := Φ) (Y := Y) u w)
lemma fit_map {B : Type} [CommRing B] [Algebra F B] (f : A →ₐ[F] B) (h : Fit Θ Φ Y π) :
    Fit (f Θ) (fun i => f (Φ i)) (f Y) π := by
  simpa [Fit, aeval_algHom_apply] using congrArg f h
end

/-- what a agreements give -/
def OutP {A : Type} [CommRing A] [Algebra F A] (x : ι → F) (v : ι → R → F) (κ t : ℕ) (Θ : A) (Φ : R → A) (Y : A)
    (E : Finset ι) (π : PG F R) : Prop :=
  Fit Θ Φ Y π ∧ nrm κ π + (E \ Ag x v π).card ≤ t ∧ Ker x v κ (Wq x v Θ Φ Y) E π

/-- π is named by (ξ, φ, y0) for every claim algebra that contains these pins -/
def Named (G : Type) [AddCommGroup G] [Module F G] [Finite G] (ξ : J → K) (φ : J → R → K) (y0 : J → K)
    (x : ι → F) (v : ι → R → F) (κ a D t : ℕ) (ε : ℚ) (π : PG F R) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra F A] [Finite A] (Θ : A) (Φ : R → A) (Y : A) (f : J → A →ₐ[F] K),
    (∀ j, f j Θ = ξ j ∧ (∀ i, f j (Φ i) = φ j i) ∧ f j Y = y0 j) → Gen F Θ D →
    Pr (fun γ : A →ₗ[F] G => ∃ (z : Fin κ → G) (E : Finset ι), Tr x E ∧ E.card = a ∧
      (∀ s ∈ E, Chk x (Wq x v Θ Φ Y) γ z s) ∧ ¬ OutP x v κ t Θ Φ Y E π) ≤ ε

def PinP (G : Type) [AddCommGroup G] [Module F G] [Finite G] {Ω : Type} [Fintype Ω] (ok : Ω → Prop)
    (ξ : Ω → J → K) (φ : Ω → J → R → K) (x : ι → F) (v : ι → R → F) (κ a D σ0 t : ℕ) (εp ε : ℚ) : Prop :=
  ∃ bad : Ω → Prop, Pr bad ≤ εp ∧ ∀ ω, ok ω → ¬ bad ω → ∀ y0, ∃ π, Red π ∧ nrm κ π ≤ σ0 ∧
    Named G (ξ ω) (φ ω) y0 x v κ a D t ε π

lemma Pr_widen {C C' : Type} [Fintype C] [Fintype C'] {f : C → C'} (hf : Function.Injective f) (p : C → Prop) :
    Pr (fun c' => ∃ c, f c = c' ∧ p c) ≤ Pr p := by
  classical
  rcases isEmpty_or_nonempty C with e | e
  · rw [Pr_false fun _ ⟨c, _⟩ => e.elim c]; exact Pr_nonneg _
  unfold Pr
  refine div_le_div₀ (by positivity) ?_ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_le_of_injective f hf)
  exact_mod_cast le_trans (card_le_card fun c' h => by simpa [and_comm] using h) (card_image_le (f := f))

theorem pinP_of {G Ω Ω' : Type} [AddCommGroup G] [Module F G] [Fintype G] [Fintype Ω] [Fintype Ω']
    {ξ : Ω → J → K} {φ : Ω → J → R → K} {g : Ω' → Ω} (hg : Function.Injective g) {a D σ0 t : ℕ} {εp εg εw : ℚ}
    (H : SampledLists.PinOK G (fun ω => ξ (g ω)) (fun ω => φ (g ω)) x v κ a D σ0 εp εg) (ha : κ < a) (ht : σ0 ≤ t)
    (hD : 2 ≤ D) (hw : ∀ u ≤ t + 1, (Fintype.card ι).choose u / (Fintype.card G : ℚ) ^ (t + 1) ≤ εw) :
    PinP G (· ∈ Set.range g) ξ φ x v κ a D σ0 t εp (εg + εw) := by
  obtain ⟨bad, b1, b2⟩ := H
  refine ⟨_, (Pr_widen hg bad).trans b1, ?_⟩
  rintro _ ⟨ω, rfl⟩ n y0
  obtain ⟨π, r, hn, h⟩ := b2 ω (fun b => n ⟨ω, rfl, b⟩) y0
  refine ⟨π, r, hn, fun A _ _ _ Θ Φ Y f hf hΘ => ?_⟩
  have h2 : Gen F Θ 2 := fun p a b => hΘ p a (by omega)
  let e : A →ₗ[F] ((J → K) × A) × PUnit :=
    ((LinearMap.pi fun j => (f j).toLinearMap).prod LinearMap.id).prod 0
  have he : ∀ s, Wk x v (ξ (g ω)) (φ (g ω)) y0 Θ Φ Y (0 : (R → F) →ₗ[F] PUnit) s = e (Wq x v Θ Φ Y s) := fun s =>
    Prod.ext (Prod.ext (funext fun j => by
      show _ = f j (quo Θ Φ Y (x s) (v s))
      rw [quo_map _ h2, (hf j).1, (hf j).2.2, funext (hf j).2.1]; rfl) rfl) rfl
  have bal : Bal fun γ : (((J → K) × A) × PUnit) →ₗ[F] G => γ ∘ₗ e := by
    refine ⟨(J → K) →ₗ[F] G, inferInstance, ⟨0⟩, fun γ => γ ∘ₗ LinearMap.inl F _ _ ∘ₗ LinearMap.inl F _ _,
      fun γ γ' z => LinearMap.ext fun ⟨⟨c, b⟩, u⟩ => ?_, fun ⟨β, α⟩ =>
        ⟨(α.coprod (β - α ∘ₗ LinearMap.pi fun j => (f j).toLinearMap)).coprod 0, ?_⟩⟩
    · have z1 := LinearMap.congr_fun (congrArg Prod.fst z) b
      have z2 := LinearMap.congr_fun (congrArg Prod.snd z) (c - fun j => f j b)
      have : ((c, b), u) = e b + ((c - fun j => f j b, 0), 0) := by
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext j; simp [e]
        · simp [e]
      rw [this, map_add, map_add]
      exact congrArg₂ _ z1 z2
    · refine Prod.ext (LinearMap.ext fun b => ?_) (LinearMap.ext fun b => ?_) <;> simp [e]
  have k0 : ∀ l : ι → F, ∑ s, l s • e (Wq x v Θ Φ Y s) = 0 ↔ ∑ s, l s • Wq x v Θ Φ Y s = 0 := fun l => by
    simp only [← map_smul, ← map_sum]
    exact ⟨fun z => congrArg (fun c => c.1.2) z, fun z => by rw [z, map_zero]⟩
  have h1 := h A PUnit Θ Φ Y 0 hΘ
  rw [funext he] at h1
  have h3 : Pr (fun γ : A →ₗ[F] G => ∃ (z : Fin κ → G) (E : Finset ι), Tr x E ∧ E.card = a ∧
      (∀ s ∈ E, Chk x (Wq x v Θ Φ Y) γ z s) ∧ ¬ (Fit Θ Φ Y π ∧ Ker x v κ (Wq x v Θ Φ Y) E π)) ≤ εg := by
    rw [← bal.pr]
    refine (Pr_mono fun γ ⟨z, E, a1, a2, a3, a4⟩ => ⟨z, E, a1, a2, a3, fun k => a4 ⟨k.1, ?_⟩⟩).trans h1
    simpa only [Ker, k0] using k.2.2
  refine (Pr_mono fun γ ⟨z, E, a1, a2, a3, a4⟩ => ?_).trans (Pr_or h3
    ((unfit (x := x) (v := v) (G := G) (Φ := Φ) (Y := Y) ha r (hn.trans ht) h2).trans (hw _ (by omega))))
  by_cases k : Fit Θ Φ Y π ∧ Ker x v κ (Wq x v Θ Φ Y) E π
  · exact .inr ⟨z, E, a1, a2, a3, k.1, k.2, not_le.1 fun u => a4 ⟨k.1, u, k.2⟩⟩
  · exact .inl ⟨z, E, a1, a2, a3, k⟩

/-- all pins kill a nonzero vector of degree ≤ δ with chance ≤ ε -/
def Kill (F : Type) [Field F] [Algebra F K] {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K) (δ : ℕ)
    (ε : ℚ) : Prop := 0 ≤ ε ∧ ∀ b : R → F[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ δ) →
  Pr (fun ω => ∀ j, ∑ i, φ ω j i * aeval (ξ ω j) (b i) = 0) ≤ ε

/-- answers at the pins leave one tuple of a list, up to proportion -/
theorem uniq {Ω β : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {δ : ℕ} {ε L : ℚ}
    (H : Kill F ξ φ δ ε) (C : Finset β) (hC : (C.card : ℚ) ≤ L) (τ : β → PG F R)
    (hδ : ∀ a ∈ C, ∀ b ∈ C, ∀ i, (cross (τ a) (τ b) i).natDegree ≤ δ) :
    ∃ bad, Pr bad ≤ L ^ 2 / 2 * ε ∧ ∀ ω, ¬ bad ω → ∀ y : J → K, ∀ a ∈ C, ∀ b ∈ C,
      (∀ j, Fit (ξ ω j) (φ ω j) (y j) (τ a)) → (∀ j, Fit (ξ ω j) (φ ω j) (y j) (τ b)) → cross (τ a) (τ b) = 0 := by
  have := H.1
  refine ⟨_, (pair_union C (fun a b ω => cross (τ a) (τ b) ≠ 0 ∧
    ∀ j, ∑ i, φ ω j i * aeval (ξ ω j) (cross (τ a) (τ b) i) = 0) (fun a b ω e => ⟨fun z => e.1 (funext fun i => by
      rw [cross_swap, z]; simp), fun j => by
      simp only [cross_swap (τ a) (τ b), map_neg, mul_neg, sum_neg_distrib, e.2 j, neg_zero]⟩) H.1
    fun a h b h' _ => ?_).trans (by gcongr), fun ω hω y a h b h' f f' => by_contra fun n =>
      hω ⟨a, h, b, h', ?_, n, fun j => fit_col (f j) (f' j)⟩⟩
  · by_cases e : cross (τ a) (τ b) = 0
    · rw [Pr_false fun _ k => k.1 e]; exact H.1
    · exact (Pr_mono fun _ k => k.2).trans (H.2 _ e (hδ a h b h'))
  · rintro rfl; exact n (funext fun i => by simp [cross])

/-- L bounds the reduced fractions with norm ≤ σ0 and norm + unfitted ≤ t -/
def Cnt (x : ι → F) (v : ι → R → F) (κ a σ0 t : ℕ) (L : ℚ) : Prop :=
  ∃ C : Finset (PG F R), (C.card : ℚ) ≤ L ∧ ∀ π, π ∈ C ↔ Red π ∧ nrm κ π ≤ σ0 ∧ nrm κ π + uu x v a π ≤ t
def LaS (n κ a σ0 t : ℕ) : ℚ :=
  ∑ s ∈ range (σ0 + 1), (n.choose (κ + (2 * s + 1)) : ℚ) / (a - (t - s)).choose (κ + (2 * s + 1))
theorem cnt {a σ0 t : ℕ} (ha : κ + σ0 + t + 1 ≤ a) (ht : σ0 ≤ t) :
    Cnt x v κ a σ0 t (LaS (Fintype.card ι) κ a σ0 t) := by
  classical
  refine ⟨(fin_nrm (F := F) (R := R) κ σ0).toFinset.filter fun π => Red π ∧ nrm κ π + uu x v a π ≤ t, ?_,
    fun π => by simp; tauto⟩
  rw [card_eq_sum_card_fiberwise (f := nrm κ) (t := range (σ0 + 1)) fun π h => by
    simp at h ⊢; omega]
  push_cast
  refine sum_le_sum fun s hs => (class_card3 x v (κ := κ) (a := a) (σ := s) (u := t - s) (m := 2 * s + 1)
    (by omega) le_rfl (by have := mem_range.1 hs; omega) _ fun π h => by
      simp at h; exact ⟨h.1.2.1, by omega, by omega⟩).trans (le_of_eq ?_)
  have : (Fintype.card F : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Fintype.one_lt_card.ne')
  rw [LaFitted, show 2 * s + 2 - (2 * s + 1) = 1 by omega, pow_one, div_self this, mul_one]

lemma uu_le {a : ℕ} (hE : Tr x E) (ha : E.card = a) : uu x v a π ≤ (E \ Ag x v π).card := by
  classical
  have := card_sdiff_add_card_inter E (Ag x v π)
  have h := card_le_card (image_subset_image (f := x) (inter_subset_right (s₁ := E) (s₂ := Ag x v π)))
  rw [card_image_of_injOn (Tr.mono hE inter_subset_left)] at h
  unfold uu
  refine Nat.sub_le_iff_le_add.2 (le_trans (by omega) (Nat.add_le_add_left (le_trans h (le_of_eq ?_)) _))
  congr
end CommitFirst
#print axioms CommitFirst.pinP_of
#print axioms CommitFirst.uniq
#print axioms CommitFirst.cnt
