import DeepPinDefinitions
import Mathlib.Algebra.Group.Pi.Units

/-! The block fold for any monic T, as used in the fold stage of the deep pin. -/
open Polynomial Finset
namespace Fold
open DeepPin
open ComposedSoundness (Pr)
set_option linter.unusedSectionVars false
variable {F R : Type} [Field F] [Fintype R]

/-- Σ X^c G_c(T) -/
noncomputable def asm {b : ℕ} (T : F[X]) (G : Fin b → F[X]) : F[X] := ∑ c : Fin b, X ^ (c : ℕ) * (G c).comp T

lemma asm_deg {b m : ℕ} {T : F[X]} (hT : T.natDegree = b) (hb : 1 ≤ b) {G : Fin b → F[X]}
    (h : ∀ c, (G c).natDegree ≤ m) : (asm T G).natDegree + 1 ≤ b * (m + 1) := by
  have : (asm T G).natDegree ≤ b - 1 + m * b :=
    natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans (by
      rw [natDegree_X_pow, natDegree_comp, hT]
      have := c.2
      exact add_le_add (by omega) (Nat.mul_le_mul_right _ (h c)))
  rw [mul_add, mul_comm b m]; omega

lemma blocks {b : ℕ} {T : F[X]} (hm : T.Monic) (hT : T.natDegree = b) (hb : 1 ≤ b) :
    ∀ (m : ℕ) (f : F[X]), f.natDegree < b * (m + 1) →
      ∃ G : Fin b → F[X], f = asm T G ∧ ∀ c, (G c).natDegree ≤ m := by
  have base : ∀ f : F[X], f.natDegree < b → f = asm T fun c : Fin b => C (f.coeff c) := fun f h => by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' f h, Finset.sum_range]
    exact sum_congr rfl fun c _ => by rw [C_comp, mul_comm]
  intro m
  induction m with
  | zero => exact fun f h => ⟨_, base f (by simpa using h), fun c => by simp⟩
  | succ m ih =>
    intro f h
    obtain ⟨G, h1, h2⟩ := ih (f /ₘ T) (by
      rw [natDegree_divByMonic f hm, hT]
      have : 0 < b * (m + 1) := by positivity
      rw [mul_add b (m+1)] at h; omega)
    have h3 := base (f %ₘ T) (hT ▸ natDegree_modByMonic_lt f hm (by rintro rfl; simp at hT; omega))
    refine ⟨fun c => C ((f %ₘ T).coeff c) + X * G c, ?_, fun c => ?_⟩
    · conv_lhs => rw [← modByMonic_add_div f T, h1, h3]
      simp only [asm, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp; ring
    · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      have := h2 c
      rw [natDegree_X]; omega

/-- minimal polynomial of T on F[X]/p (divides the norm) -/
noncomputable def nu (T p : F[X]) : F[X] := minpoly F (AdjoinRoot.mk p T)

lemma aeval_mk (T p h : F[X]) : aeval (AdjoinRoot.mk p T) h = AdjoinRoot.mk p (h.comp T) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, aeval_comp]

lemma nu_spec (T : F[X]) {p : F[X]} (hp : p ≠ 0) :
    nu T p ≠ 0 ∧ (nu T p).natDegree ≤ p.natDegree ∧ p ∣ (nu T p).comp T := by
  have := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_, ?_⟩
  · refine (minpoly.natDegree_le _).trans ?_
    rw [(AdjoinRoot.powerBasis hp).finrank]; simp
  · rw [← AdjoinRoot.mk_eq_zero, ← aeval_mk]; exact minpoly.aeval _ _

/-- g_i/p = Σ X^c G_ic(T)/ν(T), deg G_ic ≤ m+σ (k = κ+1 = b (m+1)) -/
lemma frac {b m κ σ : ℕ} {T : F[X]} (hm : T.Monic) (hT : T.natDegree = b) (hk : κ + 1 = b * (m + 1))
    (π : PG F R) (hp : π.1 ≠ 0) (hn : nrm κ π ≤ σ) :
    ∃ r, ∃ G : R → Fin b → F[X], (nu T π.1).comp T = π.1 * r ∧ (∀ i, π.2 i * r = asm T (G i)) ∧
      ∀ i c, (G i c).natDegree ≤ m + σ := by
  have hb : 1 ≤ b := by rcases b with _ | b <;> simp_all
  obtain ⟨h0, h1, r, hr⟩ := nu_spec T hp
  have hp' : π.1.natDegree ≤ σ := (le_max_left _ _).trans hn
  have hd : r.natDegree + σ ≤ b * σ := by
    rcases eq_or_ne r 0 with rfl | r0
    · simpa using Nat.le_mul_of_pos_left σ hb
    have := congrArg natDegree hr
    rw [natDegree_comp, natDegree_mul hp r0, hT] at this
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    nlinarith [Nat.mul_le_mul_right b' (h1.trans hp')]
  have : ∀ i, ∃ G : Fin b → F[X], π.2 i * r = asm T G ∧ ∀ c, (G c).natDegree ≤ m + σ := fun i =>
    blocks hm hT hb _ _ (by
      have h2 : (π.2 i).natDegree - κ ≤ σ :=
        ((le_sup (f := fun i => (π.2 i).natDegree - κ) (mem_univ i)).trans (le_max_right _ _)).trans hn
      have := natDegree_mul_le (p := π.2 i) (q := r)
      have e : b * (m + σ + 1) = b * (m + 1) + b * σ := by ring
      omega)
  choose G h using this
  exact ⟨r, G, hr, fun i => (h i).1, fun i => (h i).2⟩

section Ring
variable {S : Type} [CommRing S] [Algebra F S] [Nontrivial S] {b : ℕ}

/-- S[X]/(T - ζ) -/
abbrev Rt (T : F[X]) (ζ : S) := AdjoinRoot (T.map (algebraMap F S) - C ζ)
noncomputable abbrev th (T : F[X]) (ζ : S) : Rt T ζ := AdjoinRoot.root _

structure Blk (T : F[X]) (b : ℕ) : Prop where
  mon : T.Monic
  deg : T.natDegree = b
  pos : 1 ≤ b

variable {T : F[X]}
lemma Blk.deg' (h : Blk T b) (ζ : S) : (T.map (algebraMap F S) - C ζ).natDegree = b := by
  rw [natDegree_sub_C, h.mon.natDegree_map, h.deg]

lemma Blk.mon' (h : Blk T b) (ζ : S) : (T.map (algebraMap F S) - C ζ).Monic :=
  (h.mon.map _).sub_of_left (degree_C_le.trans_lt (by
    rw [← natDegree_pos_iff_degree_pos, h.mon.natDegree_map, h.deg]; exact h.pos))

/-- coefficient of θ^c -/
noncomputable def co (h : Blk T b) (ζ : S) (c : ℕ) : Rt T ζ →ₗ[S] S :=
  lcoeff S c ∘ₗ AdjoinRoot.modByMonicHom (h.mon' ζ)

lemma co_mk (h : Blk T b) (ζ : S) (c : ℕ) (f : S[X]) (hf : f.natDegree < b) :
    co h ζ c (AdjoinRoot.mk _ f) = f.coeff c := by
  simp only [co, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  rw [(modByMonic_eq_self_iff (h.mon' ζ)).2 (degree_lt_degree (by rwa [h.deg']))]

lemma co_pow (h : Blk T b) (ζ : S) (c : ℕ) (d : ℕ) (hd : d < b) :
    co h ζ c (th T ζ ^ d) = if c = d then 1 else 0 := by
  rw [th, ← AdjoinRoot.mk_X, ← map_pow, co_mk h ζ c _ (by simpa using hd), coeff_X_pow]

lemma aeval_T (T : F[X]) (ζ : S) : aeval (th T ζ) T = algebraMap S _ ζ := by
  have := AdjoinRoot.mk_self (f := T.map (algebraMap F S) - C ζ)
  rw [← AdjoinRoot.aeval_eq, map_sub, aeval_map_algebraMap, aeval_C] at this
  exact sub_eq_zero.1 this

lemma aeval_cmp (T h : F[X]) (ζ : S) : aeval (th T ζ) (h.comp T) = algebraMap S _ (aeval ζ h) := by
  rw [aeval_comp, aeval_T, aeval_algebraMap_apply]

lemma aeval_asm (T : F[X]) (ζ : S) (G : Fin b → F[X]) :
    aeval (th T ζ) (asm T G) = ∑ c : Fin b, aeval ζ (G c) • th T ζ ^ (c : ℕ) := by
  simp only [asm, map_sum, map_mul, map_pow, aeval_X, aeval_cmp, Algebra.smul_def, mul_comm]

/-- places of θ have degree ≥ D when those of ζ do -/
theorem gen_th (T : F[X]) {ζ : S} {D : ℕ} (hζ : Gen F ζ D) : Gen F (th T ζ) D := fun p hp hd => by
  obtain ⟨h0, h1, r, hr⟩ := nu_spec T hp
  have := (hζ _ h0 (h1.trans_lt hd)).map (algebraMap S (Rt T ζ))
  rw [← aeval_cmp, hr, map_mul] at this
  exact isUnit_of_mul_isUnit_left this

/-- the extracted witness: coordinates of (g_i/p)(θ) in S[X]/(T - t0) -/
noncomputable def sstar (h : Blk T b) (t0 : S) (π : PG F R) : R → Fin b → S := fun i c =>
  co h t0 c (aeval (th T t0) (π.2 i) * Ring.inverse (aeval (th T t0) π.1))

lemma co_asm (h : Blk T b) (ζ : S) (G : Fin b → F[X]) (c : Fin b) :
    co h ζ c (aeval (th T ζ) (asm T G)) = aeval ζ (G c) := by
  rw [aeval_asm, map_sum]
  simp only [map_smul, co_pow h ζ _ _ (Fin.is_lt _), Fin.val_inj]
  simp

/-- on an honest commitment the extractor returns the witness -/
theorem sstar_honest (h : Blk T b) (t0 : S) (f : R → Fin b → F[X]) :
    sstar h t0 (1, fun i => asm T (f i)) = fun i c => aeval t0 (f i c) := by
  funext i c; simp [sstar, co_asm]

lemma sstar_eq (h : Blk T b) (t0 : S) {π : PG F R} {ν r : F[X]} {G : R → Fin b → F[X]}
    (h1 : ν.comp T = π.1 * r) (h2 : ∀ i, π.2 i * r = asm T (G i)) (hu : IsUnit (aeval t0 ν)) (i c) :
    aeval t0 ν * sstar h t0 π i c = aeval t0 (G i c) := by
  have e := aeval_cmp T ν t0
  rw [h1, map_mul] at e
  have hp : IsUnit (aeval (th T t0) π.1) := isUnit_of_mul_isUnit_left (e ▸ hu.map _)
  rw [sstar, ← smul_eq_mul, ← map_smul, ← co_asm h, ← h2, Algebra.smul_def, ← e, map_mul (aeval _)]
  congr 1
  linear_combination (aeval (th T t0) r * aeval (th T t0) (π.2 i)) * Ring.mul_inverse_cancel _ hp

lemma fit_key {ζ : S} {π : PG F R} {ν r : F[X]} {G : R → Fin b → F[X]}
    (h1 : ν.comp T = π.1 * r) (h2 : ∀ i, π.2 i * r = asm T (G i)) (τ : Rt T ζ →ₗ[S] S)
    {ψ : R → Rt T ζ} {β : R → Fin b → S} (hψ : ∀ i (c : Fin b), τ (ψ i * th T ζ ^ (c : ℕ)) = β i c)
    {y} (hf : Fit (th T ζ) ψ y π) : aeval ζ ν * τ y = ∑ i, ∑ c, β i c * aeval ζ (G i c) := by
  have e : aeval ζ ν • y = ∑ i, ψ i * aeval (th T ζ) (asm T (G i)) := by
    rw [Algebra.smul_def, ← aeval_cmp, h1, map_mul]
    simp only [← h2, map_mul, ← mul_assoc, ← sum_mul]
    rw [show ∑ i, ψ i * aeval (th T ζ) (π.2 i) = _ from hf]; ring
  rw [← smul_eq_mul, ← map_smul, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_asm, mul_sum, map_sum]
  exact sum_congr rfl fun c _ => by rw [mul_smul_comm, map_smul, hψ, smul_eq_mul, mul_comm]
end Ring

section Main
variable {S : Type} [CommRing S] [Algebra F S] [Nontrivial S] {b m κ σ : ℕ} {T : F[X]}

/-- **Fold step.** S = first-stage ring (K^J, or a field F[T]/M0), tr any functional.
A claim false on s* and a first message h passing the trace check give a nonzero Q of degree
≤ 2m+σ vanishing at every ζ where a y' with τ(y') = h(ζ) fits π. -/
theorem fold_step (hT : Blk T b) (hk : κ + 1 = b * (m + 1)) (t0 : S) (π : PG F R) (hp : π.1 ≠ 0)
    (hn : nrm κ π ≤ σ) (hu : IsUnit (aeval t0 (nu T π.1))) {K : Type} (tr : S → K)
    (Bh : R → Fin b → F[X]) (hB : ∀ i c, (Bh i c).natDegree ≤ m) (h : F[X]) (hh : h.natDegree ≤ 2 * m)
    (hy : tr (∑ i, ∑ c, aeval t0 (Bh i c) * sstar hT t0 π i c) ≠ tr (aeval t0 h)) :
    ∃ Q : F[X], Q ≠ 0 ∧ Q.natDegree ≤ 2 * m + σ ∧
      ∀ (K' : Type) [CommRing K'] [Algebra F K'] [Nontrivial K'] (ζ : K') (τ : Rt T ζ →ₗ[K'] K')
        (ψ : R → Rt T ζ) (y' : Rt T ζ),
        (∀ i (c : Fin b), τ (ψ i * th T ζ ^ (c : ℕ)) = aeval ζ (Bh i c)) → τ y' = aeval ζ h →
        Fit (th T ζ) ψ y' π → aeval ζ Q = 0 := by
  obtain ⟨r, G, h1, h2, h3⟩ := frac hT.mon hT.deg hk π hp hn
  refine ⟨nu T π.1 * h - ∑ i, ∑ c, Bh i c * G i c, fun h0 => hy (congrArg tr ?_), ?_, ?_⟩
  · have := congrArg (aeval t0) (sub_eq_zero.1 h0)
    simp only [map_mul, map_sum, ← sstar_eq hT t0 h1 h2 hu] at this
    refine hu.mul_left_cancel ?_
    rw [this]; simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring
  · have := (nu_spec T hp).2.1.trans ((le_max_left _ _).trans hn)
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun c _ =>
      natDegree_mul_le.trans ?_
    have := hB i c; have := h3 i c; omega
  · intro K' _ _ _ ζ τ ψ y' hψ hτ hf
    have := fit_key h1 h2 τ hψ hf
    simp only [map_sub, map_mul, map_sum, ← this, hτ, sub_self]

lemma Pr_root {K' : Type} [Field K'] [Algebra F K'] (Zs : Finset K') {Q : F[X]} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.natDegree ≤ d) : Pr (fun ζ : Zs => aeval ζ.1 Q = 0) ≤ (d : ℚ) / Zs.card := by
  classical
  unfold Pr
  rw [Fintype.card_coe]
  gcongr
  refine le_trans (card_le_card_of_injOn (t := (Q.aroots K').toFinset) (fun ζ => ζ.1) (fun ζ h => ?_)
    fun _ _ _ _ e => Subtype.ext e) ?_
  · have := ComposedSoundness.mf (mem_coe.1 h)
    simpa [hQ] using this
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hd))

/-- ν(t0) is a unit: case σ < D (all places of t0 have degree ≥ D) -/
lemma unit_of_gen {t0 : S} {D : ℕ} (h : Gen F t0 D) {p : F[X]} (hp : p ≠ 0) (hd : p.natDegree < D) :
    IsUnit (aeval t0 (nu T p)) := h _ (nu_spec T hp).1 ((nu_spec T hp).2.1.trans_lt hd)

lemma gen_of_minpoly {K' : Type} [Field K'] [Algebra F K'] {ζ : K'} {D : ℕ}
    (h : D ≤ (minpoly F ζ).natDegree) : Gen F ζ D := fun p hp hd =>
  Ne.isUnit fun e => absurd (natDegree_le_of_dvd (minpoly.dvd F ζ e) hp) (by omega)

lemma aeval_pi' {K J : Type} [Field K] [Algebra F K] (ζ : J → K) (p : F[X]) (j : J) :
    aeval ζ p j = aeval (ζ j) p := (aeval_algHom_apply (Pi.evalAlgHom F (fun _ => K) j) ζ p).symm

lemma gen_pi {K J : Type} [Field K] [Algebra F K] {ζ : J → K} {D : ℕ} (h : ∀ j, Gen F (ζ j) D) :
    Gen F ζ D := fun p hp hd => Pi.isUnit_iff.2 fun j => by
  rw [aeval_pi']; exact h j p hp hd

open Classical in
/-- completeness of the fold identity -/
theorem fold_complete {ζ : S} (τ : Rt T ζ →ₗ[S] S) (f Bh : R → Fin b → F[X]) {ψ : R → Rt T ζ}
    (hψ : ∀ i (c : Fin b), τ (ψ i * th T ζ ^ (c : ℕ)) = aeval ζ (Bh i c)) :
    τ (∑ i, ψ i * aeval (th T ζ) (asm T (f i))) = aeval ζ (∑ i, ∑ c, Bh i c * f i c) := by
  have := fit_key (π := (1, fun i => asm T (f i))) (ν := 1) (r := 1) (G := f) (by simp) (by simp) τ hψ
    (y := ∑ i, ψ i * aeval (th T ζ) (asm T (f i))) (by simp [Fit])
  simpa using this

/-- ψ exists for every monic T (τ = top coefficient is nondegenerate) -/
theorem psi_exists {K' : Type} [Field K'] [Algebra F K'] (hT : Blk T b) (ζ : K') (β : Fin b → K') :
    ∃ ψ : Rt T ζ, ∀ c : Fin b, co hT ζ (b - 1) (ψ * th T ζ ^ (c : ℕ)) = β c := by
  have := (hT.mon' ζ).finite_adjoinRoot
  let L : Rt T ζ →ₗ[K'] (Fin b → K') :=
    LinearMap.pi fun c => co hT ζ (b - 1) ∘ₗ LinearMap.mulRight K' (th T ζ ^ (c : ℕ))
  have hb := hT.pos
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ψ h => by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective ψ
    rw [← AdjoinRoot.mk_leftInverse (hT.mon' ζ) (AdjoinRoot.mk _ g), AdjoinRoot.modByMonicHom_mk] at h ⊢
    have hd := natDegree_modByMonic_lt g (hT.mon' ζ) (fun e => by
      have := hT.deg' ζ; rw [e] at this; simp at this; omega)
    rw [hT.deg'] at hd
    generalize g %ₘ _ = f at h hd
    have e : co hT ζ (b - 1) (AdjoinRoot.mk _ f * th T ζ ^ (b - 1 - f.natDegree)) = 0 :=
      congrFun h ⟨b - 1 - f.natDegree, by omega⟩
    rw [th, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, co_mk hT ζ _ _
      (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)), coeff_mul_X_pow',
      ite_eq_left (by omega), show b - 1 - (b - 1 - f.natDegree) = f.natDegree by omega] at e
    rw [leadingCoeff_eq_zero.1 e, map_zero]
  obtain ⟨ψ, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(AdjoinRoot.powerBasis' (hT.mon' ζ)).finrank]; simp [hT.mon.natDegree_map, hT.deg])).1 inj β
  exact ⟨ψ, fun c => congrFun h c⟩

/-- an explicit ψ for T = X^b -/
theorem psi_pow (hT : Blk (X ^ b : F[X]) b) (ζ : S) (β : Fin b → S) (c : Fin b) :
    co hT ζ (b - 1) ((∑ c' : Fin b, β c' • th (X ^ b : F[X]) ζ ^ (b - 1 - c')) * th _ ζ ^ (c : ℕ)) = β c := by
  have e : th (X ^ b : F[X]) ζ ^ b = algebraMap S _ ζ := by simpa using aeval_T (X ^ b : F[X]) ζ
  rw [sum_mul, map_sum, sum_eq_single c (fun d _ hd => ?_) (by simp)]
  · have := c.2
    rw [smul_mul_assoc, ← pow_add, map_smul, co_pow hT ζ _ _ (by omega), ite_eq_left (by omega)]; simp
  · have := c.2; have := d.2; have := Fin.val_ne_of_ne hd
    rw [smul_mul_assoc, ← pow_add, map_smul]
    by_cases h : (c : ℕ) < d
    · rw [co_pow hT ζ _ _ (by omega), ite_eq_right (by omega)]; simp
    · rw [show b - 1 - d + c = b + (c - d - 1) by omega, pow_add, e, ← Algebra.smul_def, map_smul,
        co_pow hT ζ _ _ (by omega), ite_eq_right (by omega)]; simp
end Main
end Fold
#print axioms Fold.fold_step
#print axioms Fold.gen_th
#print axioms Fold.psi_exists
#print axioms Fold.psi_pow
#print axioms Fold.sstar_honest
