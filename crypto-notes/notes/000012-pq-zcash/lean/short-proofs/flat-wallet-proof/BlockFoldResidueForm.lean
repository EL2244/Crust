import BlockFoldMonic
import Support.SeededPinDefs

/-! Block fold for any basis and any k, residue form.
nu is the MINIMAL polynomial of T on F[X]/p. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Fold
open UniformProbability (Pr Pr_mono)
variable {F R : Type} [Field F] [Fintype R] {b : ℕ} {T : F[X]} {Xc : Fin b → F[X]}

/-- Σ X_c G_c(T) -/
noncomputable def asmX (T : F[X]) (Xc G : Fin b → F[X]) : F[X] := ∑ c, Xc c * (G c).comp T

lemma span_X (hX : ∀ c, (Xc c).degree = (c : ℕ)) (f : F[X]) (hf : f.degree < b) :
    ∃ a : Fin b → F, f = ∑ c, a c • Xc c := by
  have : ∀ n ≤ b, ∀ f : F[X], f.degree < (n : ℕ) → f ∈ Submodule.span F (Set.range Xc) := by
    intro n
    induction n with
    | zero => intro _ f h; simp at h; simp [h]
    | succ n ih =>
      intro hn f h
      have h1 := hX ⟨n, hn⟩
      have h2 : (Xc ⟨n, hn⟩).coeff n ≠ 0 := coeff_ne_zero_of_eq_degree h1
      rw [← sub_add_cancel f ((f.coeff n / (Xc ⟨n, hn⟩).coeff n) • Xc ⟨n, hn⟩)]
      refine add_mem (ih (by omega) _ ((degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      rcases hm.eq_or_lt with rfl | hm
      · simp [h2]
      · rw [coeff_sub, coeff_smul, (degree_lt_iff_coeff_zero _ _).1 h m hm,
          coeff_eq_zero_of_degree_lt (p := Xc _) (n := m) (by rw [h1]; exact_mod_cast hm)]
        simp
  obtain ⟨a, h⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (this b le_rfl f hf)
  exact ⟨a, h.symm⟩

lemma blocksX (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (m : ℕ) (f : F[X])
    (hf : f.natDegree < b * (m + 1)) : ∃ G, f = asmX T Xc G ∧ ∀ c, (G c).natDegree ≤ m := by
  obtain ⟨G, rfl, h⟩ := blocks hT.mon hT.deg hT.pos m f hf
  choose a ha using fun c : Fin b => span_X hX (X ^ (c : ℕ)) (by
    rw [degree_X_pow]; exact_mod_cast c.2)
  refine ⟨fun d => ∑ c, C (a c d) * G c, ?_, fun d => natDegree_sum_le_of_forall_le _ _ fun c _ =>
    (natDegree_C_mul_le _ _).trans (h c)⟩
  simp only [asm, asmX, ha, Polynomial.sum_comp, mul_comp, C_comp, mul_sum, sum_mul, smul_eq_C_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma asmX_deg (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) {m : ℕ} {G : Fin b → F[X]}
    (h : ∀ c, (G c).natDegree ≤ m) : (asmX T Xc G).natDegree + 1 ≤ b * (m + 1) := by
  have hb := hT.pos
  have : (asmX T Xc G).natDegree ≤ b - 1 + m * b :=
    natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans (by
      rw [natDegree_eq_of_degree_eq_some (hX c), natDegree_comp, hT.deg]
      have := c.2
      exact add_le_add (by omega) (Nat.mul_le_mul_right _ (h c)))
  rw [mul_add, mul_comm b m]; omega

section Ring
variable {S : Type} [CommRing S] [Algebra F S] [Nontrivial S]

/-- {r}: the representative of degree < b -/
noncomputable def rep (hT : Blk T b) (ζ : S) : Rt T ζ →ₗ[S] S[X] :=
  AdjoinRoot.modByMonicHom (hT.mon' ζ)
lemma mk_rep (hT : Blk T b) (ζ : S) (r : Rt T ζ) : AdjoinRoot.mk _ (rep hT ζ r) = r :=
  AdjoinRoot.mk_leftInverse (hT.mon' ζ) r
lemma rep_deg (hT : Blk T b) (ζ : S) (r : Rt T ζ) : (rep hT ζ r).natDegree < b := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
  have hb := hT.pos
  have hd := natDegree_modByMonic_lt g (hT.mon' ζ) (fun e => by
    have := hT.deg' ζ; rw [e] at this; simp at this; omega)
  rwa [hT.deg'] at hd
lemma rep_mk (hT : Blk T b) (ζ : S) (f : S[X]) (hf : f.natDegree < b) :
    rep hT ζ (AdjoinRoot.mk _ f) = f := Polynomial.ext fun c => co_mk hT ζ c f hf
lemma co_rep (hT : Blk T b) (ζ : S) (c : ℕ) (r : Rt T ζ) : co hT ζ c r = (rep hT ζ r).coeff c := rfl

lemma div_top {P f : S[X]} (hP : P.Monic) (hd : P.natDegree = b) (hf : f.natDegree + 2 ≤ 2 * b) {n : ℕ}
    (hn : b - 1 ≤ n) : (f /ₘ P).coeff n = 0 := by
  by_cases h : f.natDegree < b
  · rw [(divByMonic_eq_zero_iff hP).2 (degree_lt_degree (by omega)), coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_divByMonic _ hP]; omega)

lemma aeval_th (ζ : S) (f : F[X]) :
    aeval (th T ζ) f = AdjoinRoot.mk _ (f.map (algebraMap F S)) := by
  rw [← AdjoinRoot.aeval_eq, aeval_map_algebraMap]

/-- λ on polynomials over F of degree ≤ 2b-2 does not depend on ζ -/
lemma co_free (hT : Blk T b) (ζ : S) (f : F[X]) (hf : f.natDegree + 2 ≤ 2 * b) :
    co hT ζ (b - 1) (aeval (th T ζ) f) = algebraMap F S ((f %ₘ T).coeff (b - 1)) := by
  have hb := hT.pos
  have d1 : (f %ₘ T).natDegree < b := hT.deg ▸ natDegree_modByMonic_lt f hT.mon (by
    rintro rfl; have := hT.deg; simp at this; omega)
  have d2 : (f /ₘ T).natDegree < b := by rw [natDegree_divByMonic _ hT.mon, hT.deg]; omega
  conv_lhs => rw [← modByMonic_add_div f T]
  rw [map_add, map_mul, aeval_T, ← Algebra.smul_def, map_add, map_smul, aeval_th, aeval_th,
    co_mk _ _ _ _ (natDegree_map_le.trans_lt d1), co_mk _ _ _ _ (natDegree_map_le.trans_lt d2),
    coeff_map, coeff_map, div_top hT.mon hT.deg hf le_rfl]
  simp

lemma nondeg (hT : Blk T b) (ζ : S) (ψ : Rt T ζ)
    (h : ∀ c : Fin b, co hT ζ (b - 1) (ψ * th T ζ ^ (c : ℕ)) = 0) : ψ = 0 := by
  rw [← mk_rep hT ζ ψ] at h ⊢
  have hd := rep_deg hT ζ ψ
  generalize rep hT ζ ψ = f at h hd
  have e : co hT ζ (b - 1) (AdjoinRoot.mk _ f * th T ζ ^ (b - 1 - f.natDegree)) = 0 :=
    h ⟨b - 1 - f.natDegree, by omega⟩
  rw [th, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, co_mk hT ζ _ _
    (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)), coeff_mul_X_pow',
    ite_eq_left (by omega), show b - 1 - (b - 1 - f.natDegree) = f.natDegree by omega] at e
  rw [leadingCoeff_eq_zero.1 e, map_zero]

lemma aeval_asmX (ζ : S) (G : Fin b → F[X]) :
    aeval (th T ζ) (asmX T Xc G) = ∑ c, aeval ζ (G c) • aeval (th T ζ) (Xc c) := by
  simp only [asmX, map_sum, map_mul, aeval_cmp, Algebra.smul_def, mul_comm]
end Ring

/-- Xs is dual to Xc under λ, for every ring S and every ζ -/
def DualB (hT : Blk T b) (Xc Xs : Fin b → F[X]) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra F S] [Nontrivial S] (ζ : S) (c c' : Fin b),
    co hT ζ (b - 1) (aeval (th T ζ) (Xs c) * aeval (th T ζ) (Xc c')) = if c = c' then 1 else 0

theorem dual_exists (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) :
    ∃ Xs : Fin b → F[X], (∀ c, (Xs c).natDegree < b) ∧ DualB hT Xc Xs := by
  have := (hT.mon' (0 : F)).finite_adjoinRoot
  let L : Rt T (0 : F) →ₗ[F] (Fin b → F) :=
    LinearMap.pi fun c => co hT 0 (b - 1) ∘ₗ LinearMap.mulRight F (aeval (th T (0 : F)) (Xc c))
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ψ h => nondeg hT 0 ψ fun c => by
    obtain ⟨a, ha⟩ := span_X hX (X ^ (c : ℕ)) (by rw [degree_X_pow]; exact_mod_cast c.2)
    have e := congrArg (aeval (th T (0 : F))) ha
    rw [map_pow, aeval_X, map_sum] at e
    rw [e, mul_sum, map_sum]
    refine sum_eq_zero fun d _ => ?_
    have : co hT 0 (b - 1) (ψ * aeval (th T (0 : F)) (Xc d)) = 0 := congrFun h d
    rw [map_smul, mul_smul_comm, map_smul, this, smul_zero]
  choose ψ h using (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(AdjoinRoot.powerBasis' (hT.mon' (0 : F))).finrank]; simp [hT.deg])).1 inj
  refine ⟨fun c => rep hT 0 (ψ (Pi.single c 1)), fun c => rep_deg hT 0 _, fun S _ _ _ ζ c c' => ?_⟩
  have hd : (rep hT 0 (ψ (Pi.single c 1)) * Xc c').natDegree + 2 ≤ 2 * b := by
    have := natDegree_mul_le (p := rep hT 0 (ψ (Pi.single c 1))) (q := Xc c')
    have := rep_deg hT 0 (ψ (Pi.single c 1))
    have := natDegree_eq_of_degree_eq_some (hX c')
    have := c'.2
    omega
  have e0 := co_free hT (0 : F) _ hd
  rw [map_mul, AdjoinRoot.aeval_eq, mk_rep] at e0
  have e1 : co hT 0 (b - 1) (ψ (Pi.single c 1) * aeval (th T (0 : F)) (Xc c')) = _ :=
    congrFun (h (Pi.single c 1)) c'
  rw [← map_mul, co_free hT ζ _ hd, show coeff _ _ = _ from e0.symm.trans e1, Pi.single_apply]
  simp [eq_comm]

/-- ψ = Σ_c β_c X*_c(θ) meets the hypothesis of `folded_coeff_match` -/
theorem DualB.psi {hT : Blk T b} {Xs : Fin b → F[X]} (h : DualB hT Xc Xs) {S : Type} [CommRing S]
    [Algebra F S] [Nontrivial S] (ζ : S) (β : Fin b → S) (c : Fin b) :
    co hT ζ (b - 1) ((∑ d, β d • aeval (th T ζ) (Xs d)) * aeval (th T ζ) (Xc c)) = β c := by
  simp only [sum_mul, map_sum, smul_mul_assoc, map_smul, h S ζ]
  simp

lemma asmX_inj (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) {G G' : Fin b → F[X]}
    (e : asmX T Xc G = asmX T Xc G') : G = G' := by
  obtain ⟨Xs, -, h⟩ := dual_exists hT hX
  have k : ∀ G c, co hT (X : F[X]) (b - 1) (aeval (th T X) (Xs c) * aeval (th T X) (asmX T Xc G)) =
      G c := fun G c => by
    simp only [aeval_asmX, mul_sum, map_sum, mul_smul_comm, map_smul, h F[X] X]
    simp
  exact funext fun c => by rw [← k G, e, k]

/-- g_i ν(T)/p = Σ_c X_c Γ_ic(T) -/
def Dec (T : F[X]) (Xc : Fin b → F[X]) (π : PG F R) (r : F[X]) (Γ : R → Fin b → F[X]) : Prop :=
  (nu T π.1).comp T = π.1 * r ∧ ∀ i, π.2 i * r = asmX T Xc (Γ i)

noncomputable def Gam (T : F[X]) (Xc : Fin b → F[X]) (π : PG F R) : R → Fin b → F[X] :=
  Classical.epsilon fun Γ => ∃ r, Dec T Xc π r Γ

variable {κ σ : ℕ} {π : PG F R}

lemma dec_exists (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0)
    (hn : nrm κ π ≤ σ) : ∃ r Γ, Dec T Xc π r Γ ∧ ∀ i c, (Γ i c).natDegree ≤ κ / b + σ := by
  have hb := hT.pos
  obtain ⟨h0, h1, r, hr⟩ := nu_spec T hp
  obtain ⟨hp', hg⟩ := nrm_le.1 hn
  have hd : r.natDegree + σ ≤ b * σ := by
    rcases eq_or_ne r 0 with rfl | r0
    · simpa using Nat.le_mul_of_pos_left σ hb
    have := congrArg natDegree hr
    rw [natDegree_comp, natDegree_mul hp r0, hT.deg] at this
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    nlinarith [Nat.mul_le_mul_right b' (h1.trans hp')]
  choose G h using fun i => blocksX hT hX (κ / b + σ) (π.2 i * r) (by
    have := hg i
    have := natDegree_mul_le (p := π.2 i) (q := r)
    have e : b * (κ / b + σ + 1) = b * (κ / b + 1) + b * σ := by ring
    have := Nat.lt_mul_div_succ κ hb
    omega)
  exact ⟨r, G, ⟨hr, fun i => (h i).1⟩, fun i => (h i).2⟩

theorem Dec.eq_Gam (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0) {r Γ}
    (h : Dec T Xc π r Γ) : Gam T Xc π = Γ := by
  obtain ⟨r', h'⟩ := Classical.epsilon_spec (p := fun Γ => ∃ r, Dec T Xc π r Γ) ⟨Γ, r, h⟩
  obtain rfl : r' = r := mul_left_cancel₀ hp (h'.1.symm.trans h.1)
  exact funext fun i => asmX_inj hT hX ((h'.2 i).symm.trans (h.2 i))

theorem gam_spec (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0) :
    ∃ r, Dec T Xc π r (Gam T Xc π) := by
  obtain ⟨r, Γ, h, -⟩ := dec_exists (κ := 0) hT hX hp le_rfl
  exact ⟨r, h.eq_Gam hT hX hp ▸ h⟩

theorem gam_deg (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0)
    (hn : nrm κ π ≤ σ) (i c) : (Gam T Xc π i c).natDegree ≤ κ / b + σ := by
  obtain ⟨r, Γ, h, h'⟩ := dec_exists hT hX hp hn
  rw [h.eq_Gam hT hX hp]; exact h' i c

lemma nu_monic {p : F[X]} (hp : p ≠ 0) : (nu T p).Monic :=
  have := (AdjoinRoot.powerBasis hp).finite
  minpoly.monic (Algebra.IsIntegral.isIntegral _)
lemma nu_one : nu T 1 = 1 := (nu_monic one_ne_zero).natDegree_eq_zero.1
  (by simpa using (nu_spec T one_ne_zero).2.1)

theorem gam_honest (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (f : R → Fin b → F[X]) :
    Gam T Xc (1, fun i => asmX T Xc (f i)) = f :=
  Dec.eq_Gam (r := 1) hT hX one_ne_zero ⟨by simp [nu_one], by simp⟩

variable {K : Type} [Field K] [Algebra F K]

/-- Ψ = h ν - Σ B̂ Γ -/
noncomputable def Psi (T : F[X]) (Xc : Fin b → F[X]) (h : K[X]) (Bh : R → Fin b → K[X]) (π : PG F R) :
    K[X] :=
  h * (nu T π.1).map (algebraMap F K) - ∑ i, ∑ c, Bh i c * (Gam T Xc π i c).map (algebraMap F K)

lemma fit_keyX {S : Type} [CommRing S] [Algebra F S] [Nontrivial S] {ζ : S} {r Γ} (h : Dec T Xc π r Γ)
    (τ : Rt T ζ →ₗ[S] S) {ψ : R → Rt T ζ} {y} (hf : Fit (th T ζ) ψ y π) :
    τ y * aeval ζ (nu T π.1) = ∑ i, ∑ c, τ (ψ i * aeval (th T ζ) (Xc c)) * aeval ζ (Γ i c) := by
  have e : aeval ζ (nu T π.1) • y = ∑ i, ψ i * aeval (th T ζ) (asmX T Xc (Γ i)) := by
    rw [Algebra.smul_def, ← aeval_cmp, h.1, map_mul]
    simp only [← h.2, map_mul, ← mul_assoc, ← sum_mul]
    rw [show ∑ i, ψ i * aeval (th T ζ) (π.2 i) = _ from hf]; ring
  rw [mul_comm, ← smul_eq_mul, ← map_smul, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_asmX, mul_sum, map_sum]
  exact sum_congr rfl fun c _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

theorem folded_coeff_match (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0) (h : K[X])
    (Bh : R → Fin b → K[X]) (ζ : K) {ψ : R → Rt T ζ} {y' : Rt T ζ}
    (hψ : ∀ i c, co hT ζ (b - 1) (ψ i * aeval (th T ζ) (Xc c)) = (Bh i c).eval ζ)
    (hy : co hT ζ (b - 1) y' = h.eval ζ) (hf : Fit (th T ζ) ψ y' π) :
    (Psi T Xc h Bh π).eval ζ = 0 := by
  obtain ⟨r, hr⟩ := gam_spec hT hX hp
  have := fit_keyX hr (co hT ζ (b - 1)) hf
  simp only [hψ, hy] at this
  simp only [Psi, eval_sub, eval_mul, eval_finsetSum, eval_map_algebraMap, this, sub_self]

theorem psi_deg (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0) (hn : nrm κ π ≤ σ)
    {h : K[X]} {Bh : R → Fin b → K[X]} {dh dB : ℕ} (hh : h.natDegree ≤ dh)
    (hB : ∀ i c, (Bh i c).natDegree ≤ dB) :
    (Psi T Xc h Bh π).natDegree ≤ max dh (dB + κ / b) + σ := by
  have := (nu_spec T hp).2.1.trans (nrm_le.1 hn).1
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
  · rw [natDegree_map]; omega
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun c _ =>
    natDegree_mul_le.trans ?_
  have := hB i c; have := gam_deg hT hX hp hn i c
  rw [natDegree_map]; omega

/-- the ζ round -/
theorem fold_round (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hp : π.1 ≠ 0) (h : K[X])
    (Bh : R → Fin b → K[X]) (Zs : Finset K) (ψ : (ζ : K) → R → Rt T ζ)
    (hψ : ∀ ζ ∈ Zs, ∀ i c, co hT ζ (b - 1) (ψ ζ i * aeval (th T ζ) (Xc c)) = (Bh i c).eval ζ)
    (h0 : Psi T Xc h Bh π ≠ 0) {d : ℕ} (hd : (Psi T Xc h Bh π).natDegree ≤ d) :
    Pr (fun ζ : Zs => ∃ y', co hT ζ.1 (b - 1) y' = h.eval ζ.1 ∧ Fit (th T ζ.1) (ψ ζ.1) y' π) ≤
      (d : ℚ) / Zs.card := by
  refine le_trans (Pr_mono ?_) (Fold.Pr_root (F := K) Zs h0 hd)
  rintro ζ ⟨y', a1, a2⟩
  simpa using folded_coeff_match hT hX hp h Bh ζ.1 (hψ _ ζ.2) a1 a2

/-- completeness of the fold -/
theorem fold_completeX (hT : Blk T b) (ζ : K) (f : R → Fin b → F[X]) (Bh : R → Fin b → K[X])
    {ψ : R → Rt T ζ}
    (hψ : ∀ i c, co hT ζ (b - 1) (ψ i * aeval (th T ζ) (Xc c)) = (Bh i c).eval ζ) :
    co hT ζ (b - 1) (∑ i, ψ i * aeval (th T ζ) (asmX T Xc (f i))) =
      (∑ i, ∑ c, Bh i c * (f i c).map (algebraMap F K)).eval ζ := by
  have := fit_keyX (π := (1, fun i => asmX T Xc (f i))) (r := 1) (Γ := f) (Xc := Xc)
    ⟨by simp [nu_one], by simp⟩ (co hT ζ (b - 1)) (ψ := ψ)
    (y := ∑ i, ψ i * aeval (th T ζ) (asmX T Xc (f i))) (by simp [Fit])
  simp only [hψ, nu_one, map_one, mul_one] at this
  simp only [this, eval_finsetSum, eval_mul, eval_map_algebraMap]

section ClaimAtPlace
variable {S : Type} [CommRing S] [Algebra F S]
/-- Ω(π) = Γ/ν at t0 -/
noncomputable def Om (T : F[X]) (Xc : Fin b → F[X]) (t0 : S) (π : PG F R) : R → Fin b → S :=
  fun i c => aeval t0 (Gam T Xc π i c) * Ring.inverse (aeval t0 (nu T π.1))

theorem om_honest (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (t0 : S) (f : R → Fin b → F[X]) :
    Om T Xc t0 (1, fun i => asmX T Xc (f i)) = fun i c => aeval t0 (f i c) := by
  funext i c; simp [Om, gam_honest hT hX, nu_one]

/-- h and B̂ over K, S a K-algebra -/
theorem claim_of_psi_K [Algebra K S] [IsScalarTower F K S] {t0 : S} {D1 : ℕ} (ht : Gen F t0 D1) (hp : π.1 ≠ 0)
    (hn : nrm κ π < D1) {h : K[X]} {Bh : R → Fin b → K[X]} (h0 : Psi T Xc h Bh π = 0) :
    aeval t0 h = ∑ i, ∑ c, aeval t0 (Bh i c) * Om T Xc t0 π i c := by
  have hu := ht _ (nu_spec T hp).1 (((nu_spec T hp).2.1.trans (nrm_le.1 le_rfl).1).trans_lt hn)
  have := congrArg (aeval t0) (sub_eq_zero.1 h0)
  simp only [map_mul, map_sum, aeval_map_algebraMap] at this
  simp only [Om, ← mul_assoc, ← sum_mul, ← this]
  rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- h and B̂ over F, ζ in K, S any F-algebra -/
theorem claim_of_psi_F {t0 : S} {D1 : ℕ} (ht : Gen F t0 D1) (hp : π.1 ≠ 0)
    (hn : nrm κ π < D1) {h : F[X]} {Bh : R → Fin b → F[X]}
    (h0 : Psi T Xc (h.map (algebraMap F K)) (fun i c => (Bh i c).map (algebraMap F K)) π = 0) :
    aeval t0 h = ∑ i, ∑ c, aeval t0 (Bh i c) * Om T Xc t0 π i c := by
  refine claim_of_psi_K (K := F) ht hp hn (map_injective _ (algebraMap F K).injective ?_)
  simpa [Psi, Polynomial.map_sum] using h0

end ClaimAtPlace

theorem reduced_pi_degree (hT : Blk T b) (hX : ∀ c, (Xc c).degree = (c : ℕ)) (hr : Red π) {H : ℕ}
    (hk : κ + 1 = b * H) (h : ∀ i c, ∃ q : F[X], q.natDegree < H ∧ Gam T Xc π i c = nu T π.1 * q) :
    π.1 = 1 ∧ ∀ i, (π.2 i).natDegree ≤ κ := by
  have hp := hr.1.ne_zero
  obtain ⟨r, h1, h2⟩ := gam_spec hT hX hp
  choose q q1 q2 using h
  have r0 : r ≠ 0 := by
    rintro rfl
    exact ((nu_monic hp).comp hT.mon (by have := hT.pos; rw [hT.deg]; omega)).ne_zero (by simpa using h1)
  have e : ∀ i, π.2 i = π.1 * asmX T Xc (q i) := fun i => mul_right_cancel₀ r0 (by
    rw [h2]
    simp only [asmX, q2, mul_comp, h1, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring)
  have p1 : π.1 = 1 := hr.1.eq_one_of_isUnit (isUnit_of_dvd_one
    (red_dvd (π' := (1, fun i => asmX T Xc (q i))) hr (funext fun i => by
      simp only [cross, e i, Pi.zero_apply]; ring)))
  refine ⟨p1, fun i => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, H = m + 1 := ⟨H - 1, by rcases H with _ | H <;> simp_all⟩
  have := asmX_deg hT hX (m := m) (G := q i) fun c => by have := q1 i c; omega
  rw [e, p1, one_mul]; omega

section Res
variable (hT : Blk T b) (ζ : K)

lemma res_key (r : Rt T ζ) (x : K) : (rep hT ζ (r * (algebraMap K _ x - th T ζ))).eval x =
    co hT ζ (b - 1) r * (aeval x T - ζ) := by
  have hb := hT.pos
  have hd := rep_deg hT ζ r
  have e : r * (algebraMap K _ x - th T ζ) = AdjoinRoot.mk _ (rep hT ζ r * (C x - X) +
      C (co hT ζ (b - 1) r) * (T.map (algebraMap F K) - C ζ)) := by
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mk_rep, map_sub]; simp
  rw [e, rep_mk]
  · simp [eval_map_algebraMap]
  · refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_) (Nat.sub_lt hb one_pos)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [coeff_add, mul_sub, coeff_sub, coeff_mul_C, coeff_mul_X, coeff_C_mul, co_rep,
      coeff_eq_zero_of_natDegree_lt (n := n + 1) (p := rep hT ζ r) (by omega)]
    rcases (show n = b - 1 ∨ b ≤ n by omega) with rfl | h
    · have := (hT.mon' ζ).coeff_natDegree
      rw [hT.deg'] at this
      rw [show b - 1 + 1 = b by omega, this]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (n := n) (p := rep hT ζ r) (by omega),
        coeff_eq_zero_of_natDegree_lt (n := n + 1) (by rw [hT.deg']; omega)]; simp

include hT in
lemma res_ne {x : K} (hu : IsUnit (algebraMap K _ x - th T ζ)) : aeval x T - ζ ≠ 0 := fun e => by
  have := res_key hT ζ (Ring.inverse (algebraMap K _ x - th T ζ)) x
  rw [Ring.inverse_mul_cancel _ hu, e, ← map_one (AdjoinRoot.mk _),
    rep_mk hT ζ 1 (by rw [natDegree_one]; exact hT.pos)] at this
  simp at this

theorem coeff_inverse_eval {x : K} (hu : IsUnit (algebraMap K _ x - th T ζ)) (r : Rt T ζ) :
    co hT ζ (b - 1) (r * Ring.inverse (algebraMap K _ x - th T ζ)) =
      (rep hT ζ r).eval x / (aeval x T - ζ) := by
  rw [eq_div_iff (res_ne hT ζ hu), ← res_key, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- the claim part of the test in residue form -/
theorem res_quo {x : F} (hu : IsUnit (algebraMap F _ x - th T ζ)) (δ y' : Rt T ζ) (ψ : R → Rt T ζ)
    (w : R → F) : co hT ζ (b - 1) (δ * quo (th T ζ) ψ y' x w) =
      (∑ i, w i • (rep hT ζ (δ * ψ i)).eval (algebraMap F K x) -
        (rep hT ζ (δ * y')).eval (algebraMap F K x)) / (algebraMap F K (T.eval x) - ζ) := by
  rw [IsScalarTower.algebraMap_apply F K] at hu
  rw [quo, ← mul_assoc, IsScalarTower.algebraMap_apply F K, coeff_inverse_eval hT ζ hu,
    aeval_algebraMap_apply_eq_algebraMap_eval, mul_sub, map_sub, mul_sum, map_sum, eval_sub,
    eval_finsetSum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, LinearMap.map_smul_of_tower, ← algebraMap_smul K, eval_smul, algebraMap_smul]

/-- δ ↦ Tr λ(δ ·) -/
noncomputable def resF : Rt T ζ →ₗ[F] (Rt T ζ →ₗ[F] F) :=
  (LinearMap.mul F (Rt T ζ)).compr₂ (Algebra.trace F K ∘ₗ (co hT ζ (b - 1)).restrictScalars F)
lemma resF_apply (δ r : Rt T ζ) : resF hT ζ δ r = Algebra.trace F K (co hT ζ (b - 1) (δ * r)) := rfl

/-- δ ↦ Tr λ(δ ·) is bijective when K is finite -/
theorem resF_bij [Finite K] : Function.Bijective (resF hT ζ) := by
  have := (hT.mon' ζ).finite_adjoinRoot
  have : Module.Finite F K := Module.Finite.of_finite
  have : Module.Finite F (Rt T ζ) := Module.Finite.trans K _
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have inj : Function.Injective (resF hT ζ) := (injective_iff_map_eq_zero _).2 fun δ h =>
    nondeg hT ζ δ fun c => (traceForm_nondegenerate F K).1 _ fun k => by
      have := LinearMap.congr_fun h (k • th T ζ ^ (c : ℕ))
      rw [resF_apply, mul_smul_comm, map_smul, smul_eq_mul, mul_comm] at this
      exact this
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 inj⟩

/-- {δ}{y'} may stand for {δ y'}: the tests differ by a polynomial over F of degree < κ that
depends on (δ, y') only (τ any F-linear map on K, e.g. the trace) -/
theorem res_var (hb : b ≤ κ + 1) (τ : K →ₗ[F] F) (δ y' : Rt T ζ) : ∃ c : Fin κ → F,
    ∀ (x : F) (_ : IsUnit (algebraMap F _ x - th T ζ)) (ψ : R → Rt T ζ) (w : R → F),
      τ (co hT ζ (b - 1) (δ * quo (th T ζ) ψ y' x w)) =
      τ ((∑ i, w i • (rep hT ζ (δ * ψ i)).eval (algebraMap F K x) -
        (rep hT ζ δ).eval (algebraMap F K x) * (rep hT ζ y').eval (algebraMap F K x)) /
          (algebraMap F K (T.eval x) - ζ)) + ∑ t : Fin κ, x ^ (t : ℕ) • c t := by
  set P := T.map (algebraMap F K) - C ζ with hP
  set f := rep hT ζ δ * rep hT ζ y' with hf
  have e : rep hT ζ (δ * y') = f %ₘ P := by
    conv_lhs => rw [← mk_rep hT ζ δ, ← mk_rep hT ζ y', ← map_mul]
    exact AdjoinRoot.modByMonicHom_mk _ _
  have hd : f.natDegree + 2 ≤ 2 * b := by
    have := natDegree_mul_le (p := rep hT ζ δ) (q := rep hT ζ y')
    have := rep_deg hT ζ δ; have := rep_deg hT ζ y'; rw [hf]; omega
  refine ⟨fun t => τ ((f /ₘ P).coeff t), fun x hu ψ w => ?_⟩
  have ne := res_ne hT ζ (x := algebraMap F K x) (by rwa [← IsScalarTower.algebraMap_apply])
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at ne
  simp only [← map_smul, ← map_sum, ← map_add]
  congr 1
  have e2 : ∑ t : Fin κ, x ^ (t : ℕ) • (f /ₘ P).coeff t = (f /ₘ P).eval (algebraMap F K x) := by
    rw [eval_eq_sum, sum_eq_of_subset (s := range κ) _ (by simp) fun n hn => by
      by_contra h
      exact mem_support_iff.1 hn (div_top (hT.mon' ζ) (hT.deg' ζ) hd (by simp at h; omega)),
      Finset.sum_range]
    simp [Algebra.smul_def, mul_comm]
  have e3 := congrArg (eval (algebraMap F K x)) (modByMonic_add_div f P)
  rw [eval_add, eval_mul, hP, eval_sub, eval_C, eval_map_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval, ← hP] at e3
  rw [res_quo hT ζ hu, e2, e, ← eval_mul, ← hf, ← e3]
  field_simp
  ring

/-- the residue form: ψ_i ∈ K, g' = {δ}, y'(X) = {y'} -/
theorem res_const (hb : b ≤ κ + 1) (τ : K →ₗ[F] F) (δ y' : Rt T ζ) : ∃ c : Fin κ → F,
    ∀ (x : F) (_ : IsUnit (algebraMap F _ x - th T ζ)) (ψ : R → K) (w : R → F),
      τ (co hT ζ (b - 1) (δ * quo (th T ζ) (fun i => algebraMap K _ (ψ i)) y' x w)) =
      τ ((rep hT ζ δ).eval (algebraMap F K x) *
        (∑ i, w i • ψ i - (rep hT ζ y').eval (algebraMap F K x)) /
          (algebraMap F K (T.eval x) - ζ)) + ∑ t : Fin κ, x ^ (t : ℕ) • c t := by
  obtain ⟨c, h⟩ := res_var (R := R) hT ζ hb τ δ y'
  refine ⟨c, fun x hu ψ w => ?_⟩
  rw [h x hu, mul_sub, mul_sum]
  congr 4
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm δ, ← Algebra.smul_def, map_smul, eval_smul, smul_eq_mul, mul_smul_comm, mul_comm]

include hT in
lemma rt_finite [Finite K] : Finite (Rt T ζ) :=
  have := (hT.mon' ζ).finite_adjoinRoot
  Module.finite_of_finite K

end Res
end SampledLists
#print axioms SampledLists.dual_exists
#print axioms SampledLists.DualB.psi
#print axioms SampledLists.gam_deg
#print axioms SampledLists.gam_honest
#print axioms SampledLists.folded_coeff_match
#print axioms SampledLists.psi_deg
#print axioms SampledLists.fold_round
#print axioms SampledLists.fold_completeX
#print axioms SampledLists.claim_of_psi_K
#print axioms SampledLists.claim_of_psi_F
#print axioms SampledLists.om_honest
#print axioms SampledLists.reduced_pi_degree
#print axioms SampledLists.coeff_inverse_eval
#print axioms SampledLists.res_quo
#print axioms SampledLists.resF_bij
#print axioms SampledLists.res_var
#print axioms SampledLists.res_const
