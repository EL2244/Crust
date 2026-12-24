import Support.LevelLemmas
import Support.SeededPinTheorem

/-! One step (deterministic part, and the mean over the coin a). -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
  (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι) (m : ℕ)

/-- p(ξ) = 0 -/
noncomputable def Kp (F R : Type) [Field F] [Fintype R] [Algebra F K] (ξ : K) : Submodule F[X] (PG F R) :=
  Kth F ξ 0 1
lemma mem_Kp {ξ : K} {π : PG F R} : π ∈ Kp F R ξ ↔ aeval ξ π.1 = 0 := by
  simp [Kp, mem_Kth, Fit, eq_comm]
/-- kernel of the packed evaluation at ξ -/
noncomputable def Kev (F : Type) [Field F] [Algebra F K] (e : R → ℕ) (be : R → K) (ξ : K) :
    Submodule F[X] (PG F R) := Kp F R ξ ⊓ ⨅ t, Kth F ξ (fun i => if e i = t then be i else 0) 0
lemma mem_Kev {e : R → ℕ} {be : R → K} {ξ : K} {π : PG F R} : π ∈ Kev F e be ξ ↔ aeval ξ π.1 = 0 ∧
    ∀ t, ∑ i, (if e i = t then be i else 0) * aeval ξ (π.2 i) = 0 := by
  simp only [Kev, Submodule.mem_inf, mem_Kp, Submodule.mem_iInf, mem_Kth, Fit, zero_mul]

/-- a submodule with Σ_{l≥3} h_l ≥ θ -/
def Go (θ : ℕ) (N : Submodule F[X] (PG F R)) : Prop := ∃ N' ≤ N, ∃ i1 i2, i1 ≤ i2 ∧ i2 < m ∧
  Lv x v κ T N' i1 = ⊥ ∧ ¬ Rk2 (Lv x v κ T N' i2) ∧ Rk2 (Lv x v κ T N' (i2 + 1)) ∧
  2 * m + θ ≤ dl x v κ T N' m + i1 + i2
def Ev (θ : ℕ) (N : Submodule F[X] (PG F R)) (e : ℕ) (ξ : J → K) (φ : J → R → K) : Prop :=
  ∃ y, Rk2 (Lv x v κ T (KK N ξ φ y) m) ∧ dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e
noncomputable def NF (N : Submodule F[X] (PG F R)) (ξ : K) (φ : R → K) := N ⊓ Kp F R ξ ⊓ Kth F ξ φ 0
/-- r' -/
noncomputable def rp (N : Submodule F[X] (PG F R)) (ξ : K) (φ : R → K) : ℕ :=
  dl x v κ T (N ⊓ Kp F R ξ) m - dl x v κ T (NF N ξ φ) m

variable {x v κ T m} (hT : Tr x T) (hc : κ + m ≤ T.card)
include hT hc
lemma dl_mod {A B C E : Submodule F[X] (PG F R)} (h1 : A ≤ C) (h2 : B ≤ C) (h3 : A ⊓ B ≤ E) :
    dl x v κ T A m + dl x v κ T B m ≤ dl x v κ T C m + dl x v κ T E m := by
  have := fun N => Lv_fin (v := v) (N := N) hT hc
  unfold dl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact add_le_add (Submodule.finrank_mono (sup_le (Lv_mono le_rfl h1) (Lv_mono le_rfl h2)))
    (Submodule.finrank_mono fun _ a => ⟨a.1.1, h3 ⟨a.1.2, a.2.2⟩⟩)
lemma dl_mono {A B : Submodule F[X] (PG F R)} (h : A ≤ B) : dl x v κ T A m ≤ dl x v κ T B m :=
  have := Lv_fin (v := v) (N := B) hT hc
  Submodule.finrank_mono (Lv_mono le_rfl h)
lemma dl_Kp [FiniteDimensional F K] (A : Submodule F[X] (PG F R)) (ξ : K) :
    dl x v κ T A m ≤ dl x v κ T (A ⊓ Kp F R ξ) m + finrank F K := by
  have := fun N => Lv_fin (v := v) (N := N) hT hc
  let f : Lv x v κ T A m →ₗ[F] K := (aeval ξ).toLinearMap ∘ₗ LinearMap.fst F _ _ ∘ₗ Submodule.subtype _
  have e := LinearMap.finrank_range_add_finrank_ker f
  have k : LinearMap.ker f = (Lv x v κ T (A ⊓ Kp F R ξ) m).comap (Lv x v κ T A m).subtype :=
    Submodule.ext fun π => ⟨fun h => ⟨π.2.1, π.2.2, mem_Kp.2 h⟩, fun h => mem_Kp.1 h.2.2⟩
  rw [k, (Submodule.comapSubtypeEquivOfLe (Lv_mono le_rfl inf_le_left)).finrank_eq] at e
  have := (LinearMap.range f).finrank_le
  unfold dl; omega

theorem ev_cases {θ e : ℕ} {N} {ξ : J → K} {φ : J → R → K} {y}
    (h1 : Rk2 (Lv x v κ T (KK N ξ φ y) m)) (h2 : dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e)
    (h3 : 2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e) :
    EndEv x v κ T m N e ξ φ ∨ (Go x v κ T m θ N ∧ ∃ i, i < m ∧ Lv x v κ T (KK N ξ φ y) i = ⊥ ∧
      m + θ + 1 ≤ dl x v κ T (KK N ξ φ y) m + i) := by
  obtain ⟨i1, i2, a1, a2, a3, a4, a5, a6⟩ := heights hT hc h1
  by_cases g : 2 * m + θ ≤ dl x v κ T (KK N ξ φ y) m + i1 + i2
  · exact .inr ⟨⟨_, inf_le_left, i1, i2, a1, a2, a3, a5, a6, g⟩, i1, by omega, a3, by omega⟩
  · exact .inl ⟨y, i1 + 1, i2 + 1, by omega, a2, a4, a6, h2, by omega⟩

/-- the step: N1 depends on N and the first pin only -/
theorem step [FiniteDimensional F K] {θ : ℕ} (hθ : finrank F K ≤ θ) (N) (ξ0 : K) (φ0 : R → K) :
    ∃ N1, (N1 = NF N ξ0 φ0 ∨ ∃ y, N1 = N ⊓ Kth F ξ0 φ0 y) ∧ ∀ {l : ℕ} (ξ : Fin (l + 1) → K)
      (φ : Fin (l + 1) → R → K) (e : ℕ), ξ 0 = ξ0 → φ 0 = φ0 → Ev x v κ T m θ N e ξ φ →
      EndEv x v κ T m N e ξ φ ∨ (Go x v κ T m θ N ∧
        ((∃ e', e' + rp x v κ T m N ξ0 φ0 = e ∧
            Ev x v κ T m θ N1 e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)) ∨
         (∃ e', e' + (rp x v κ T m N ξ0 φ0 + 1) = e ∧
            Ev x v κ T m θ (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)))) := by
  have mF : ∀ {π}, π ∈ NF N ξ0 φ0 ↔ π ∈ N ∧ aeval ξ0 π.1 = 0 ∧ ∑ i, φ0 i * aeval ξ0 (π.2 i) = 0 := by
    simp [NF, mem_Kp, mem_Kth, Fit, and_assoc]
  have Fy : ∀ y, NF N ξ0 φ0 ≤ N ⊓ Kth F ξ0 φ0 y := fun y π h =>
    ⟨(mF.1 h).1, mem_Kth.2 (by rw [Fit, (mF.1 h).2.1, (mF.1 h).2.2, mul_zero])⟩
  have yp : ∀ y π, π ∈ N → Fit ξ0 φ0 y π → aeval ξ0 π.1 = 0 → π ∈ NF N ξ0 φ0 := fun y π a b c =>
    mF.2 ⟨a, c, by rwa [Fit, c, mul_zero] at b⟩
  have m1 : ∀ y, _ := fun y => dl_mod (v := v) hT hc (A := N ⊓ Kth F ξ0 φ0 y) (B := N ⊓ Kp F R ξ0)
    inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (mem_Kp.1 h.2.2)
  have m2 : ∀ y y', y ≠ y' → _ := fun y y' e => dl_mod (v := v) hT hc (A := N ⊓ Kth F ξ0 φ0 y)
    (B := N ⊓ Kth F ξ0 φ0 y') inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (by
      have a : Fit ξ0 φ0 y π := h.1.2
      have b : Fit ξ0 φ0 y' π := h.2.2
      exact (mul_eq_mul_right_iff.1 (a.symm.trans b)).resolve_left e)
  have m3 := dl_mono (v := v) hT hc (A := NF N ξ0 φ0) (B := N ⊓ Kp F R ξ0) inf_le_left
  -- the free step, with any charge χ ≤ r
  have free : ∀ {l : ℕ} (ξ : Fin (l + 1) → K) (φ : Fin (l + 1) → R → K) (e χ i : ℕ) y, ξ 0 = ξ0 →
      φ 0 = φ0 → dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e →
      2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e → i < m →
      Lv x v κ T (KK N ξ φ y) i = ⊥ → m + θ + 1 ≤ dl x v κ T (KK N ξ φ y) m + i →
      2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m ≤ dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m →
      χ + dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m ≤ dl x v κ T N m →
      ∃ e', e' + χ = e ∧ Ev x v κ T m θ (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j) := by
    rintro l ξ φ e χ i y rfl rfl h2 h3 i1 i2 i3 r1 r2
    set κ' := KK (NF N (ξ 0) (φ 0)) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) fun j => y (Fin.succ j)
    have k1 : κ' ≤ KK N ξ φ y := fun π h => mem_KK.2 ⟨(mF.1 (mem_KK.1 h).1).1,
      Fin.forall_fin_succ.2 ⟨(Fy _ (mem_KK.1 h).1).2, (mem_KK.1 h).2⟩⟩
    have k2 := dl_mod (v := v) hT hc (A := KK N ξ φ y) (E := κ') (C := N ⊓ Kth F (ξ 0) (φ 0) (y 0))
      (fun π h => ⟨(mem_KK.1 h).1, (mem_KK.1 h).2 0⟩) (Fy (y 0))
      fun π h => mem_KK.2 ⟨h.2, fun j => (mem_KK.1 h.1).2 _⟩
    have k3 := dl_mono (v := v) hT hc (A := κ') (B := NF N (ξ 0) (φ 0)) inf_le_left
    have k4 := dl_Kp (v := v) hT hc (N ⊓ Kth F (ξ 0) (φ 0) (y 0)) (ξ 0)
    have k5 := dl_mono (v := v) hT hc (A := N ⊓ Kth F (ξ 0) (φ 0) (y 0) ⊓ Kp F R (ξ 0))
      fun π h => yp _ π h.1.1 h.1.2 (mem_Kp.1 h.2)
    refine ⟨e - χ, by omega, fun j => y (Fin.succ j), by_contra fun n => ?_, ?_, ?_⟩
    · have := dl_rank1 hT (le_bot_iff.1 (i2 ▸ Lv_mono le_rfl k1 : Lv x v κ T κ' i ≤ ⊥)) hc n
      omega
    · show _ ≤ dl x v κ T κ' m + _
      omega
    · show _ ≤ 3 * dl x v κ T κ' m + _
      omega
  by_cases rich : ∃ y, dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m < 2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 y) m
  · obtain ⟨y1, hy⟩ := rich
    refine ⟨_, .inr ⟨y1, rfl⟩, ?_⟩
    rintro l ξ φ e e1 e2 ⟨y, h1, h2, h3⟩
    refine (ev_cases hT hc h1 h2 h3).imp_right fun ⟨g, i, i1, i2, i3⟩ => ⟨g, ?_⟩
    have a := m1 y1
    by_cases c : y 0 = y1
    · have k : KK (N ⊓ Kth F ξ0 φ0 y1) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) (fun j => y (Fin.succ j)) =
          KK N ξ φ y := by
        ext π
        simp only [mem_KK, Submodule.mem_inf, mem_Kth, Fin.forall_fin_succ, e1, e2, c, and_assoc]
      have k3 := dl_mono (v := v) hT hc (k.ge.trans inf_le_left)
      refine .inl ⟨e - rp x v κ T m N ξ0 φ0, ?_, fun j => y (Fin.succ j), ?_⟩
      · unfold rp; omega
      · rw [k]; unfold rp; exact ⟨h1, by omega, by omega⟩
    · have b := m2 _ _ c
      exact .inr (free ξ φ e _ i y e1 e2 h2 h3 i1 i2 i3 (by omega) (by unfold rp; omega))
  · push Not at rich
    refine ⟨_, .inl rfl, ?_⟩
    rintro l ξ φ e e1 e2 ⟨y, h1, h2, h3⟩
    refine (ev_cases hT hc h1 h2 h3).imp_right fun ⟨g, i, i1, i2, i3⟩ => ⟨g, ?_⟩
    have a := m1 (y 0)
    exact .inl (free ξ φ e _ i y e1 e2 h2 h3 i1 i2 i3 (rich _) (by unfold rp; omega))

omit hT hc in
lemma Pr_subm [Fintype F] {V : Type} [AddCommGroup V] [Module F V] [Fintype V] (U : Submodule F V) :
    Pr (fun a => a ∈ U) = (1 / Fintype.card F : ℚ) ^ (finrank F V - finrank F U) := by
  classical
  have : Module.Finite F V := Module.Finite.of_finite
  have h := U.finrank_le
  have q : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  unfold Pr
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := V),
    show Fintype.card {a // a ∈ U} = _ from Module.card_eq_pow_finrank (K := F) (V := U), one_div,
    inv_pow, pow_sub₀ _ q.ne' h]
  push_cast
  field_simp

/-- mean of Q^-r' over the coin a, at a thick ξ -/
theorem step_mean [Fintype F] [Fintype K] {w : ℕ} {e : R → ℕ} {be : R → K} (he : ∀ i, e i < w)
    (N) (ξ : K) (h : dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * finrank F K ≤ dl x v κ T N m) :
    Ex (fun a : K => (1 / Fintype.card F : ℚ) ^ rp x v κ T m N ξ fun i => a ^ e i * be i) ≤
      ((w - 1 : ℕ) : ℚ) / Fintype.card K + 1 / Fintype.card K := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have := fun N => Lv_fin (v := v) (N := N) hT hc
  set W := Lv x v κ T (N ⊓ Kp F R ξ) m
  have : Finite W := Module.finite_of_finite F
  have : Fintype W := Fintype.ofFinite _
  have sub : ∀ A ≤ N ⊓ Kp F R ξ, Pr (fun π : W => π.1 ∈ A) =
      (1 / Fintype.card F : ℚ) ^ (dl x v κ T (N ⊓ Kp F R ξ) m - dl x v κ T A m) := fun A hA => by
    have := Pr_subm ((Lv x v κ T A m).comap W.subtype)
    rw [(Submodule.comapSubtypeEquivOfLe (Lv_mono le_rfl hA)).finrank_eq] at this
    refine Eq.trans ?_ this
    congr 1; funext π
    exact propext ⟨fun h => ⟨π.2.1, h⟩, fun h => h.2⟩
  have e1 : Ex (fun a : K => (1 / Fintype.card F : ℚ) ^ rp x v κ T m N ξ fun i => a ^ e i * be i) =
      Pr (fun o : W × K => o.1.1 ∈ NF N ξ fun i => o.2 ^ e i * be i) := by
    rw [← Pr_equiv (Equiv.prodComm K W), Pr_eq_Ex, Ex_prod]
    congr 1; funext a
    rw [rp, ← sub (NF N ξ fun i => a ^ e i * be i) inf_le_left, Pr_eq_Ex]; rfl
  rw [e1, add_comm]
  refine (Pr_step (fun π : W => π.1 ∈ N ⊓ Kev F e be ξ) _ (by positivity) fun π hπ => ?_).trans
    (add_le_add ?_ le_rfl)
  · refine le_trans (Pr_mono fun a ha => ?_) (Pr_pow (w := w)
      (c := fun t => ∑ i, (if e i = t then be i else 0) * aeval ξ (π.1.2 i)) fun z => hπ
        ⟨π.2.2.1, mem_Kev.2 ⟨mem_Kp.1 π.2.2.2, fun t => ?_⟩⟩)
    · have : Fit ξ (fun i => a ^ e i * be i) 0 π.1 := ha.2
      rw [Fit, zero_mul] at this
      simp only [mul_sum]
      rw [sum_comm]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) this
      rw [sum_eq_single ⟨e i, he i⟩ (fun t _ n => by rw [ite_eq_right fun c => n (Fin.ext c.symm)]; simp)
        (by simp)]
      simp [mul_assoc]
    · by_cases c : t < w
      · exact congrFun z ⟨t, c⟩
      · exact sum_eq_zero fun i _ => by rw [ite_eq_right (by have := he i; omega), zero_mul]
  · rw [sub (N ⊓ Kev F e be ξ) (inf_le_inf_left _ inf_le_left), Module.card_eq_pow_finrank (K := F) (V := K)]
    push_cast
    rw [← one_div_pow]
    have := dl_Kp (v := v) hT hc N ξ
    have q : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    exact pow_le_pow_of_le_one (by positivity) (by rwa [div_le_one (by positivity)]) (by omega)
end SampledLists
