import Support.PinInduction
import Support.PackedStepBound
import BlockFoldMonic
import SharpSplitFormula
import BackEndCommonLemmas

/-! iid pins: all ξ_j uniform in one set A of elements of degree D; stale pins count as roots. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Field K] [Algebra F K] [Fintype K]

/-- stale pins may be moved into the claim ring -/
theorem PinOK.stale {J G Ω : Type} [Fintype J] [AddCommGroup G] [Module F G] [Finite G] [Fintype Ω]
    {ξ ξ' : Ω → J → K} {φ φ' : Ω → J → R → K} (fr : Ω → J → Prop) {x : ι → F} {v : ι → R → F}
    {κ a D' σ0 : ℕ} {e g : ℚ} (h : PinOK G ξ' φ' x v κ a D' σ0 e g) (hD : 2 ≤ D')
    (hG : ∀ ω j, Gen F (ξ ω j) D') (h1 : ∀ ω j, fr ω j → ξ' ω j = ξ ω j ∧ φ' ω j = φ ω j)
    (h2 : ∀ ω j, ¬ fr ω j → φ' ω j = 0) : PinOK G ξ φ x v κ a D' σ0 e g := by
  classical
  obtain ⟨bad, b1, b2⟩ := h
  refine ⟨bad, b1, fun ω hω y0 => ?_⟩
  obtain ⟨π, r, n, H⟩ := b2 ω hω fun j => if fr ω j then y0 j else 0
  refine ⟨π, r, n, fun B M _ _ _ _ _ _ θ ψ y mk hθ => ?_⟩
  have a1 : ∀ (f : F[X]) j, (aeval (ξ ω, θ) f).1 j = aeval (ξ ω j) f := fun f j =>
    (aeval_algHom_apply ((Pi.evalAlgHom F (fun _ => K) j).comp (AlgHom.fst F (J → K) B)) (ξ ω, θ) f).symm
  have a2 : ∀ f : F[X], (aeval (ξ ω, θ) f).2 = aeval θ f := fun f =>
    (aeval_algHom_apply (AlgHom.snd F (J → K) B) (ξ ω, θ) f).symm
  have hθ' : Gen F (ξ ω, θ) D' := fun f f0 fd => Prod.isUnit_iff.2
    ⟨Pi.isUnit_iff.2 fun j => a1 f j ▸ hG ω j f f0 fd, a2 f ▸ hθ f f0 fd⟩
  have H := H ((J → K) × B) M (ξ ω, θ) (fun i => (fun j => φ ω j i, ψ i)) (y0, y) mk hθ'
  let em : (((J → K) × B) × M) →ₗ[F] ((J → K) × (J → K) × B) × M :=
    LinearMap.prodMap (LinearMap.prod ((LinearMap.pi fun j => if fr ω j then LinearMap.proj j else 0) ∘ₗ
      LinearMap.fst F _ _) LinearMap.id) LinearMap.id
  let rt : (((J → K) × (J → K) × B) × M) →ₗ[F] ((J → K) × B) × M :=
    LinearMap.prodMap (LinearMap.snd F _ _) LinearMap.id
  have re : ∀ z, rt (em z) = z := fun _ => rfl
  have hW : Wk x v (ξ' ω) (φ' ω) (fun j => if fr ω j then y0 j else 0) (ξ ω, θ)
      (fun i => (fun j => φ ω j i, ψ i)) (y0, y) mk = fun s => em (Wk x v (ξ ω) (φ ω) y0 θ ψ y mk s) := by
    funext s
    refine Prod.ext (Prod.ext (funext fun j => ?_) ?_) rfl
    · by_cases c : fr ω j
      · simp [em, Wk, c, h1 ω j c]
      · simp [em, Wk, c, h2 ω j c, quo]
    · refine (hθ'.unit hD (x s)).mul_right_cancel ((quo_mul (hθ'.unit hD _) _).trans ?_)
      ext j
      · simpa [em, Wk, Prod.fst_sum] using (quo_mul ((hG ω j).unit hD (x s)) (v s)).symm
      · simpa [em, Wk, Prod.snd_sum] using (quo_mul (hθ.unit hD (x s)) (v s)).symm
  rw [hW] at H
  have bal : Bal fun γ : (((J → K) × (J → K) × B) × M) →ₗ[F] G => γ ∘ₗ em := by
    refine ⟨{γ : (((J → K) × (J → K) × B) × M) →ₗ[F] G // γ ∘ₗ em = 0}, inferInstance, ⟨⟨0, rfl⟩⟩,
      fun γ => ⟨γ - γ ∘ₗ em ∘ₗ rt, LinearMap.ext fun z => by simp [re]⟩, fun γ γ' e => ?_,
      fun z => ⟨z.2.1 + z.1 ∘ₗ rt, ?_⟩⟩
    · simp only [Prod.mk.injEq, Subtype.mk.injEq, ← LinearMap.comp_assoc] at e
      have := e.2
      rwa [e.1, sub_left_inj] at this
    · have k : ∀ u, z.2.1 (em u) = 0 := LinearMap.congr_fun z.2.2
      exact Prod.ext (LinearMap.ext fun u => by simp [re, k])
        (Subtype.ext (LinearMap.ext fun u => by simp [re, k]))
  refine (bal.pr _).ge.trans ((Pr_mono ?_).trans H)
  rintro γ ⟨z, E, e1, e2, e3, e4⟩
  refine ⟨z, E, e1, e2, e3, fun ⟨k1, k2, k3⟩ => e4 ⟨?_, k2, ?_⟩⟩
  · simpa [Fit, Prod.snd_sum, a2] using congrArg Prod.snd k1
  · have : ∀ l : ι → F, ∑ s, l s • em (Wk x v (ξ ω) (φ ω) y0 θ ψ y mk s) = 0 ↔
        ∑ s, l s • Wk x v (ξ ω) (φ ω) y0 θ ψ y mk s = 0 := fun l => by
      simp only [← map_smul, ← map_sum]
      exact map_eq_zero_iff _ (Function.LeftInverse.injective re)
    simpa only [Ker, this] using k3

variable {A : Finset K} {D : ℕ} (hK : finrank F K = D) (hA : ∀ ξ ∈ A, D ≤ (minpoly F ξ).natDegree)

/-- fresh: no root of g (the history) and conjugate to no earlier pin -/
def fresh {l : ℕ} (g : F[X]) (ξ : Fin l → K) (j : Fin l) : Prop :=
  aeval (ξ j) g ≠ 0 ∧ ∀ i < j, aeval (ξ j) (minpoly F (ξ i)) ≠ 0
lemma fresh_zero {l : ℕ} {g : F[X]} {ξ : Fin (l + 1) → K} : fresh g ξ 0 ↔ aeval (ξ 0) g ≠ 0 := by
  simp [fresh]
lemma fresh_succ {l : ℕ} {g : F[X]} {ξ : Fin (l + 1) → K} {j : Fin l} :
    fresh g ξ j.succ ↔ fresh (g * minpoly F (ξ 0)) (fun j => ξ j.succ) j := by
  simp [fresh, Fin.forall_fin_succ, and_assoc]
open Classical in
noncomputable def phf (e : R → ℕ) (be : R → K) {l : ℕ} (g : F[X]) (ω : Fin l → A × K) (j : Fin l) : R → K :=
  if fresh g (fun j => (ω j).1.1) j then fun i => (ω j).2 ^ e i * be i else 0
def Ei (N D h l δ : ℕ) (c : ℚ) : ℚ := ∏ i ∈ range l, (((δ + D * (h + i) : ℕ) : ℚ) / N + c)
lemma Ei_succ (N D h l δ c) : Ei N D h (l + 1) δ c = Ei N D (h + 1) l δ c * (((δ + D * h : ℕ) : ℚ) / N + c) := by
  simp only [Ei, prod_range_succ', add_zero, add_assoc, add_comm 1]
lemma Ei_nonneg (N D h l δ) {c : ℚ} (hc : 0 ≤ c) : 0 ≤ Ei N D h l δ c := prod_nonneg fun _ _ => by positivity

include hK hA in
lemma dummy {l : ℕ} (hl : D * l < A.card) (g : F[X]) (ξ : Fin l → K) (h : ∀ j, ξ j ∈ A) :
    ∃ ξ' : Fin l → K, (∀ j, fresh g ξ j → ξ' j = ξ j) ∧ Sep F ξ' D := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have : ∀ T : Finset (Fin l), ∃ ξ' : Fin l → K, (∀ j, ξ' j ∈ A) ∧ (∀ j, fresh g ξ j → ξ' j = ξ j) ∧
      ∀ i j, i ≠ j → (i ∈ T ∨ fresh g ξ i) → (j ∈ T ∨ fresh g ξ j) → minpoly F (ξ' i) ≠ minpoly F (ξ' j) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨ξ, h, fun _ _ => rfl, fun i j n a b e => ?_⟩
      rcases lt_or_gt_of_ne n with c | c
      · exact (b.resolve_left (by simp)).2 i c (by rw [e]; simp)
      · exact (a.resolve_left (by simp)).2 j c (by rw [← e]; simp)
    | insert t T _ ih =>
      obtain ⟨z, z1, z2, z3⟩ := ih
      by_cases c : fresh g ξ t
      · refine ⟨z, z1, z2, fun i j n a b => z3 i j n ?_ ?_⟩ <;> grind
      have m : ∀ i, (minpoly F (z i)).Monic := fun i => minpoly.monic (.of_finite F _)
      have d := roots_le A (P := (∏ i, minpoly F (z i)).map (algebraMap F K))
        ((monic_prod_of_monic _ _ fun i _ => m i).map _).ne_zero
      rw [natDegree_map, natDegree_prod_of_monic _ _ fun i _ => m i] at d
      obtain ⟨a, a1, a2⟩ := exists_mem_notMem_of_card_lt_card ((d.trans ((sum_le_card_nsmul _ _ D
        fun i _ => (minpoly.natDegree_le _).trans hK.le).trans (by simp [mul_comm]))).trans_lt hl)
      have k : ∀ i, minpoly F a ≠ minpoly F (z i) := fun i e => a2 (mem_filter.2 ⟨a1, by
        rw [eval_map_algebraMap, map_prod]; exact prod_eq_zero (mem_univ i) (by rw [← e]; simp)⟩)
      refine ⟨Function.update z t a, fun j => ?_, fun j hj => ?_, fun i j n p q => ?_⟩
      · by_cases e : j = t <;> simp [e, a1, z1]
      · rw [Function.update_of_ne (by rintro rfl; exact c hj), z2 j hj]
      · by_cases e : i = t <;> by_cases e' : j = t
        · exact absurd (e.trans e'.symm) n
        · simp [e, e', k]
        · simp [e, e', (k _).symm]
        · simp only [e, e', Function.update_of_ne, ne_eq, not_false_eq_true]
          refine z3 i j n ?_ ?_ <;> grind
  obtain ⟨z, z1, z2, z3⟩ := this univ
  exact ⟨z, z2, sep_of (fun j => hA _ (z1 j)) fun i j e => by_contra fun n => z3 i j n (by simp) (by simp) e⟩

lemma Pr_gf {g : F[X]} {f : K[X]} (g0 : g ≠ 0) (f0 : f ≠ 0) {a b : ℕ} (ha : g.natDegree ≤ a)
    (hb : f.natDegree ≤ b) : Pr (fun ξ : A => aeval ξ.1 g = 0 ∨ f.eval ξ.1 = 0) ≤ ((b + a : ℕ) : ℚ) / A.card := by
  classical
  refine (Pr_mono (q := fun ξ : A => (f * g.map (algebraMap F K)).eval ξ.1 = 0) fun ξ h => by
    simpa [eval_map_algebraMap, or_comm] using h).trans ?_
  rw [Pr_sub A fun a => (f * g.map (algebraMap F K)).eval a = 0]
  gcongr
  exact (roots_le A (mul_ne_zero f0 (by simpa))).trans (natDegree_mul_le.trans
    (add_le_add hb (natDegree_map_le.trans ha)))

include hK in
lemma hist {g : F[X]} (g0 : g ≠ 0) {h : ℕ} (hg : g.natDegree ≤ D * h) (a : K) :
    g * minpoly F a ≠ 0 ∧ (g * minpoly F a).natDegree ≤ D * (h + 1) :=
  have : Module.Finite F K := Module.Finite.of_finite
  ⟨mul_ne_zero g0 (minpoly.ne_zero (.of_finite F _)),
    natDegree_mul_le.trans (add_le_add hg ((minpoly.natDegree_le _).trans hK.le))⟩

variable {w : ℕ} {e : R → ℕ} {be : R → K} (he : ∀ i, e i < w)
  (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
lemma phf_succ {l : ℕ} (g : F[X]) (o : A × K) (ω : Fin l → A × K) (j : Fin l) :
    phf e be g (Fin.cons o ω : Fin (l + 1) → A × K) j.succ = phf e be (g * minpoly F o.1.1) ω j := by
  unfold phf
  rw [fresh_succ]; rfl
open Classical in
lemma phf_zero {l : ℕ} (g : F[X]) (o : A × K) (ω : Fin l → A × K) :
    phf e be g (Fin.cons o ω : Fin (l + 1) → A × K) 0 =
      if aeval o.1.1 g ≠ 0 then fun i => o.2 ^ e i * be i else 0 := by
  simp [phf, fresh_zero]

include hK he hb in
theorem mom_iid {b : R → F[X]} (b0 : b ≠ 0) {δ : ℕ} (hd : ∀ i, (b i).natDegree ≤ δ) {om : ℚ} (h0 : 0 ≤ om) :
    ∀ (l : ℕ) (g : F[X]) (h : ℕ), g ≠ 0 → g.natDegree ≤ D * h →
    Ex (fun ω : Fin l → A × K => om ^ miss (fun j => (ω j).1.1) (phf e be g ω) b) ≤
      Ei A.card D h l δ (((w - 1 : ℕ) : ℚ) / Fintype.card K + om) := by
  classical
  have pr : ∀ {l : ℕ} (ξ : Fin l → K) φ, om ^ miss ξ φ b =
      ∏ j, if ∑ i, φ j i * aeval (ξ j) (b i) = 0 then 1 else om := fun ξ φ => by simp [miss, prod_ite]
  simp only [pr]
  intro l
  induction l with
  | zero => intro g h _ _; simp [Ei, Ex]
  | succ l ih =>
    intro g h g0 hg
    rw [← Ex_bij (Fin.consEquiv fun _ => A × K).bijective, Ex_prod, Ei_succ]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, phf_succ, phf_zero, Ex_mul]
    refine (Ex_mono fun o => (mul_le_mul_of_nonneg_left (ih _ _ (hist hK g0 hg _).1 (hist hK g0 hg _).2)
      (by split_ifs <;> positivity)).trans (mul_comm _ _).le).trans ?_
    rw [Ex_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Ei_nonneg _ _ _ _ _ (by positivity))
    obtain ⟨t, ht⟩ := pk_ne' he hb b0
    have := (Pr_step (fun ξ : A => aeval ξ.1 g = 0 ∨ _) (fun o : A × K => ∑ i, (if aeval o.1.1 g ≠ 0 then
      fun i => o.2 ^ e i * be i else 0) i * aeval o.1.1 (b i) = 0)
      (c := ((w - 1 : ℕ) : ℚ) / Fintype.card K) (by positivity) fun ξ n => by
        rw [not_or] at n
        have := pk_eval (fun i => ((⟨e i, he i⟩ : Fin w), i)) be b ξ.1
        simp only at this
        simp only [ne_eq, n.1, not_false_eq_true, ite_true, this]
        exact Pr_pow fun z => n.2 (congrFun z t)).trans
      (add_le_add (Pr_gf g0 ht hg (pk_deg _ _ hd t)) le_rfl)
    rw [Pr_eq_Ex] at this
    rw [← add_assoc]
    refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add this (Ex_const_le h0)))
    split_ifs <;> linarith

lemma miss_dummy {l : ℕ} {g : F[X]} {ω : Fin l → A × K} {ξ' : Fin l → K}
    (h : ∀ j, fresh g (fun j => (ω j).1.1) j → ξ' j = (ω j).1.1) (b : R → F[X]) :
    miss ξ' (phf e be g ω) b = miss (fun j => (ω j).1.1) (phf e be g ω) b := by
  unfold miss
  congr 1; ext j
  by_cases c : fresh g (fun j => (ω j).1.1) j
  · simp [h j c]
  · simp [show phf e be g ω j = 0 from ite_eq_right c]
open Classical in
lemma KK_dummy {l : ℕ} {g : F[X]} {ω : Fin l → A × K} {ξ ξ' : Fin l → K}
    (h : ∀ j, fresh g (fun j => (ω j).1.1) j → ξ' j = ξ j) (N : Submodule F[X] (PG F R)) (y) :
    KK N ξ (phf e be g ω) y ≤
      KK N ξ' (phf e be g ω) fun j => if fresh g (fun j => (ω j).1.1) j then y j else 0 := fun π a =>
  mem_KK.2 ⟨(mem_KK.1 a).1, fun j => by
    by_cases c : fresh g (fun j => (ω j).1.1) j
    · simpa [c, h j c] using (mem_KK.1 a).2 j
    · simp [phf, c, Fit]⟩

variable {x : ι → F} {v : ι → R → F} {κ : ℕ} {T : Finset ι} {m : ℕ}
include hK hA he hb in
theorem split_bound_iid (hT : Tr x T) (hc : T.card = κ + m) {θ : ℕ} (hD : 2 ≤ D) (hθ : 2 * D * D ≤ θ + 2 * D) :
    ∀ (l : ℕ) (g : F[X]) (h : ℕ) (N) (n : ℕ), D * l < A.card → g ≠ 0 → g.natDegree ≤ D * h →
      Pr (fun ω : Fin l → A × K => Ev x v κ T m θ N n (fun j => (ω j).1.1) (phf e be g ω)) ≤
      cS (Fintype.card F) l m * Fintype.card F ^ n *
        Ei A.card D h l m (((w - 1 : ℕ) : ℚ) / Fintype.card K + 1 / Fintype.card K) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have kp : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  set q : ℚ := (Fintype.card F : ℚ) with hq
  have q2 : 0 < q - 1 := by linarith
  have t1 : 1 + 1 / q ≤ q / (q - 1) := by
    rw [le_div_iff₀ q2]; field_simp; nlinarith
  have t2 : 1 ≤ q / (q - 1) := le_trans (le_add_of_nonneg_right (by positivity)) t1
  set c : ℚ := ((w - 1 : ℕ) : ℚ) / Fintype.card K + 1 / Fintype.card K with hcc
  have c0 : 0 < c := by positivity
  clear_value c q
  intro l
  induction l with
  | zero =>
    intro g h N n _ _ _
    refine (Pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_
      (one_le_pow₀ q1.le)) (by simp [Ei]))
    unfold cS
    rw [← hq]
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ t2)
  | succ l ih =>
    intro g h N n hl g0 hg
    have E0 := Ei_nonneg A.card D h (l + 1) m c0.le
    have E1 := Ei_nonneg A.card D (h + 1) l m c0.le
    choose z z1 z2 using fun ω : Fin (l + 1) → A × K => dummy hK hA hl g (fun j => (ω j).1.1) fun j => (ω j).1.2
    have p1 := (Pr_mono (p := fun ω : Fin (l + 1) → A × K =>
      EndEv x v κ T m N n (fun j => (ω j).1.1) (phf e be g ω)) fun ω ⟨y, j1, j2, a1, a2, a3, a4, a5, a6⟩ => by
        have k := KK_dummy (e := e) (be := be) (z1 ω) N y
        have := dl_mono (v := v) hT hc.ge k
        exact ⟨_, j1, j2, a1, a2, fun b => a3 (le_bot_iff.1 (b ▸ Lv_mono le_rfl k)),
          a4.mono (Lv_mono le_rfl k), by omega, by omega⟩).trans
      (pin_end_lemma (v := v) hT hc N n z (phf e be g) hK hD z2 E0 fun b b0 hd => by
        simp only [miss_dummy (z1 _), hcc]
        exact mom_iid hK he hb b0 (fun i => (hd i).trans (Nat.sub_le _ _)) (by positivity) _ g h g0 hg)
    choose N1 n1 n2 using step (v := v) hT hc.ge (θ := θ) (by nlinarith) N
    have cs : 0 ≤ cS (Fintype.card F) l m := by unfold cS; rw [← hq]; positivity
    rw [← hq] at p1
    refine (Pr_mono fun ω h => n2 _ _ _ _ n rfl rfl h).trans ((Pr_or p1 (show _ ≤
      cS (Fintype.card F) l m * q ^ n * Ei A.card D (h + 1) l m c * (1 + 1 / q) *
        (((m + D * h : ℕ) : ℚ) / A.card + c) from ?_)).trans ?_)
    swap
    · rw [mul_right_comm _ (1 + 1 / q), mul_assoc _ (Ei _ _ _ _ _ _), ← Ei_succ, mul_right_comm _ (Ei _ _ _ _ _ _),
        mul_right_comm _ (q ^ n) (1 + 1 / q), ← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) E0
      unfold cS
      rw [← hq]
      push_cast
      have u1 : (q / (q - 1)) ^ 2 ≤ (q / (q - 1)) ^ (l + 1 + 2) := pow_le_pow_right₀ t2 (by omega)
      have u2 : (q / (q - 1)) ^ (l + 2) * (1 + 1 / q) ≤ (q / (q - 1)) ^ (l + 1 + 2) := by
        rw [show l + 1 + 2 = l + 2 + 1 by omega, pow_succ _ (l + 2)]; gcongr
      have u3 := mul_le_mul_of_nonneg_left u1 (show (0 : ℚ) ≤ 1 + (m + 1).choose 2 by positivity)
      have u4 := mul_le_mul_of_nonneg_left u2
        (show (0 : ℚ) ≤ (l + 1) * (1 + (m + 1).choose 2) by positivity)
      linarith
    by_cases go : Go x v κ T m θ N
    swap
    · rw [Pr_false fun _ h => go h.1]; positivity
    have rest : ∀ N' k (a : K), Pr (fun ω : Fin l → A × K => ∃ n', n' + k = n ∧ Ev x v κ T m θ N' n'
          (fun j => (ω j).1.1) (phf e be (g * minpoly F a) ω)) ≤
        cS (Fintype.card F) l m * q ^ n * Ei A.card D (h + 1) l m c * (1 / q) ^ k := fun N' k a => by
      by_cases hk : k ≤ n
      swap
      · rw [Pr_false fun _ ⟨_, a, _⟩ => by omega]; positivity
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hk
      refine (Pr_mono fun _ ⟨n'', a, b⟩ => (show n'' = n' by omega) ▸ b).trans
        ((ih _ _ N' n' (by rw [mul_add] at hl; omega) (hist hK g0 hg a).1 (hist hK g0 hg a).2).trans
          (le_of_eq ?_))
      rw [one_div_pow, pow_add]; field_simp
    let ph : A × K → R → K := fun o => if aeval o.1.1 g ≠ 0 then fun i => o.2 ^ e i * be i else 0
    rw [← Pr_equiv (Fin.consEquiv fun _ => A × K), Pr_eq_Ex, Ex_prod]
    refine (Ex_mono (g := fun o : A × K => cS (Fintype.card F) l m * q ^ n * Ei A.card D (h + 1) l m c *
      (1 + 1 / q) * (1 / q) ^ rp x v κ T m N o.1.1 (ph o)) fun o => ?_).trans ?_
    · have := Pr_or (rest (N1 o.1.1 (ph o)) (rp x v κ T m N o.1.1 (ph o)) o.1.1)
        (rest (NF N o.1.1 (ph o)) (rp x v κ T m N o.1.1 (ph o) + 1) o.1.1)
      refine (Pr_eq_Ex _).ge.trans ((Pr_mono fun ω h => ?_).trans (this.trans (le_of_eq (by ring))))
      simpa only [Fin.consEquiv, Equiv.coe_fn_mk, phf_succ, phf_zero, Fin.cons_zero, Fin.cons_succ] using h.2
    rw [Ex_mul, Ex_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨f, f0, f1, f2⟩ := thick_pack hb hT hc.ge hK hD hθ go
    refine le_trans ?_ (add_le_add (Pr_gf g0 f0 hg f1) (Ex_const_le (Ω := A) c0.le))
    rw [Pr_eq_Ex, ← Ex_add]
    refine Ex_mono fun ξ => ?_
    by_cases h : aeval ξ.1 g = 0 ∨ f.eval ξ.1 = 0
    · rw [ite_eq_left h]
      refine le_trans ((Ex_mono fun a => ?_).trans (Ex_const_le zero_le_one)) (le_add_of_nonneg_right c0.le)
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact q1.le)
    · rw [ite_eq_right h, zero_add, hcc, hq]
      rw [not_or] at h
      simp only [ph, ne_eq, h.1, not_false_eq_true, ite_true]
      exact step_mean hT hc.ge he N ξ.1 (by rw [hK]; exact f2 _ (Fold.gen_of_minpoly (hA _ ξ.2)) h.2)

include hK hA he hb in
/-- **The pin bound with mq, iid pins** (mq = 0 gives the basic case) -/
theorem sharp_bound_iid {η a t0 D' s0 p θ : ℕ} {mm : ℕ → ℕ → ℕ} {ee τ mu al : ℚ}
    (P : Par (Fintype.card F) η (Fintype.card ι) κ a t0 D D' s0 mm ee τ mu al) (hD' : D' ≤ D)
    (hθ : 2 * D * D ≤ θ + 2 * D) (hw : 0 < w) (hp : D * p < A.card) (mq : ℕ → ℕ)
    (x : ι → F) (v : ι → R → F) :
    PinOK (Fin η → F) (fun (ω : Fin p → A × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i)
      x v κ a D' s0
      (pinP2 (Fintype.card F) η (Fintype.card ι) κ a t0 D mm ee τ mu al 0
        (fun δ om => Ei A.card D 0 p δ (((w - 1 : ℕ) : ℚ) / Fintype.card K + om)) mq
        fun ρ => cS (Fintype.card F) p (mq ρ) * Fintype.card F ^ max ρ (3 * ρ + θ + 1 - mq ρ) *
          Ei A.card D 0 p (mq ρ) (w / Fintype.card K))
      (projP (Fintype.card F) η (Fintype.card ι) κ a t0 D' s0 ee mu al) := by
  have q1 : (0 : ℚ) ≤ Fintype.card F - 1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos)
  choose z z1 z2 using fun ω : Fin p → A × K => dummy hK hA hp 1 (fun j => (ω j).1.1) fun j => (ω j).1.2
  refine PinOK.stale (fun ω => fresh (1 : F[X]) fun j => (ω j).1.1) (sharp_bound_gen P (ξ := z) (φ := phf e be 1)
    (δm := κ + 2 * t0) ⟨(Pr_false fun ω h => h (z2 ω)).le, fun _ _ _ => Ei_nonneg _ _ _ _ _ (by positivity),
      fun δ _ b b0 hd om h0 _ => ?_⟩ (by omega) x v mq (fun ρ => mul_nonneg (by unfold cS; positivity)
      (Ei_nonneg _ _ _ _ _ (by positivity))) fun ρ _ _ T hT hc => ?_) P.hD'
    (fun ω j => Fold.gen_of_minpoly (hD'.trans (hA _ (ω j).1.2))) (fun ω j c => ⟨z1 ω j c, ite_eq_left c⟩)
    fun ω j c => ite_eq_right c
  · simp only [miss_dummy (z1 _)]
    exact mom_iid hK he hb b0 hd h0 _ 1 0 one_ne_zero (by simp)
  · have := split_bound_iid (v := v) hK hA he hb hT hc P.hD hθ p 1 0 ⊤ (max ρ (3 * ρ + θ + 1 - mq ρ)) hp one_ne_zero
      (by simp)
    rw [← add_div, show ((w - 1 : ℕ) : ℚ) + 1 = w by exact_mod_cast Nat.sub_add_cancel hw] at this
    refine (Pr_mono fun ω ⟨y, a, b⟩ => sp_ev (ρ := ρ) hT hc (by omega) (by omega) ?_).trans this
    have k := KK_dummy (e := e) (be := be) (fun j c => (z1 ω j c).symm) ⊤ y
    have := dl_mono (v := v) hT hc.ge k
    exact ⟨_, a.mono (Lv_mono le_rfl k), by omega⟩
end SampledLists
#print axioms SampledLists.sharp_bound_iid
