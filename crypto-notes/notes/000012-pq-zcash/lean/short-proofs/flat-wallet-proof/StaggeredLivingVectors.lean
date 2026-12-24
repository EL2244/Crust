import StaggeredPlanes
import PairwiseSeedsHilbert

/-! Two lemmas for staggered_bound: Live.sat and twowise_seed_bound. -/
open Polynomial Finset Module Submodule
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F R J K : Type} [Field F] [Fintype F] [Fintype R] [Fintype J] [Field K] [Algebra F K]

section Layers
variable {A : Type} [CommRing A] [Algebra F A] {Θ Y : A} {Φ : R → A} {g : A →ₗ[F] F} {z : F[X]} {a b : PG F R}
lemma Np_eval (a : PG F R) : (Np Φ Y a).eval Θ = Dl Θ Φ Y a := by
  simp [Np, eval_finsetSum, eval_map_algebraMap, Dl]
lemma Np_add (a b : PG F R) : Np Φ Y (a + b) = Np Φ Y a + Np Φ Y b := by
  simp [Np, mul_add, sum_add_distrib]; ring
lemma cm_add (f f' : A[X]) : cm g (f + f') = cm g f + cm g f' := by ext n; simp [cm_coeff]
lemma live_iff : Live Θ Φ Y g z a ↔ ∃ G, (X - C Θ) * G = Np Φ Y a ∧ cm g G = z * a.1 :=
  ⟨fun h => ⟨_, Np_div h.1, h.2⟩, fun ⟨G, p, q⟩ => ⟨show Dl Θ Φ Y a = 0 by rw [← Np_eval, ← p]; simp,
    by rwa [← p, mul_divByMonic_cancel_left _ (monic_X_sub_C Θ)]⟩⟩
theorem Live.add (h : Live Θ Φ Y g z a) (h' : Live Θ Φ Y g z b) : Live Θ Φ Y g z (a + b) :=
  let ⟨G, p, q⟩ := live_iff.1 h; let ⟨G', p', q'⟩ := live_iff.1 h'
  live_iff.2 ⟨G + G', by rw [mul_add, p, p', Np_add], by rw [cm_add, q, q', Prod.fst_add, mul_add]⟩
theorem Live.smul (h : Live Θ Φ Y g z a) (f : F[X]) : Live Θ Φ Y g z (f • a) :=
  let ⟨G, p, q⟩ := live_iff.1 h
  live_iff.2 ⟨f.map (algebraMap F A) * G, by rw [mul_left_comm, p, Np_smul], by
    rw [cm_mul, q, mul_left_comm]; rfl⟩
lemma div_rem (P : A[X]) (Θ : A) : ∃ G, P = (X - C Θ) * G + C (P.eval Θ) :=
  let ⟨G, h⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := Θ); ⟨G, by rw [← h]; ring⟩
lemma top_zero {H : A[X]} {k : ℕ} (h : ((X - C Θ) * H).natDegree ≤ k) (n) (hn : k ≤ n) : H.coeff n = 0 := by
  nontriviality A
  by_cases z : H = 0
  · simp [z]
  rw [(monic_X_sub_C Θ).natDegree_mul' z, natDegree_X_sub_C] at h
  exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- living vectors are saturated -/
theorem Live.sat (cl : ∀ U : Submodule F A, (∀ a ∈ U, Θ * a ∈ U) → (∀ a ∈ U, g a = 0) → U = ⊥) {f : F[X]}
    (f0 : f ≠ 0) (h : Live Θ Φ Y g z (f • a)) : Live Θ Φ Y g z a := by
  obtain ⟨G', p, q⟩ := live_iff.1 h
  obtain ⟨G, e⟩ := div_rem (Np Φ Y a) Θ
  generalize (Np Φ Y a).eval Θ = d at e
  obtain ⟨H, rfl⟩ : ∃ H, G' = f.map (algebraMap F A) * G + H := ⟨_, (add_sub_cancel _ _).symm⟩
  have k : (X - C Θ) * H = f.map (algebraMap F A) * C d := by rw [Np_smul, e] at p; linear_combination p
  have t := top_zero (k := f.natDegree) ((congrArg natDegree k).le.trans ((natDegree_mul_C_le _ _).trans natDegree_map_le))
  rw [cm_add, cm_mul] at q
  have q' : cm g H = f * (z * a.1 - cm g G) := by
    have : (f • a).1 = f * a.1 := rfl
    rw [this] at q; linear_combination q
  have H0 : cm g H = 0 := eq_zero_of_dvd_of_degree_lt ⟨_, q'⟩ (by
    rw [degree_eq_natDegree f0, degree_lt_iff_coeff_zero]
    intro n c; rw [cm_coeff, t n c, map_zero])
  have m : ∀ n, H.coeff n ∈ span F (Set.range H.coeff) := fun n => subset_span ⟨n, rfl⟩
  have m' : ∀ n, (X * H).coeff n ∈ span F (Set.range H.coeff) := fun n => by
    cases n; exacts [by simp, by simpa using m _]
  have c : ∀ n, (X * H).coeff n - Θ * H.coeff n = f.coeff n • d := fun n => by
    simpa [sub_mul, Algebra.smul_def] using congrArg (coeff · n) k
  have md : d ∈ span F (Set.range H.coeff) := by
    rw [← smul_mem_iff _ (leadingCoeff_ne_zero.2 f0), leadingCoeff, ← c, t _ le_rfl]; simpa using m' _
  have := cl (span F (Set.range H.coeff)) (span_le (p := (span F _).comap (LinearMap.mulLeft F Θ)).2 (by
      rintro _ ⟨n, rfl⟩
      show Θ * H.coeff n ∈ span F (Set.range H.coeff)
      rw [show Θ * H.coeff n = (X * H).coeff n - f.coeff n • d by rw [← c]; ring]
      exact sub_mem (m' n) (smul_mem _ _ md)))
    (span_le (p := LinearMap.ker g).2 (by
      rintro _ ⟨n, rfl⟩
      show g _ = 0
      rw [← cm_coeff, H0, coeff_zero]))
  rw [this, mem_bot] at md
  rw [H0] at q'
  exact live_iff.2 ⟨G, by simp [e, md], (sub_eq_zero.1 ((mul_eq_zero.1 q'.symm).resolve_left f0)).symm⟩
/-- coefficient n of the quotient is Dl of the part above X^(n+1) -/
lemma quo_coeff {G : A[X]} {n : ℕ} {ν τ : PG F R} (h : (X - C Θ) * G = Np Φ Y ((X ^ (n + 1) : F[X]) • ν + τ))
    (hτ : τ ∈ Lw 0 (n + 1)) : G.coeff n = Dl Θ Φ Y ν := by
  obtain ⟨G', e⟩ := div_rem (Np Φ Y ν) Θ
  rw [Np_eval] at e
  have z : ∀ m, n + 1 ≤ m → (Np Φ Y τ).coeff m = 0 := fun m c => by simp [Np, hτ.1 m c, hτ.2 _ m c]
  have k : (X - C Θ) * (G - X ^ (n + 1) * G') = C (Dl Θ Φ Y ν) * X ^ (n + 1) + Np Φ Y τ := by
    rw [Np_add, Np_smul, e, Polynomial.map_pow, map_X] at h; linear_combination h
  have t := top_zero (k := n + 1) ((congrArg natDegree k).le.trans ((natDegree_add_le _ _).trans (max_le
    (natDegree_C_mul_X_pow_le _ _) (natDegree_le_iff_coeff_eq_zero.2 fun m c => z m c.le)))) _ le_rfl
  have := congrArg (coeff · (n + 1)) k
  simp only [sub_mul, coeff_sub (X * _), coeff_X_mul, coeff_C_mul, t, coeff_add, z _ le_rfl] at this
  simpa [coeff_X_pow_mul'] using this
end Layers

open Classical in
lemma Pr_ker {U Y : Type} [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup Y] [Module F Y] [Finite Y]
    (f : U →ₗ[F] Y) : Pr (fun u => f u = 0) =
      ∑ l : Y →ₗ[F] F, if ∀ u, l (f u) = 0 then 1 / (Fintype.card F : ℚ) ^ finrank F Y else 0 := by
  have : Module.Finite F U := Module.Finite.of_finite
  have : Module.Finite F Y := Module.Finite.of_finite
  have a := LinearMap.finrank_range_add_finrank_ker f
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  rw [← sum_filter, sum_const, show (univ.filter fun l : Y →ₗ[F] F => ∀ u, l (f u) = 0) =
    fs (LinearMap.range f).dualAnnihilator by ext l; simp [mem_fs], card_fs, ← b]
  refine (Pr_subm (LinearMap.ker f)).trans ?_
  rw [← a, Nat.add_sub_cancel, pow_add, nsmul_eq_mul, one_div_pow]
  push_cast; field_simp

lemma det_li {a b c : PG F R} {i k} {ξ : K} (d : aeval ξ (det3 a b c i k) ≠ 0) :
    LinearIndependent K fun t => evx F R ξ (![c, b, a] t) :=
  Fintype.linearIndependent_iff.2 fun s e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrFun (congrArg Prod.snd e) i
    have e3 := congrFun (congrArg Prod.snd e) k
    simp [Fin.sum_univ_three, evx] at e1 e2 e3
    simp only [det3, cross, map_add, map_sub, map_mul] at d
    intro t
    refine (mul_eq_zero.1 ?_).resolve_right d
    fin_cases t
    · show s 0 * _ = 0
      linear_combination (aeval ξ (a.2 i) * aeval ξ (b.2 k) - aeval ξ (a.2 k) * aeval ξ (b.2 i)) * e1 +
        (aeval ξ (a.2 k) * aeval ξ b.1 - aeval ξ (b.2 k) * aeval ξ a.1) * e2 -
        (aeval ξ (a.2 i) * aeval ξ b.1 - aeval ξ (b.2 i) * aeval ξ a.1) * e3
    · show s 1 * _ = 0
      linear_combination (aeval ξ (c.2 i) * aeval ξ (a.2 k) - aeval ξ (c.2 k) * aeval ξ (a.2 i)) * e1 +
        (aeval ξ (c.2 k) * aeval ξ a.1 - aeval ξ (a.2 k) * aeval ξ c.1) * e2 -
        (aeval ξ (c.2 i) * aeval ξ a.1 - aeval ξ (a.2 i) * aeval ξ c.1) * e3
    · show s 2 * _ = 0
      linear_combination (aeval ξ (b.2 i) * aeval ξ (c.2 k) - aeval ξ (b.2 k) * aeval ξ (c.2 i)) * e1 +
        (aeval ξ (b.2 k) * aeval ξ c.1 - aeval ξ (c.2 k) * aeval ξ b.1) * e2 -
        (aeval ξ (b.2 i) * aeval ξ c.1 - aeval ξ (c.2 i) * aeval ξ b.1) * e3

noncomputable def cof (N : ℕ) : F[X] →ₗ[F] Fin N → F := LinearMap.pi fun b => lcoeff F b
noncomputable def rev {N : ℕ} (n : ℕ) (l : (Fin N → F) →ₗ[F] F) : F[X] :=
  ∑ b : Fin N, monomial (n - b) (l (Pi.single b 1))
lemma rev_mul {N n : ℕ} (h : N ≤ n) (l : (Fin N → F) →ₗ[F] F) (f : F[X]) : (rev n l * f).coeff n = l (cof N f) := by
  rw [rev, sum_mul, finsetSum_coeff, LinearMap.pi_apply_eq_sum_univ]
  refine sum_congr rfl fun b _ => ?_
  have := coeff_monomial_mul f (n - b) b (l (Pi.single b 1))
  rw [show (b : ℕ) + (n - b) = n by omega] at this
  rw [this, mul_comm]
  congr 2; funext j; simp [Pi.single_apply, eq_comm]
lemma rev_zero {N n : ℕ} (h : N ≤ n) {l : (Fin N → F) →ₗ[F] F} {c : F[X]}
    (z : ∀ m, n + 1 ≤ m + N → (rev n l - X ^ (n + 1) * c).coeff m = 0) : l = 0 := by
  refine (Pi.basisFun F _).ext fun b => ?_
  have := z (n - b) (by omega)
  rw [coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero, ← coeff_mul_X_pow _ b,
    show n - b + b = n by omega, rev_mul h] at this
  rw [LinearMap.zero_apply, ← this]
  congr 1; funext j; simp [cof, Pi.single_apply, Fin.val_inj]

variable {κ ω N1 N2 : ℕ} {e1 e2 : PG F R}
open Classical in
lemma K_lin (B : PB κ ω e1 e2 N1 N2) (p0 : e1.1 ≠ 0) : ∃ (Λ : Type) (_ : Fintype Λ) (l0 : Λ) (ν : Λ → PG F R),
    Fintype.card Λ = Fintype.card F ^ ω ∧
    (∀ l ≠ l0, ∃ i k, det3 e1 e2 (ν l) i k ≠ 0 ∧ (det3 e1 e2 (ν l) i k).natDegree < ω) ∧
    ∀ (A : Type) [CommRing A] [Algebra F A] [Finite A] (Θ Y : A) (Φ : R → A),
      Pr (fun g : A →ₗ[F] F => ∃ z ∈ degreeLT F κ, Live Θ Φ Y g z e1 ∧ Live Θ Φ Y g z e2) ≤
      ∑ l, if ∀ t, Dl Θ Φ Y (![ν l, e2, e1] t) = 0 then 1 / (Fintype.card F : ℚ) ^ ω else 0 := by
  let Wm : degreeLT F κ →ₗ[F] (Fin N1 → F) × (Fin N2 → F) :=
    (cof N1 ∘ₗ LinearMap.mulRight F e1.1).prod (cof N2 ∘ₗ LinearMap.mulRight F e2.1) ∘ₗ Submodule.subtype _
  have inj : Function.Injective Wm := (injective_iff_map_eq_zero Wm).2 fun z e => Subtype.ext (by_contra fun z0 => by
    have z0 : z.1 ≠ 0 := z0
    have a := (natDegree_lt_iff_degree_lt z0).2 (mem_degreeLT.1 z.2)
    have b := deg_lt p0 B.m1.1
    exact mul_ne_zero z0 p0 (leadingCoeff_eq_zero.1 (congrFun (congrArg Prod.fst e)
      ⟨_, natDegree_mul_le.trans_lt (show z.1.natDegree + e1.1.natDegree < N1 by omega)⟩)))
  let Q := (LinearMap.range Wm).mkQ
  have fin : Finite (((Fin N1 → F) × (Fin N2 → F)) ⧸ LinearMap.range Wm) := Quotient.finite _
  have dY : finrank F (((Fin N1 → F) × (Fin N2 → F)) ⧸ LinearMap.range Wm) = ω := by
    have := (LinearMap.range Wm).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj inj, dLT] at this
    have := B.sum
    simp at *; omega
  obtain ⟨n, h1, h2, h3⟩ : ∃ n, N1 ≤ n ∧ N2 ≤ n ∧ κ ≤ n := ⟨N1 + N2 + κ, by omega⟩
  let L1 := fun l : (_ ⧸ LinearMap.range Wm) →ₗ[F] F => rev n (l ∘ₗ Q ∘ₗ LinearMap.inl F _ _)
  let L2 := fun l : (_ ⧸ LinearMap.range Wm) →ₗ[F] F => rev n (l ∘ₗ Q ∘ₗ LinearMap.inr F _ _)
  have pr : ∀ l f1 f2, (L1 l * f1 + L2 l * f2).coeff n = l (Q (cof N1 f1, cof N2 f2)) := fun l f1 f2 => by
    rw [coeff_add, rev_mul h1, rev_mul h2]
    simp only [LinearMap.comp_apply, ← map_add]; simp
  have dv : ∀ u : PG F R, ∃ ν, ∃ τ ∈ Lw 0 (n + 1), u = (X ^ (n + 1) : F[X]) • ν + τ := fun u => by
    have m : ∀ (f : F[X]) k, n + 1 ≤ k → (f %ₘ X ^ (n + 1)).coeff k = 0 := fun f =>
      (degree_lt_iff_coeff_zero _ _).1 (degree_X_pow (R := F) (n + 1) ▸ degree_modByMonic_lt f (monic_X_pow _))
    have e : ∀ f : F[X], f = X ^ (n + 1) * (f /ₘ X ^ (n + 1)) + f %ₘ X ^ (n + 1) := fun f => by
      rw [add_comm, modByMonic_add_div]
    exact ⟨(u.1 /ₘ X ^ (n + 1), fun i => u.2 i /ₘ X ^ (n + 1)), (u.1 %ₘ X ^ (n + 1), fun i => u.2 i %ₘ X ^ (n + 1)),
      ⟨m _, fun _ => m _⟩, Prod.ext (e _) (funext fun _ => e _)⟩
  choose ν τ t1 t2 using fun l => dv (L1 l • e1 + L2 l • e2)
  refine ⟨_, inferInstance, 0, ν, by rw [Module.card_eq_pow_finrank (K := F), Subspace.dual_finrank_eq, dY],
    fun l l0 => ?_, fun A _ _ _ Θ Y Φ => ?_⟩
  · have t3 : τ l ∈ Lw κ (n + 1) := ⟨fun m c => by
      by_cases c' : n + 1 ≤ m
      · exact (t1 l).1 m c'
      have a := pr l (X ^ (n - m) * e1.1) (X ^ (n - m) * e2.1)
      rw [show Q (cof N1 (X ^ (n - m) * e1.1), cof N2 (X ^ (n - m) * e2.1)) = 0 from (Quotient.mk_eq_zero _).2 ⟨⟨X ^ (n - m), mem_degreeLT.2 (by
        rw [degree_X_pow]; exact_mod_cast (by omega)) ⟩, rfl⟩, map_zero, mul_left_comm, mul_left_comm (L2 l),
        ← mul_add, coeff_X_pow_mul', ite_eq_left (by omega), show n - (n - m) = m by omega,
        show L1 l * e1.1 + L2 l * e2.1 = X ^ (n + 1) * (ν l).1 + (τ l).1 from congrArg Prod.fst (t2 l),
        coeff_add, coeff_X_pow_mul', ite_eq_right c', zero_add] at a
      exact a, (t1 l).2⟩
    obtain ⟨i, k, d⟩ := det3_ne (c := ν l) p0 (fun z => p0 (ind_of B.pd (-e2.1) e1.1 (Prod.ext (by simp [mul_comm])
      (funext fun i => by
        have := congrFun z i
        simp only [cross, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Prod.snd_zero] at this ⊢
        linear_combination -this))).2) fun h => by
      obtain ⟨c1, c2, e⟩ := mem_span_pair.1 (B.sat h)
      obtain ⟨a, b⟩ := B.pd (L1 l - X ^ (n + 1) * c1) (L2 l - X ^ (n + 1) * c2) (n + 1) (by
        convert t3 using 1
        rw [← sub_eq_iff_eq_add'.2 (t2 l), ← e]; module)
      exact l0 (Submodule.linearMap_qext _ (LinearMap.prod_ext (rev_zero h1 a) (rev_zero h2 b)))
    have e : det3 e1 e2 (τ l) i k = -(X ^ (n + 1) * det3 e1 e2 (ν l) i k) := by
      rw [← sub_eq_iff_eq_add'.2 (t2 l)]; simp [det3, cross]; ring
    have := det3_deg B.m1 B.m2 t3 (i := i) (k := k) (by rw [e]; simpa using d)
    rw [e, natDegree_neg, natDegree_X_pow_mul _ d] at this
    exact ⟨i, k, d, by have := B.sum; omega⟩
  by_cases kl : e1 ∈ KD0 F Θ Φ Y ∧ e2 ∈ KD0 F Θ Φ Y
  swap
  · rw [Pr_false fun _ ⟨_, _, a, b⟩ => kl ⟨a.1, b.1⟩]; exact sum_nonneg fun _ _ => by positivity
  let c : A[X] → (A →ₗ[F] F) →ₗ[F] F[X] := fun G => ⟨⟨fun g => cm g G, fun _ _ => by ext; simp [cm_coeff]⟩,
    fun _ _ => by ext; simp [cm_coeff]⟩
  refine (Pr_mono ?_).trans ((Pr_ker (Q ∘ₗ (cof N1 ∘ₗ c (Np Φ Y e1 /ₘ (X - C Θ))).prod
    (cof N2 ∘ₗ c (Np Φ Y e2 /ₘ (X - C Θ))))).le.trans (sum_le_sum fun l _ => ?_))
  · rintro g ⟨z, z1, a, b⟩
    exact (Quotient.mk_eq_zero _).2 ⟨⟨z, z1⟩, Prod.ext (congrArg (cof N1) a.2.symm) (congrArg (cof N2) b.2.symm)⟩
  rw [dY]
  split_ifs with a b <;> try positivity
  · rfl
  refine absurd (fun t => ?_) b
  fin_cases t
  exacts [(Module.forall_dual_apply_eq_zero_iff F _).1 fun g => by
    have := quo_coeff (Θ := Θ) (Φ := Φ) (Y := Y) (ν := ν l) (G := (L1 l).map (algebraMap F A) * (Np Φ Y e1 /ₘ (X - C Θ)) +
      (L2 l).map (algebraMap F A) * (Np Φ Y e2 /ₘ (X - C Θ))) (by
        rw [← t2, Np_add, Np_smul, Np_smul, mul_add, mul_left_comm, Np_div kl.1, mul_left_comm, Np_div kl.2]) (t1 l)
    show g (Dl Θ Φ Y (ν l)) = 0
    rw [← this, ← cm_coeff, cm_add, cm_mul, cm_mul, pr]
    exact a g, kl.2, kl.1]

variable [Fintype K] {C : Type} [Fintype C] {φ : C → R → K} {c0 : ℚ}
lemma sum_uniq {p : K → C → Prop} (h : ∀ o y y', p y o → p y' o → y = y') :
    ∑ y, Pr (p y) ≤ Pr fun o => ∃ y, p y o := by
  classical
  simp only [Pr_eq_Ex, ← Ex_sum]
  refine Ex_mono fun o => ?_
  split_ifs with c
  · rw [sum_boole]; exact_mod_cast card_le_one.2 fun y a y' b => h o _ _ (by simpa using a) (by simpa using b)
  · exact (sum_eq_zero fun y _ => ite_eq_right fun e => c ⟨y, e⟩).le
lemma sum_fit {k : ℕ} {a : Fin (k + 1) → K × (R → K)} (h : LinearIndependent K a) {t0} (p : (a t0).1 ≠ 0) :
    ∃ g : Fin k → R → K, LinearIndependent K g ∧ ∑ y, Pr (fun o => ∀ t, ∑ i, φ o i * (a t).2 i = y * (a t).1) ≤
      Pr fun o => ∀ t, ∑ i, φ o i * g t i = 0 :=
  let ⟨g, g1, g2⟩ := plane h
  ⟨g, g1, (sum_uniq fun _ _ _ u w => mul_right_cancel₀ p ((u t0).symm.trans (w t0))).trans
    (Pr_mono fun _ ⟨y, e⟩ => g2 _ y e)⟩
lemma TwoWise.two' (W : TwoWise φ c0) {g : Fin 2 → R → K} (h : LinearIndependent K g) :
    Pr (fun o => ∀ t, ∑ i, φ o i * g t i = 0) ≤ c0 ^ 2 :=
  (Pr_mono fun _ k => ⟨k 0, k 1⟩).trans (W.two (g 0) (g 1) (by convert h using 1; ext1 t; fin_cases t <;> rfl))
lemma gen_surj {ξ : K} (h : finrank F K ≤ (minpoly F ξ).natDegree) (u : K) : ∃ f : F[X], aeval ξ f = u :=
  have : Module.Finite F K := Module.Finite.of_finite
  let ⟨f, e⟩ := sep_surj (sep_of (ξ := fun _ : Unit => ξ) (fun _ => h) (Function.injective_of_subsingleton _)) rfl
    fun _ => u
  ⟨f, e ()⟩
lemma prod_le_two {x : J → ℚ} (h0 : ∀ j, 0 ≤ x j) (h : ∑ j, x j ≤ 1 / 2) : ∏ j, (x j + 1) ≤ 2 := by
  classical
  have : ∀ S : Finset J, (∏ j ∈ S, (x j + 1)) * (1 - ∑ j ∈ S, x j) ≤ 1 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S e ih =>
      rw [prod_insert e, sum_insert e]
      have p : 0 ≤ ∏ j ∈ S, (x j + 1) := prod_nonneg fun j _ => by have := h0 j; positivity
      have s : 0 ≤ ∑ j ∈ S, x j := sum_nonneg fun j _ => h0 j
      nlinarith [mul_nonneg p (mul_nonneg (h0 a) (add_nonneg (h0 a) s))]
  have p : 0 ≤ ∏ j, (x j + 1) := prod_nonneg fun j _ => by have := h0 j; positivity
  nlinarith [this univ]

theorem twowise_seed_bound [DecidableEq J] (W : TwoWise φ c0) (c1 : 0 ≤ c0) {wt : ℚ} (w1 : 1 ≤ wt)
    (w2 : c0 * Fintype.card K ≤ wt) (hp : 0 < Fintype.card J) (A : J → Finset K)
    (hA : Pairwise fun j j' => Disjoint (A j) (A j')) (hG : ∀ j, ∀ ξ ∈ A j, finrank F K ≤ (minpoly F ξ).natDegree)
    {t0 : ℕ} (hN : ∀ j, 2 * Fintype.card J * t0 * wt ≤ (A j).card) {P : Submodule F[X] (PG F R)} (H : IsPl κ ω P)
    {π : PG F R} (h : π ∈ P) (p0 : π.1 ≠ 0) (pd : π.1.natDegree < t0) :
    Pr (fun o : (∀ j, A j × C) × ((J → K) →ₗ[F] F) => KP κ P (fun j => (o.1 j).1.1) (fun j => φ (o.1 j).2) o.2) ≤
      pK (Fintype.card F) (fun j => (A j).card) c0 wt ω := by
  classical
  obtain ⟨e1, e2, N1, N2, B, rfl⟩ := H
  wlog q0 : e1.1 ≠ 0 generalizing e1 e2 N1 N2
  · rw [Set.pair_comm] at h ⊢; exact this e2 e1 N2 N1 B.symm h (B.p.resolve_left q0)
  obtain ⟨Λ, _, l0, ν, k1, k2, k3⟩ := K_lin B q0
  have T0 : 0 < t0 := by omega
  have n0 : ∀ j, (0 : ℚ) < (A j).card := fun j => lt_of_lt_of_le (by positivity) (hN j)
  let S : Λ → K → ℚ := fun l ξ => ∑ y, Pr fun o => ∀ t, Fit ξ (φ o) y (![ν l, e2, e1] t)
  have s2 : ∀ l j, ∀ ξ ∈ A j, S l ξ ≤ c0 * wt ∧ (aeval ξ π.1 ≠ 0 → S l ξ ≤ c0) := fun l j ξ a => by
    have li : LinearIndependent K fun t => evx F R ξ (![e2, e1] t) := Fintype.linearIndependent_iff.2 fun s e => by
      obtain ⟨f, a1⟩ := gen_surj (hG j ξ a) (s 0)
      obtain ⟨f', a2⟩ := gen_surj (hG j ξ a) (s 1)
      have := B.symm.ev (ξ := ξ) f f' (by rw [map_add, evx_smul, evx_smul, a1, a2]; simpa using e)
      rw [a1, a2] at this
      exact Fin.forall_fin_two.2 this
    by_cases c : ∃ t, (evx F R ξ (![e2, e1] t)).1 ≠ 0
    · obtain ⟨t, c⟩ := c
      obtain ⟨g, g1, g2⟩ := sum_fit (φ := φ) li c
      have : S l ξ ≤ c0 := by
        refine le_trans (sum_le_sum fun y _ => Pr_mono fun o k t => ?_)
          (g2.trans ((Pr_mono fun _ k => k 0).trans (W.one _ (g1.ne_zero 0))))
        exact k t.succ
      exact ⟨this.trans (le_mul_of_one_le_right c1 w1), fun _ => this⟩
    · push Not at c
      refine ⟨(sum_le_card_nsmul _ _ (c0 ^ 2) fun y _ => (Pr_mono fun o k t => ?_).trans (W.two'
        (g := fun t => (evx F R ξ (![e2, e1] t)).2) (Fintype.linearIndependent_iff.2 fun s e =>
          Fintype.linearIndependent_iff.1 li s (Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst, c]; simp)
          (by simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] using e))))).trans ?_, fun n => absurd ?_ n⟩
      · exact (k t.succ).trans (mul_eq_zero_of_right _ (c t))
      · rw [card_univ, nsmul_eq_mul]; nlinarith
      · obtain ⟨d1, d2, rfl⟩ := mem_span_pair.1 h
        have a1 : aeval ξ e2.1 = 0 := c 0
        have a2 : aeval ξ e1.1 = 0 := c 1
        simp [a1, a2]
  have mean : ∀ l j (m : F[X]) (b : ℚ), 0 ≤ b → (∀ ξ ∈ A j, aeval ξ m ≠ 0 → S l ξ ≤ b) → Ex (fun ξ : A j => S l ξ.1) ≤
      c0 * wt * ((((A j).filter fun u => (m.map (algebraMap F K)).eval u = 0).card : ℚ) / (A j).card) + b := by
    intro l j m b b0 hb
    rw [← Pr_sub (A j) fun u => (m.map (algebraMap F K)).eval u = 0, Pr_eq_Ex, ← Ex_mul]
    refine le_trans (Ex_mono fun ξ => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le b0)))
    split_ifs with c
    · linarith [(s2 l j _ ξ.2).1]
    · simpa using hb _ ξ.2 (by rwa [eval_map_algebraMap] at c)
  have S0 : ∀ l j, 0 ≤ Ex fun ξ : A j => S l ξ.1 := fun l j =>
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Pr_nonneg _) (by positivity)
  have main : ∑ l, ∏ j, Ex (fun ξ : A j => S l ξ.1) ≤ Fintype.card F ^ ω *
      pK (Fintype.card F) (fun j => (A j).card) c0 wt ω := by
    have qp : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [← add_sum_erase _ _ (mem_univ l0), pK, mul_add, mul_add]
    refine add_le_add ?_ ((sum_le_card_nsmul _ _ _ fun l hl => ?_).trans ((nsmul_eq_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast k1 ▸ card_le_univ _) (mul_nonneg (by positivity) (by
        split_ifs; exacts [le_rfl, mul_nonneg (by positivity) (Ecal_nonneg _ _ (by positivity))])))))
    · refine (prod_le_prod₀ (fun j _ => S0 _ j) (g := fun j => c0 * (wt * (t0 / (A j).card) + 1)) fun j _ =>
        (mean l0 j π.1 c0 c1 fun ξ a => (s2 _ j ξ a).2).trans ?_).trans ?_
      · rw [mul_add, mul_one, mul_assoc]
        gcongr
        exact (roots_le _ (by simpa)).trans (natDegree_map_le.trans pd.le)
      rw [prod_mul_distrib, prod_const, card_univ, mul_left_comm, mul_div_cancel₀ _ (by positivity)]
      refine mul_le_mul_of_nonneg_left (prod_le_two (fun j => by positivity) ((sum_le_card_nsmul _ _
        (1 / (2 * Fintype.card J) : ℚ) fun j _ => ?_).trans (le_of_eq ?_))) (by positivity)
      · rw [← mul_div_assoc, div_le_div_iff₀ (n0 j) (by positivity)]; linarith [hN j]
      · rw [card_univ, nsmul_eq_mul]; field_simp
    obtain ⟨i, k, d0, d1⟩ := k2 l (ne_of_mem_erase hl)
    rw [ite_eq_right (by omega), ← mul_assoc, ← mul_pow]
    refine (prod_le_prod₀ (fun j _ => S0 _ j) fun j _ => (mean l j (det3 e1 e2 (ν l) i k) (c0 * wt * (c0 / wt))
      (by positivity) fun ξ _ d => ?_).trans (mul_add _ _ _).ge).trans ?_
    · obtain ⟨t, c⟩ : ∃ t, (evx F R ξ (![ν l, e2, e1] t)).1 ≠ 0 := by
        by_contra! c
        have a0 : aeval ξ (ν l).1 = 0 := c 0
        have a1 : aeval ξ e2.1 = 0 := c 1
        have a2 : aeval ξ e1.1 = 0 := c 2
        exact d (by simp [det3, cross, a0, a1, a2])
      obtain ⟨g, g1, g2⟩ := sum_fit (φ := φ) (det_li d) c
      exact g2.trans ((W.two' g1).trans (le_of_eq (by field_simp)))
    · rw [prod_mul_distrib, prod_const, card_univ]
      exact mul_le_mul_of_nonneg_left (prod_Ecal _ _ (fun j => by exact_mod_cast n0 j) hp ((roots_sum A hA
        (by simpa)).trans (natDegree_map_le.trans (by omega))) (by positivity)) (by positivity)
  rw [Pr_eq_Ex, Ex_prod]
  have un := fun o : ∀ j, A j × C => union univ _ _ (fun y _ => k3 (J → K) (fun j => (o j).1.1) y
    fun i j => φ (o j).2 i) (KP κ (span F[X] {e1, e2}) (fun j => (o j).1.1) fun j => φ (o j).2)
    fun g ⟨y, z, z1, k⟩ => ⟨y, mem_univ _, z, z1, k _ sp1, k _ sp2⟩
  refine (Ex_mono fun o => (Pr_eq_Ex _).ge.trans (un o)).trans ?_
  rw [← div_le_iff₀' (by exact_mod_cast Nat.pow_pos Fintype.card_pos)] at main
  refine le_trans ?_ main
  simp only [Ex_sum]
  rw [sum_comm, sum_div]
  refine sum_le_sum fun l _ => ?_
  simp only [S, Ex_sum]
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_div]
  refine sum_le_sum fun y _ => ?_
  have := Pr_pi_le (O := fun j => A j × C) (fun j o => ∀ t, Fit o.1.1 (φ o.2) (y j) (![ν l, e2, e1] t)) _
    fun j => le_of_eq (show _ = Ex fun ξ : A j => Pr fun o => ∀ t, Fit ξ.1 (φ o) (y j) (![ν l, e2, e1] t) by
      simp only [Pr_eq_Ex, Ex_prod])
  refine le_trans ?_ (div_le_div_of_nonneg_right this (by positivity))
  rw [Pr_eq_Ex, div_eq_inv_mul (Ex _), ← Ex_mul]
  refine Ex_mono fun o => ?_
  by_cases c : ∀ t, Dl (fun j => (o j).1.1) (fun i j => φ (o j).2 i) y (![ν l, e2, e1] t) = 0
  · have : ∀ j t, Fit (o j).1.1 (φ (o j).2) (y j) (![ν l, e2, e1] t) := fun j t => sub_eq_zero.1 (by
      simpa only [Dl, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Fold.aeval_pi', Pi.zero_apply]
        using congrFun (c t) j)
    rw [ite_eq_left c, ite_eq_left this]
    simp
  · rw [ite_eq_right c]; positivity
end SampledLists
#print axioms SampledLists.Live.sat
#print axioms SampledLists.twowise_seed_bound
