import BackEndCommonLemmas

/-! Lemmas for the back end of the flat proof: the quartic helper rounds, and the column test at η = 1 read through pr. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Pt Fold XP
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

section QuarticRounds
variable {K V W I : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [Fintype I] (β : V →ₗ[K] W →ₗ[K] K)
/-- tensor of (1, x, x², x³) -/
def t4 {l : ℕ} (x : Fin l → K) (c : Fin l → Fin 4) : K := ∏ b, x b ^ (c b : ℕ)
noncomputable def w6 (x : K) (m : Fin 6 → K) : K :=
  m 0 / x ^ 3 + m 1 / x ^ 2 + m 2 / x + m 3 * x + m 4 * x ^ 2 + m 5 * x ^ 3
noncomputable def hIter (ε : ℚ) (l : ℕ) : K → Pt ((Fin l → K) × K) :=
  iter ε (Fin 6 → K) l fun _ x m v => v + w6 x m
lemma sum_cube4 {A : Type} [AddCommMonoid A] {l : ℕ} (f : (Fin (l + 1) → Fin 4) → A) :
    ∑ c, f c = ∑ c : Fin l → Fin 4, ∑ a, f (Fin.cons a c) := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type_right]; rfl

theorem quartic_cube {ε : ℚ} (hε : 6 / (Fintype.card K : ℚ) ≤ ε) : ∀ l (A : (Fin l → Fin 4) → V)
    (B : (Fin l → Fin 4) → W), Rd (hIter ε l) (fun xs => ∀ b, xs b ≠ 0) (∑ c, β (A c) (B c))
      fun x => β (∑ c, t4 x c • A c) (∑ c, t4 x⁻¹ c • B c)
  | 0, _, _ => .nil (by simp [t4])
  | l + 1, A, B => by
    let p := fun i j => ∑ c : Fin l → Fin 4, β (A (Fin.cons i c)) (B (Fin.cons j c))
    let m0 : Fin 6 → K := ![p 0 3, p 0 2 + p 1 3, p 0 1 + p 1 2 + p 2 3, p 1 0 + p 2 1 + p 3 2,
      p 2 0 + p 3 1, p 3 0]
    have key : ∀ x : K, x ≠ 0 → ∑ c : Fin l → Fin 4, β (∑ a : Fin 4, x ^ (a : ℕ) • A (Fin.cons a c))
        (∑ a : Fin 4, x⁻¹ ^ (a : ℕ) • B (Fin.cons a c)) = ∑ c, β (A c) (B c) + w6 x m0 := fun x hx => by
      have e1 : ∑ c, β (A c) (B c) = ∑ a, p a a := by rw [sum_cube4, sum_comm]
      have e2 : ∑ c : Fin l → Fin 4, β (∑ a : Fin 4, x ^ (a : ℕ) • A (Fin.cons a c))
          (∑ a : Fin 4, x⁻¹ ^ (a : ℕ) • B (Fin.cons a c)) =
          ∑ a' : Fin 4, ∑ a : Fin 4, x⁻¹ ^ (a' : ℕ) * (x ^ (a : ℕ) * p a a') := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, p, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      rw [e1, e2]
      simp [Fin.sum_univ_four, w6, m0]
      field_simp
      ring
    refine .cons (ok := (· ≠ 0)) _ (le_trans (by positivity) hε) (fun m v hv => le_trans
      (Pr_mono fun x h => ?_) ((Pr_pow (w := 7) (c := ![m 0 - m0 0, m 1 - m0 1, m 2 - m0 2,
        v - ∑ c, β (A c) (B c), m 3 - m0 3, m 4 - m0 4, m 5 - m0 5])
        fun e => hv (sub_eq_zero.1 (congrFun e 3))).trans (le_trans (by norm_num) hε)))
      ⟨m0, fun x hx => (key x hx).symm⟩ fun x => ?_
    · have h1 := h.1
      have h2 := h.2.trans (key x h1)
      clear_value m0
      simp only [w6] at h2
      field_simp at h2
      simp [Fin.sum_univ_seven]
      linear_combination h2
    · convert quartic_cube hε l (fun c => ∑ a : Fin 4, x ^ (a : ℕ) • A (Fin.cons a c))
        (fun c => ∑ a : Fin 4, x⁻¹ ^ (a : ℕ) • B (Fin.cons a c)) using 2
      · rfl
      rw [sum_cube4, sum_cube4]
      simp [t4, Fin.prod_univ_succ, smul_sum, smul_smul, mul_comm]

end QuarticRounds

variable {F ι R J K Ω X St H Qs : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype Qs] {b q lh : ℕ} (P : XP F R J K (Fin 0) Ω X St H Qs b)
namespace XP
noncomputable instance (ζ : K) : Fintype ((J → K) × Rt P.T ζ) := Fintype.ofFinite _

/-- T(x, w) -/
noncomputable def Tv (ω : Ω) (y0 : J → K) (s : St) (ζ : K) (y' : Rt P.T ζ) (c : (J → K) × Rt P.T ζ)
    (x : F) (w : R → F) : K :=
  ∑ j, c.1 j * ((∑ i, w i • P.φ ω j i - y0 j) / (algebraMap F K x - P.ξ ω j)) +
    (∑ i, w i • P.ev ζ (c.2 * P.psi s ζ i) x - P.ev ζ (c.2 * y') x) / (algebraMap F K (P.T.eval x) - ζ)
/-- its coefficients: row i, and (none) the y terms -/
noncomputable def Cv (ω : Ω) (y0 : J → K) (s : St) (ζ : K) (y' : Rt P.T ζ) (c : (J → K) × Rt P.T ζ)
    (x : F) (i : Option R) : K :=
  ∑ j, c.1 j * (i.elim (- y0 j) (P.φ ω j) / (algebraMap F K x - P.ξ ω j)) +
    P.ev ζ (c.2 * i.elim (- y') (P.psi s ζ)) x / (algebraMap F K (P.T.eval x) - ζ)
lemma Tv_eq (ω y0 s ζ y' c x w) : P.Tv ω y0 s ζ y' c x w =
    ∑ i : Option R, algebraMap F K (i.elim 1 w) * P.Cv ω y0 s ζ y' c x i := by
  simp only [Tv, Cv, ev, Fintype.sum_option, Option.elim, map_one, one_mul, mul_neg, map_neg, eval_neg,
    Algebra.smul_def, sub_div, sum_div, mul_sub, mul_add, mul_sum, sum_add_distrib, sum_sub_distrib,
    neg_div, sum_neg_distrib, mul_div_assoc]
  rw [sum_comm]
  simp only [mul_left_comm]
  ring

variable {pr : K →ₗ[F] F}
lemma recoin (hpr : pr ≠ 0) (κ : ℕ) : ∃ g : ∀ ζ, (J → K) × Rt P.T ζ → P.Coin 1 ζ, (∀ ζ, Function.Bijective (g ζ)) ∧
    ∀ ω y0 s ζ y' c (z : Fin κ → Fin 1 → F) x w, P.reduced.col 1 κ ω y0 s ζ y' (g ζ c) z x w ↔
      ∑ d : Fin κ, x ^ (d : ℕ) * z d 0 = pr (P.Tv ω y0 s ζ y' c x w) := by
  obtain ⟨k, hk⟩ := (trc_bij (F := F) (K := K) (J := Unit)).2 (pr ∘ₗ LinearMap.proj ())
  have e : ∀ a, pr a = Algebra.trace F K (k () * a) := fun a => by
    simpa [trc_apply] using (LinearMap.congr_fun hk fun _ => a).symm
  have k0 : k () ≠ 0 := fun z => hpr (LinearMap.ext fun a => by simp [e, z])
  refine ⟨fun ζ c _ => (k () • c, 0), fun ζ => ⟨fun a b h => smul_right_injective _ k0
    (congrArg Prod.fst (congrFun h 0)), fun c => ⟨(k ())⁻¹ • (c 0).1, funext fun l => Prod.ext
      (by rw [Subsingleton.elim l 0]; simp [k0]) (Subsingleton.elim _ _)⟩⟩,
    fun ω y0 s ζ y' c z x w => ?_⟩
  rw [Form.col, Fin.forall_fin_one, e, Fin.sum_univ_zero, add_zero]
  refine iff_of_eq (congrArg _ (congrArg _ ?_))
  simp only [Tv, reduced, ev, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_mul_assoc,
    map_smul, eval_smul, mul_add, mul_sum, mul_assoc, ← mul_div_assoc (k ()), mul_sub, mul_smul_comm]
end XP
end SampledLists
