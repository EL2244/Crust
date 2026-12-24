import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Frobenius halving and the inner-product layer. -/
namespace LayeredSumcheck.FrobeniusHalving
open Finset Polynomial
open scoped Classical
set_option linter.deprecated false

/-! ## Counting tools -/

theorem card_fiber {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B)
    (hf : Function.Surjective f) (b : B) :
    Nat.card {a // f a = b} * Nat.card B = Nat.card A := by
  have e : {a // f a = b} ≃ f.ker := AddMonoidHom.fiberEquivKerOfSurjective hf b
  rw [Nat.card_congr e, ← AddSubgroup.card_mul_index f.ker, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.card_top]

/-- Merging claims with independent uniform coefficients: error exactly 1/|F|. -/
theorem merge {F ι : Type*} [Field F] [Fintype ι] (d : ι → F) (hd : d ≠ 0) (b : F) :
    Nat.card {c : ι → F // ∑ i, c i * d i = b} * Nat.card F = Nat.card (ι → F) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  have hi : d i ≠ 0 := hi
  let f : (ι → F) →+ F :=
    { toFun := fun c => ∑ i, c i * d i
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul, sum_add_distrib] }
  refine card_fiber f (fun y => ⟨Pi.single i (y / d i), ?_⟩) b
  simp [f, Pi.single_apply, hi]

/-- Merging with the first coefficient fixed to 1: error at most 1/|F|. -/
theorem merge_affine {F ι : Type*} [Field F] [Fintype ι] (d0 : F) (d : ι → F)
    (hd : d0 ≠ 0 ∨ d ≠ 0) :
    Nat.card {c : ι → F // d0 + ∑ i, c i * d i = 0} * Nat.card F ≤ Nat.card (ι → F) := by
  by_cases h : d = 0
  · have h0 : d0 ≠ 0 := hd.resolve_right (not_not.mpr h)
    subst h
    simp [h0]
  · rw [← merge d h (-d0)]
    apply le_of_eq
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by
      rw [add_comm, add_eq_zero_iff_eq_neg])

/-- Changing field: a uniform K-linear map V → V' kills a nonzero difference with
probability exactly 1/|V'| (K = GF(2), V = F, V' = F'). -/
theorem rerandomise {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (x y : V) (hxy : x ≠ y) :
    Nat.card {φ : V →ₗ[K] V' // φ x = φ y} * Nat.card V' = Nat.card (V →ₗ[K] V') := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hd
  let f : (V →ₗ[K] V') →+ V' :=
    { toFun := fun φ => φ (x - y)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [← card_fiber f (fun z => ⟨g.smulRight z, by
    show g (x - y) • z = z
    rw [hg, one_smul]⟩) 0]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun φ => by simp [f, sub_eq_zero])

/-- The re-randomised claim is again a linear claim on the same K-valued witness. -/
theorem rerandomise_claim {K V V' ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [Fintype ι] (φ : V →ₗ[K] V') (A : ι → V) (w : ι → K) :
    φ (∑ x, w x • A x) = ∑ x, w x • φ (A x) := by simp

theorem card_agree {F : Type*} [Field F] [Fintype F] (P Q : F[X]) (h : P ≠ Q) (d : ℕ)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (univ.filter fun r => P.eval r = Q.eval r).card ≤ d := by
  have h0 : P - Q ≠ 0 := sub_ne_zero.mpr h
  refine le_trans (card_le_degree_of_subset_roots (p := P - Q) ?_)
    ((natDegree_sub_le _ _).trans (max_le hP hQ))
  intro r hr
  have : P.eval r = Q.eval r := by simpa using hr
  rw [mem_roots h0]; simp [this]

/-! ## Adaptive multi-round games -/

/-- n public-coin rounds; the prover's message depends on all earlier challenges. -/
def run {S M C : Type*} (step : S → M → C → S) : (n : ℕ) → S → (List C → M) → (Fin n → C) → S
  | 0, s, _, _ => s
  | n+1, s, P, ρ => run step n (step s (P []) (ρ 0)) (fun l => P (ρ 0 :: l)) (Fin.tail ρ)

theorem run_sound {S M C : Type*} [Fintype C] (step : S → M → C → S) (ok : S → Prop) (d : ℕ)
    (h : ∀ s m, ¬ ok s → (univ.filter fun c => ok (step s m c)).card ≤ d) :
    ∀ (n : ℕ) (s : S) (P : List C → M), ¬ ok s →
      (univ.filter fun ρ : Fin n → C => ok (run step n s P ρ)).card * Fintype.card C
        ≤ n * d * Fintype.card C ^ n := by
  intro n
  induction n with
  | zero => intro s P hs; simp [run, hs]
  | succ n ih =>
    intro s P hs
    have e : (univ.filter fun ρ : Fin (n+1) → C => ok (run step (n+1) s P ρ)).card
        = ∑ c : C, (univ.filter fun ρ : Fin n → C =>
            ok (run step n (step s (P []) c) (fun l => P (c :: l)) ρ)).card := by
      simp only [card_filter]
      rw [← (Fin.consEquiv fun _ : Fin (n+1) => C).sum_comp, Fintype.sum_prod_type]
      simp [run, Fin.consEquiv]
    rw [e, sum_mul]
    have b : ∀ c : C, (univ.filter fun ρ : Fin n → C =>
            ok (run step n (step s (P []) c) (fun l => P (c :: l)) ρ)).card * Fintype.card C
        ≤ (if ok (step s (P []) c) then 1 else 0) * Fintype.card C ^ (n+1)
          + n * d * Fintype.card C ^ n := by
      intro c
      by_cases hc : ok (step s (P []) c)
      · rw [if_pos hc, one_mul, pow_succ]
        refine le_trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans ?_)) (Nat.le_add_right _ _)
        simp
      · rw [if_neg hc, zero_mul, zero_add]; exact ih _ _ hc
    refine (sum_le_sum fun c _ => b c).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← card_filter, sum_const, card_univ, smul_eq_mul]
    have := Nat.mul_le_mul_right (Fintype.card C ^ (n+1)) (h s (P []) hs)
    calc _ ≤ d * Fintype.card C ^ (n+1) + Fintype.card C * (n * d * Fintype.card C ^ n) :=
          Nat.add_le_add_right this _
      _ = _ := by ring

/-! ## Inner-product halving -/
section InnerProductHalving
variable {F ι : Type*} [Field F] [Fintype ι]

/-- Halving identity. -/
theorem halving_identity (YL YR UL UR : ι → F) (lin r : F) :
    ∑ u, (YL u + r * YR u) * (r * UL u + UR u) + r * lin
      = ∑ u, YL u * UR u + r * (∑ u, YL u * UL u + ∑ u, YR u * UR u + lin)
        + r ^ 2 * ∑ u, YR u * UL u := by
  have : ∀ u, (YL u + r * YR u) * (r * UL u + UR u)
      = YL u * UR u + r * (YL u * UL u) + r * (YR u * UR u) + r ^ 2 * (YR u * UL u) :=
    fun u => by ring
  simp only [this, sum_add_distrib, ← mul_sum]
  ring

/-- A false claim survives for at most two r, whatever cross terms L, R are sent. -/
theorem halving_sound [Fintype F] (YL YR UL UR : ι → F) (lin v L R : F)
    (hv : ∑ u, YL u * UL u + ∑ u, YR u * UR u + lin ≠ v) :
    (univ.filter fun r => ∑ u, (YL u + r * YR u) * (r * UL u + UR u) + r * lin
      = L + r * v + r ^ 2 * R).card ≤ 2 := by
  simp only [halving_identity]
  generalize ∑ u, YL u * UL u + ∑ u, YR u * UR u + lin = v' at hv
  generalize ∑ u, YL u * UR u = L'
  generalize ∑ u, YR u * UL u = R'
  have := card_agree (C L' + X * C v' + X ^ 2 * C R') (C L + X * C v + X ^ 2 * C R)
    (fun h => hv (by simpa [coeff_C, coeff_X_pow] using congrArg (coeff · 1) h)) 2
    (by compute_degree) (by compute_degree)
  simpa only [eval_add, eval_mul, eval_C, eval_X, eval_pow] using this

/-- Arity A = a+1: Y' = ∑ r^j Y_j, U' = ∑ r^(a-j) U_j, lin' = r^a lin. -/
noncomputable def Gpoly (a : ℕ) (Y U : ℕ → ι → F) (lin : F) : F[X] :=
  ∑ j ∈ range (a+1), ∑ l ∈ range (a+1), monomial (j + (a - l)) (∑ u, Y j u * U l u)
    + monomial a lin

theorem Gpoly_eval (a : ℕ) (Y U : ℕ → ι → F) (lin r : F) :
    (Gpoly a Y U lin).eval r = ∑ u, (∑ j ∈ range (a+1), r ^ j * Y j u)
      * (∑ l ∈ range (a+1), r ^ (a - l) * U l u) + r ^ a * lin := by
  simp only [Gpoly, eval_add, eval_finset_sum, eval_monomial, sum_mul_sum]
  rw [mul_comm lin]
  congr 1
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun u _ => by ring

theorem Gpoly_natDegree (a : ℕ) (Y U : ℕ → ι → F) (lin : F) :
    (Gpoly a Y U lin).natDegree ≤ 2 * a := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_sum_le_of_forall_le _ _
    fun l _ => (natDegree_monomial_le _).trans ?_
  have := mem_range.mp hj
  omega

/-- The middle coefficient is the old claim (completeness: 2a other coefficients are sent). -/
theorem Gpoly_coeff (a : ℕ) (Y U : ℕ → ι → F) (lin : F) :
    (Gpoly a Y U lin).coeff a = ∑ j ∈ range (a+1), ∑ u, Y j u * U j u + lin := by
  simp only [Gpoly, coeff_add, finset_sum_coeff, coeff_monomial, if_true]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [sum_eq_single j, if_pos (by omega)]
  · intro l hl hlj
    have := mem_range.mp hl
    rw [if_neg (by omega)]
  · intro h; exact absurd hj h

/-- Arity A = a+1: at most 2(A-1) bad r, for any sent Q of degree ≤ 2a with middle coefficient v. -/
theorem halving_sound_arity [Fintype F] (a : ℕ) (Y U : ℕ → ι → F) (lin v : F) (Q : F[X])
    (hQ : Q.natDegree ≤ 2 * a) (hQv : Q.coeff a = v)
    (hv : ∑ j ∈ range (a+1), ∑ u, Y j u * U j u + lin ≠ v) :
    (univ.filter fun r => ∑ u, (∑ j ∈ range (a+1), r ^ j * Y j u)
      * (∑ l ∈ range (a+1), r ^ (a - l) * U l u) + r ^ a * lin = Q.eval r).card ≤ 2 * a := by
  simp only [← Gpoly_eval]
  exact card_agree _ _ (fun h => hv (by rw [← Gpoly_coeff, h, hQv])) _ (Gpoly_natDegree ..) hQ

/-- End of the layer: the prover sends Ys (claimed Y); the claims Y_u = Ys_u and
∑ Ys_u U_u + lin = v are merged (coefficient 1 on the last one): error ≤ 1/|F|. -/
theorem halving_final_merge (Y U Ys : ι → F) (lin v : F) (hv : ∑ u, Y u * U u + lin ≠ v) :
    Nat.card {c : ι → F // (∑ u, Ys u * U u + lin) + ∑ u, c u * Y u = v + ∑ u, c u * Ys u}
      * Nat.card F ≤ Nat.card (ι → F) := by
  refine le_trans (le_of_eq ?_) (merge_affine (∑ u, Ys u * U u + lin - v) (Y - Ys) ?_)
  · congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    constructor <;> intro h <;> linear_combination h
  · by_cases h : Y = Ys
    · left; subst h; exact sub_ne_zero.mpr hv
    · right; exact sub_ne_zero.mpr h
end InnerProductHalving

/-! ## Zero-padded halving -/

/-- Upper half of a vector of length T, padded by zero; h = ceil(T/2). -/
def up {F : Type*} [Zero F] (T : ℕ) (z : ℕ → F) (t : ℕ) : F :=
  if t + (T+1)/2 < T then z (t + (T+1)/2) else 0

theorem sum_up {F : Type*} [AddCommMonoid F] (T : ℕ) (f : ℕ → F) :
    ∑ t ∈ range ((T+1)/2), up T f t = ∑ t ∈ Ico ((T+1)/2) T, f t := by
  rw [sum_Ico_eq_sum_range]
  symm
  refine (sum_congr rfl fun t ht => ?_).trans
    (sum_subset (f := up T f) (range_subset_range.mpr (by omega)) fun t _ ht => ?_)
  · have := mem_range.mp ht
    rw [up, if_pos (by omega), add_comm]
  · rw [mem_range] at ht
    rw [up, if_neg (by omega)]

theorem sum_split {F : Type*} [AddCommMonoid F] (T : ℕ) (f : ℕ → F) :
    ∑ t ∈ range T, f t = ∑ t ∈ range ((T+1)/2), f t + ∑ t ∈ range ((T+1)/2), up T f t := by
  rw [sum_up, sum_range_add_sum_Ico _ (by omega)]

/-! ## Inner-product halving, many rounds -/
structure GState (F : Type*) where
  n : ℕ
  Y : ℕ → F
  U : ℕ → F
  lin : F
  v : F

def GState.ok {F : Type*} [Field F] (s : GState F) : Prop :=
  ∑ u ∈ range s.n, s.Y u * s.U u + s.lin = s.v

def Gstep {F : Type*} [Field F] (s : GState F) (m : F × F) (r : F) : GState F :=
  ⟨(s.n+1)/2, fun u => s.Y u + r * up s.n s.Y u, fun u => r * s.U u + up s.n s.U u,
    r * s.lin, m.1 + r * s.v + r ^ 2 * m.2⟩

theorem Gstep_sound {F : Type*} [Field F] [Fintype F] (s : GState F) (m : F × F) (hs : ¬ s.ok) :
    (univ.filter fun r => (Gstep s m r).ok).card ≤ 2 := by
  have := halving_sound (ι := Fin ((s.n+1)/2)) (fun u => s.Y u) (fun u => up s.n s.Y u)
    (fun u => s.U u) (fun u => up s.n s.U u) s.lin s.v m.1 m.2 (by
      intro h
      apply hs
      rw [GState.ok, sum_split, sum_range, sum_range, ← h]
      congr 2
      refine sum_congr rfl fun u _ => ?_
      unfold up
      split_ifs <;> simp)
  refine le_trans (le_of_eq ?_) this
  congr 1
  ext r
  simp only [mem_filter, GState.ok, Gstep, sum_range]

/-- m halvings against an adaptive prover: error ≤ 2m/|F|. -/
theorem halving_rounds {F : Type*} [Field F] [Fintype F] (m : ℕ) (s : GState F) (P : List F → F × F)
    (hs : ¬ s.ok) :
    (univ.filter fun ρ : Fin m → F => (run Gstep m s P ρ).ok).card * Fintype.card F
      ≤ m * 2 * Fintype.card F ^ m :=
  run_sound Gstep GState.ok 2 Gstep_sound m s P hs

/-! ## Halving along any automorphism σ -/
section AutomorphismHalving
variable {K F : Type*} [Field K] [Field F] [Algebra K F] (σ : F ≃ₐ[K] F)

theorem symm_pow_add (a b : ℕ) (x : F) : (σ ^ b).symm ((σ ^ (a + b)) x) = (σ ^ a) x := by
  rw [add_comm, pow_add, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply]

/-- Halving identity for any T: ∑_{t<h} σ^t(z'_t) = lo + ρ σ^{-h}(hi). -/
theorem auto_halving_identity (T : ℕ) (z : ℕ → F) (ρ : F) :
    ∑ t ∈ range ((T+1)/2), (σ ^ t) (z t + (σ ^ t).symm ρ * up T z t)
      = ∑ t ∈ range ((T+1)/2), (σ ^ t) (z t)
        + ρ * (σ ^ ((T+1)/2)).symm (∑ t ∈ Ico ((T+1)/2) T, (σ ^ t) (z t)) := by
  rw [← sum_up T fun t => (σ ^ t) (z t), map_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [map_add, map_mul, AlgEquiv.apply_symm_apply]
  unfold up
  split_ifs
  · rw [symm_pow_add]
  · simp

structure FState (F : Type*) where
  T : ℕ
  z : ℕ → F
  v : F

/-- The claim ∑_{t<T} σ^t(z_t) = v. -/
def FState.ok (s : FState F) : Prop := ∑ t ∈ range s.T, (σ ^ t) (s.z t) = s.v

/-- Prover sends e, verifier sends ρ. -/
def Fstep (s : FState F) (e ρ : F) : FState F :=
  ⟨(s.T+1)/2, fun t => s.z t + (σ ^ t).symm ρ * up s.T s.z t,
    (s.v - e) + ρ * (σ ^ ((s.T+1)/2)).symm e⟩

theorem Fstep_complete (s : FState F) (ρ : F) (hs : s.ok σ) :
    (Fstep σ s (∑ t ∈ Ico ((s.T+1)/2) s.T, (σ ^ t) (s.z t)) ρ).ok σ := by
  simp only [FState.ok, Fstep] at hs ⊢
  rw [auto_halving_identity, ← hs, ← sum_range_add_sum_Ico _ (show (s.T+1)/2 ≤ s.T by omega)]
  ring

/-- A false claim survives for at most one ρ (any field). -/
theorem Fstep_unique (s : FState F) (e : F) (hs : ¬ s.ok σ) (ρ ρ' : F)
    (h : (Fstep σ s e ρ).ok σ) (h' : (Fstep σ s e ρ').ok σ) : ρ = ρ' := by
  simp only [FState.ok, Fstep, auto_halving_identity] at h h'
  by_contra hne
  apply hs
  rw [FState.ok, ← sum_range_add_sum_Ico _ (show (s.T+1)/2 ≤ s.T by omega)]
  have h1 : (σ ^ ((s.T+1)/2)).symm (∑ t ∈ Ico ((s.T+1)/2) s.T, (σ ^ t) (s.z t))
      = (σ ^ ((s.T+1)/2)).symm e :=
    mul_left_cancel₀ (sub_ne_zero.mpr hne) (by linear_combination h - h')
  rw [h1] at h
  rw [(σ ^ ((s.T+1)/2)).symm.injective h1]
  linear_combination h

theorem Fstep_sound [Fintype F] (s : FState F) (e : F) (hs : ¬ s.ok σ) :
    (univ.filter fun ρ => (Fstep σ s e ρ).ok σ).card ≤ 1 :=
  card_le_one.mpr fun a ha b hb =>
    Fstep_unique σ s e hs a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

/-- m halvings against an adaptive prover: error ≤ m/|F|. -/
theorem auto_halving_rounds [Fintype F] (m : ℕ) (s : FState F) (P : List F → F) (hs : ¬ s.ok σ) :
    (univ.filter fun ρ : Fin m → F => (run (Fstep σ) m s P ρ).ok σ).card * Fintype.card F
      ≤ m * Fintype.card F ^ m := by
  simpa using run_sound (Fstep σ) (FState.ok σ) 1 (Fstep_sound σ) m s P hs

/-- An honest prover exists for every true claim. -/
theorem auto_halving_complete : ∀ (m : ℕ) (s : FState F), s.ok σ →
    ∃ P : List F → F, ∀ ρ : Fin m → F, (run (Fstep σ) m s P ρ).ok σ := by
  intro m
  induction m with
  | zero => exact fun s hs => ⟨fun _ => 0, fun _ => hs⟩
  | succ m ih =>
    intro s hs
    choose Q hQ using fun ρ => ih _ (Fstep_complete σ s ρ hs)
    exact ⟨fun l => match l with
      | [] => ∑ t ∈ Ico ((s.T+1)/2) s.T, (σ ^ t) (s.z t)
      | c :: l => Q c l, fun ρ => hQ (ρ 0) (Fin.tail ρ)⟩

/-- The public coefficients c_t: products of conjugates of the challenges. -/
def coef : (m : ℕ) → ℕ → (Fin m → F) → ℕ → F
  | 0, _, _, _ => 1
  | m+1, T, ρ, t => if t < (T+1)/2 then coef m ((T+1)/2) (Fin.tail ρ) t
      else coef m ((T+1)/2) (Fin.tail ρ) (t - (T+1)/2) * (σ ^ (t - (T+1)/2)).symm (ρ 0)

theorem coef_zero : ∀ (m T : ℕ) (ρ : Fin m → F), 1 ≤ T → coef σ m T ρ 0 = 1
  | 0, _, _, _ => rfl
  | m+1, T, ρ, h => by rw [coef, if_pos (by omega), coef_zero m _ _ (by omega)]

/-- The verifier's running value: a function of T, v, the messages and the challenges only. -/
def vOut (m T : ℕ) (v : F) (P : List F → F) (ρ : Fin m → F) : F :=
  (run (Fstep σ) m ⟨T, 0, v⟩ P ρ).v

theorem run_v : ∀ (m T : ℕ) (z z' : ℕ → F) (v : F) (P : List F → F) (ρ : Fin m → F),
    (run (Fstep σ) m ⟨T, z, v⟩ P ρ).v = (run (Fstep σ) m ⟨T, z', v⟩ P ρ).v
  | 0, _, _, _, _, _, _ => rfl
  | m+1, _, _, _, _, _, _ => run_v m _ _ _ _ _ _

theorem run_final : ∀ (m : ℕ) (s : FState F) (P : List F → F) (ρ : Fin m → F),
    1 ≤ s.T → s.T ≤ 2 ^ m → (run (Fstep σ) m s P ρ).T = 1 ∧
      (run (Fstep σ) m s P ρ).z 0 = ∑ t ∈ range s.T, coef σ m s.T ρ t * s.z t := by
  intro m
  induction m with
  | zero =>
    intro s P ρ h1 h2
    have : s.T = 1 := by simp at h2; omega
    simp [run, coef, this]
  | succ m ih =>
    intro s P ρ h1 h2
    rw [pow_succ] at h2
    obtain ⟨a, b⟩ := ih (Fstep σ s (P []) (ρ 0)) (fun l => P (ρ 0 :: l)) (Fin.tail ρ)
      (by simp only [Fstep]; omega) (by simp only [Fstep]; omega)
    refine ⟨a, b.trans ?_⟩
    rw [sum_split s.T, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ht : t < (s.T+1)/2 := mem_range.mp ht
    simp only [Fstep, coef, up, if_pos ht]
    by_cases h : t + (s.T+1)/2 < s.T
    · rw [if_pos h, if_pos h, if_neg (by omega), Nat.add_sub_cancel]; ring
    · rw [if_neg h, if_neg h]; ring

/-- After m ≥ log2 T rounds the claim is F-linear in z with public coefficients. -/
theorem run_ok_iff (m T : ℕ) (z : ℕ → F) (v : F) (P : List F → F) (ρ : Fin m → F)
    (h1 : 1 ≤ T) (h2 : T ≤ 2 ^ m) :
    (run (Fstep σ) m ⟨T, z, v⟩ P ρ).ok σ ↔
      ∑ t ∈ range T, coef σ m T ρ t * z t = vOut σ m T v P ρ := by
  obtain ⟨a, b⟩ := run_final σ m ⟨T, z, v⟩ P ρ h1 h2
  rw [FState.ok, a, vOut, run_v σ m T 0 z, sum_range_one, pow_zero, AlgEquiv.one_apply, b]

/-- Arity a, blocks of length h: fold identity. -/
theorem auto_halving_identity_arity (a h : ℕ) (z ρ : ℕ → F) :
    ∑ t ∈ range h, (σ ^ t) (∑ j ∈ range a, (σ ^ t).symm (ρ j) * z (t + j * h))
      = ∑ j ∈ range a, ρ j * (σ ^ (j * h)).symm
          (∑ t ∈ range h, (σ ^ (t + j * h)) (z (t + j * h))) := by
  simp only [map_sum, map_mul, AlgEquiv.apply_symm_apply, symm_pow_add, mul_sum]
  exact sum_comm

theorem sum_blocks (a h : ℕ) (f : ℕ → F) :
    ∑ t ∈ range (a * h), f t = ∑ j ∈ range a, ∑ t ∈ range h, f (t + j * h) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp only [add_comm]

/-- Arity A = a+1, block values e_0..e_a summing to v (so a elements are sent), challenges
the powers of one ρ: at most a = A-1 bad ρ. -/
theorem auto_halving_sound_pow [Fintype F] (a h : ℕ) (z e : ℕ → F) (v : F)
    (he : ∑ j ∈ range (a+1), e j = v)
    (hv : ∑ t ∈ range ((a+1) * h), (σ ^ t) (z t) ≠ v) :
    (univ.filter fun ρ : F =>
      ∑ t ∈ range h, (σ ^ t) (∑ j ∈ range (a+1), (σ ^ t).symm (ρ ^ j) * z (t + j * h))
        = ∑ j ∈ range (a+1), ρ ^ j * (σ ^ (j * h)).symm (e j)).card ≤ a := by
  simp only [auto_halving_identity_arity σ (a+1) h z (fun j => _ ^ j)]
  rw [sum_blocks] at hv
  obtain ⟨B, hB⟩ : ∃ B : ℕ → F, ∀ j, ∑ t ∈ range h, (σ ^ (t + j * h)) (z (t + j * h)) = B j :=
    ⟨_, fun _ => rfl⟩
  simp only [hB] at hv ⊢
  have hd : ∀ c : ℕ → F, (∑ j ∈ range (a+1), monomial j (c j)).natDegree ≤ a := fun c =>
    natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have := card_agree _ _ (fun hh => hv (by
    rw [← he]
    refine sum_congr rfl fun j hj => (σ ^ (j * h)).symm.injective ?_
    have := congrArg (coeff · j) hh
    simpa only [finset_sum_coeff, coeff_monomial, sum_ite_eq', if_pos hj] using this)) a
    (hd fun j => (σ ^ (j * h)).symm (B j)) (hd fun j => (σ ^ (j * h)).symm (e j))
  simpa only [eval_finset_sum, eval_monomial, mul_comm] using this

/-- Same with independent challenges ρ_1..ρ_a (ρ_0 = 1), on block values B_j (true) and
e_j (claimed): error ≤ 1/|F|. Combine with auto_halving_identity_arity and sum_blocks. -/
theorem auto_halving_sound_indep (a h : ℕ) (B e : ℕ → F)
    (hv : ∑ j ∈ range (a+1), B j ≠ ∑ j ∈ range (a+1), e j) :
    Nat.card {ρ : Fin a → F // B 0 + ∑ j, ρ j * (σ ^ ((j+1) * h : ℕ)).symm (B (j+1))
        = e 0 + ∑ j, ρ j * (σ ^ ((j+1) * h : ℕ)).symm (e (j+1))} * Nat.card F
      ≤ Nat.card (Fin a → F) := by
  refine le_trans (le_of_eq ?_) (merge_affine (B 0 - e 0)
    (fun j : Fin a => (σ ^ ((j+1) * h : ℕ)).symm (B (j+1) - e (j+1))) ?_)
  · congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    simp only [map_sub, mul_sub, sum_sub_distrib]
    constructor <;> intro h <;> linear_combination h
  · by_contra hc
    rw [not_or, not_not, not_not] at hc
    apply hv
    rw [sum_range_succ', sum_range_succ', sub_eq_zero.mp hc.1]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have := congrFun hc.2 ⟨j, mem_range.mp hj⟩
    simpa [sub_eq_zero] using this
end AutomorphismHalving

/-! ## Frobenius halving: the reduction over finite fields K ⊆ F (for example K = GF(2)) -/
section FiniteFieldFrobenius
variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]
variable {I N W : Type*} [Fintype I] [Fintype N] [Fintype W]

/-- σ(x) = x^|K|. -/
noncomputable abbrev frob (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] : F ≃ₐ[K] F := FiniteField.frobeniusAlgEquivOfAlgebraic K F

theorem frob_pow (t : ℕ) (x : F) : (frob K F ^ t) x = x ^ (Fintype.card K ^ t) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, pow_iterate]

/-- y_i = ∑_{t<s} (b*_i Y)^(|K|^t) for Y = ∑ y_i b_i. -/
theorem trace_expand (b : Module.Basis I K F) (y : I → K) (i : I) :
    algebraMap K F (y i) = ∑ t ∈ range (Module.finrank K F),
      (b.traceDual i * ∑ j, y j • b j) ^ (Fintype.card K ^ t) := by
  rw [← Nat.card_eq_fintype_card, ← FiniteField.algebraMap_trace_eq_sum_pow]
  congr 1
  simp [mul_sum, Module.Basis.trace_traceDual_mul]

/-- ⟨A, w⟩ for w over K. -/
def ip (A : W → F) (w : W → K) : F := ∑ x, w x • A x

/-- z_t = ∑_u Y_u ∑_i b*_i ⟨σ^{-t} A_{u,i}, w⟩ (+ ⟨A', w⟩ at t = 0). -/
noncomputable def zz (b : Module.Basis I K F) (y : N → I → K) (A : N → I → W → F) (A' : W → F)
    (w : W → K) (t : ℕ) : F :=
  ∑ u, (∑ j, y u j • b j) * ∑ i, b.traceDual i * ip (fun x => (frob K F ^ t).symm (A u i x)) w
    + if t = 0 then ip A' w else 0

theorem claim_eq (b : Module.Basis I K F) (y : N → I → K) (A : N → I → W → F) (A' : W → F)
    (w : W → K) :
    ∑ t ∈ range (Module.finrank K F), (frob K F ^ t) (zz b y A A' w t)
      = ∑ u, ∑ i, y u i • ip (A u i) w + ip A' w := by
  have hip : ∀ t u i, (frob K F ^ t) (ip (fun x => (frob K F ^ t).symm (A u i x)) w)
      = ip (A u i) w := fun t u i => by
    simp only [ip, map_sum, map_smul, AlgEquiv.apply_symm_apply]
  simp only [zz, map_add, sum_add_distrib]
  congr 1
  · have : ∀ t, (frob K F ^ t) (∑ u, (∑ j, y u j • b j) * ∑ i, b.traceDual i *
          ip (fun x => (frob K F ^ t).symm (A u i x)) w)
        = ∑ u, ∑ i, (b.traceDual i * ∑ j, y u j • b j) ^ (Fintype.card K ^ t) * ip (A u i) w := by
      intro t
      rw [map_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, map_mul, hip, frob_pow, mul_comm (b.traceDual i)]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, ← trace_expand, Algebra.smul_def]
  · rw [sum_eq_single 0]
    · simp
    · intro t _ ht; rw [if_neg ht, map_zero]
    · intro h; exact absurd (mem_range.mpr Module.finrank_pos) h

/-- φ = ∑_t c_t σ^{-t}, a public K-linear map. -/
noncomputable def phi (K : Type*) [Field K] [Fintype K] [Algebra K F] (m : ℕ) (ρ : Fin m → F) :
    F →ₗ[K] F :=
  ∑ t ∈ range (Module.finrank K F),
    coef (frob K F) m (Module.finrank K F) ρ t • (frob K F ^ t).symm.toLinearMap

/-- The output claim ∑_u Y_u ⟨B_u, w⟩ + ⟨A', w⟩ = v', B_u = ∑_i b*_i φ(A_{u,i}). -/
def OutClaim (b : Module.Basis I K F) (y : N → I → K) (A : N → I → W → F) (A' : W → F)
    (w : W → K) (v : F) (m : ℕ) (P : List F → F) (ρ : Fin m → F) : Prop :=
  ∑ u, (∑ j, y u j • b j) * ip (fun x => ∑ i, b.traceDual i * phi K m ρ (A u i x)) w + ip A' w
    = vOut (frob K F) m (Module.finrank K F) v P ρ

theorem outClaim_iff (b : Module.Basis I K F) (y : N → I → K) (A : N → I → W → F) (A' : W → F)
    (w : W → K) (v : F) (m : ℕ) (hm : Module.finrank K F ≤ 2 ^ m) (P : List F → F)
    (ρ : Fin m → F) :
    OutClaim b y A A' w v m P ρ ↔
      (run (Fstep (frob K F)) m ⟨Module.finrank K F, zz b y A A' w, v⟩ P ρ).ok (frob K F) := by
  rw [run_ok_iff _ _ _ _ _ _ _ Module.finrank_pos hm, OutClaim]
  apply Eq.congr_left
  simp only [zz, mul_add, sum_add_distrib]
  congr 1
  · simp only [phi, LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
      smul_eq_mul, ip]
    generalize coef (frob K F) m (Module.finrank K F) ρ = c
    simp only [mul_sum _ _ (c _)]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    generalize ∑ j, y u j • b j = Y
    simp only [mul_sum, smul_sum, Algebra.smul_def]
    rw [sum_comm, sum_comm (s := range _)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by ring
  · rw [sum_eq_single 0]
    · rw [coef_zero _ _ _ _ Module.finrank_pos]; simp
    · intro t _ ht; rw [if_neg ht, mul_zero]
    · intro h; exact absurd (mem_range.mpr Module.finrank_pos) h

/-- Frobenius halving, soundness: m ≥ log2 s rounds, one element each, adaptive prover, error ≤ m/|F|. -/
theorem frobenius_halving_sound (b : Module.Basis I K F) (y : N → I → K) (A : N → I → W → F) (A' : W → F)
    (w : W → K) (v : F) (m : ℕ) (hm : Module.finrank K F ≤ 2 ^ m) (P : List F → F)
    (hv : ∑ u, ∑ i, y u i • ip (A u i) w + ip A' w ≠ v) :
    (univ.filter fun ρ : Fin m → F => OutClaim b y A A' w v m P ρ).card * Fintype.card F
      ≤ m * Fintype.card F ^ m := by
  have := auto_halving_rounds (frob K F) m ⟨Module.finrank K F, zz b y A A' w, v⟩ P (by
    rw [FState.ok, claim_eq]; exact hv)
  refine le_trans (le_of_eq ?_) this
  congr 2
  ext ρ
  simp only [mem_filter, outClaim_iff b y A A' w v m hm]

/-- Frobenius halving, completeness. -/
theorem frobenius_halving_complete (b : Module.Basis I K F) (y : N → I → K) (A : N → I → W → F)
    (A' : W → F) (w : W → K) (v : F) (m : ℕ) (hm : Module.finrank K F ≤ 2 ^ m)
    (hv : ∑ u, ∑ i, y u i • ip (A u i) w + ip A' w = v) :
    ∃ P : List F → F, ∀ ρ : Fin m → F, OutClaim b y A A' w v m P ρ := by
  obtain ⟨P, hP⟩ := auto_halving_complete (frob K F) m ⟨Module.finrank K F, zz b y A A' w, v⟩ (by
    rw [FState.ok, claim_eq]; exact hv)
  exact ⟨P, fun ρ => (outClaim_iff b y A A' w v m hm P ρ).mpr (hP ρ)⟩

/-- Characteristic 2: σ^t(x) = x^(2^t). -/
theorem frob_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] (t : ℕ) (x : F) :
    (frob (ZMod 2) F ^ t) x = x ^ (2 ^ t) := by
  rw [frob_pow, ZMod.card]
end FiniteFieldFrobenius

end LayeredSumcheck.FrobeniusHalving
#print axioms LayeredSumcheck.FrobeniusHalving.merge
#print axioms LayeredSumcheck.FrobeniusHalving.merge_affine
#print axioms LayeredSumcheck.FrobeniusHalving.rerandomise
#print axioms LayeredSumcheck.FrobeniusHalving.halving_identity
#print axioms LayeredSumcheck.FrobeniusHalving.halving_sound
#print axioms LayeredSumcheck.FrobeniusHalving.halving_sound_arity
#print axioms LayeredSumcheck.FrobeniusHalving.halving_final_merge
#print axioms LayeredSumcheck.FrobeniusHalving.halving_rounds
#print axioms LayeredSumcheck.FrobeniusHalving.auto_halving_identity
#print axioms LayeredSumcheck.FrobeniusHalving.Fstep_sound
#print axioms LayeredSumcheck.FrobeniusHalving.auto_halving_rounds
#print axioms LayeredSumcheck.FrobeniusHalving.auto_halving_sound_pow
#print axioms LayeredSumcheck.FrobeniusHalving.auto_halving_sound_indep
#print axioms LayeredSumcheck.FrobeniusHalving.trace_expand
#print axioms LayeredSumcheck.FrobeniusHalving.claim_eq
#print axioms LayeredSumcheck.FrobeniusHalving.frobenius_halving_sound
#print axioms LayeredSumcheck.FrobeniusHalving.frobenius_halving_complete
#print axioms LayeredSumcheck.FrobeniusHalving.frob_two
