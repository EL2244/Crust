import Mathlib
import ColumnDensity
/-! The part of Lemma B9 that replaces Lemma B3, for the four lifts of Section B.5. -/
open Finset Polynomial Classical
namespace Eisenstein
/-- Λ₃ = Z[ϖ] with ϖ² = -1 - ϖ, and its residue field F₄ modulo 2 -/
abbrev Λ := QuadraticAlgebra ℤ (-1) (-1)
abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩
def ϖ : Λ := ⟨0, 1⟩
def lam : Λ := 1 - ϖ
noncomputable def emb : Λ →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨⟨-1 / 2, √3 / 2⟩, by
  apply Complex.ext <;> simp <;> nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)]⟩
/-- the complex absolute value -/
noncomputable def nrm (x : Λ) : ℝ := ‖emb x‖
lemma nrm_sq (x : Λ) : nrm x ^ 2 = (x.re ^ 2 - x.re * x.im + x.im ^ 2 : ℤ) := by
  rw [nrm, Complex.sq_norm, Complex.normSq_apply]
  simp [emb, QuadraticAlgebra.lift]
  nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
lemma nrm_le (x : Λ) (n : ℕ) (h : x.re ^ 2 - x.re * x.im + x.im ^ 2 ≤ n) : nrm x ≤ √n :=
  Real.le_sqrt_of_sq_le (by rw [nrm_sq]; exact_mod_cast h)
def red : Λ →+* F4 where
  toFun x := ⟨x.re, x.im⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [CharTwo.neg_eq]
/-- The lifts of 0 are 0, 2, 2ϖ, 2ϖ², and those of ϖ^i are ϖ^i times ±1, ±√-3. -/
def lifts (c : ZMod 2 × ZMod 2) (t : Fin 4) : Λ :=
  if c = 0 then ![0, 2, 2 * ϖ, 2 * ϖ ^ 2] t
  else (if c = (1, 0) then 1 else if c = (0, 1) then ϖ else ϖ ^ 2) * ![1, -1, 1 + 2 * ϖ, -1 - 2 * ϖ] t
def half (c : ZMod 2 × ZMod 2) (t : Fin 4) : Λ := ⟨(lifts c t - lifts c 0).re / 2, (lifts c t - lifts c 0).im / 2⟩
lemma facts : ∀ c t, lifts c t = lifts c 0 + 2 * half c t ∧ red (lifts c t) = ⟨c.1, c.2⟩ ∧
    (lifts c t).re ^ 2 - (lifts c t).re * (lifts c t).im + (lifts c t).im ^ 2 ≤ (4 : ℕ) ∧
    ∀ t', t ≠ t' → ∃ a b : Fin 5, (⟨a - 2, b - 2⟩ : Λ) * (half c t - half c t') = lam ∧
      ((a : ℤ) - 2) ^ 2 - (a - 2) * (b - 2) + (b - 2) ^ 2 ≤ (3 : ℕ) := by decide +kernel

variable {F I J G : Type} [Field F] [Fintype F] [Algebra F4 F] [Fintype I] [Fintype J] [Fintype G]
  (b : Module.Basis I F4 F) (al : J → F)
abbrev Chal (F I J : Type) := F × (I → J → Fin 4)
noncomputable def co (x : F) (a : I) (j : J) : ZMod 2 × ZMod 2 :=
  let c := b.repr ((Lagrange.basis univ al j).eval x / (Lagrange.nodal univ al).eval x) a; (c.re, c.im)
variable (q : ℤ) (Ω : ℝ) (φm : G → I → Λ) (φ : G → J → Λ)
def Reads (ω : Chal F I J) (v : G → I → Λ) : Prop :=
  ∀ p a, nrm (v p a) ≤ Ω ∧ (q : Λ) ∣ v p a - (φm p a + ∑ j, lifts (co b al ω.1 a j) (ω.2 a j) * φ p j)
def Passes (ω : Chal F I J) : Prop := (Lagrange.nodal univ al).eval ω.1 ≠ 0 ∧ ∃ v, Reads b al q Ω φm φ ω v
/-- y is a shortest representative of x modulo q -/
def Shortest (y x : Λ) : Prop := (q : Λ) ∣ y - x ∧ ∀ z, (q : Λ) ∣ z - x → nrm y ≤ nrm z
/-- reduction modulo 2, into F -/
noncomputable def bar (F : Type) [Field F] [Algebra F4 F] : Λ →+* F := (algebraMap F4 F).comp red

omit [Fintype F] [Fintype G] in
/-- Small phases pass wherever Z(x) is not zero. -/
theorem passes_of_small (h : ∀ p a, nrm (φm p a) + ∑ j, 2 * nrm (φ p j) ≤ Ω) (ω : Chal F I J)
    (hz : (Lagrange.nodal univ al).eval ω.1 ≠ 0) : Passes b al q Ω φm φ ω := by
  refine ⟨hz, fun p a => φm p a + ∑ j, lifts (co b al ω.1 a j) (ω.2 a j) * φ p j, fun p a => ⟨le_trans ?_ (h p a), by simp⟩⟩
  rw [nrm, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)))
  rw [map_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((nrm_le _ 4 (facts _ _).2.2.1).trans_eq ?_) (norm_nonneg _)
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Lemma B9, the wire half.** W and Y are the shortest representatives of λ₀ times the phases. -/
theorem wire_half [Nonempty J] (hal : Function.Injective al) (odd : Odd q) (hq : 4 * √3 * Ω * (1 + 2 * Fintype.card J) < q)
    (W : G → J → Λ) (Y : G → I → Λ) (hW : ∀ p j, Shortest q (W p j) (lam * φ p j)) (hY : ∀ p a, Shortest q (Y p a) (lam * φm p a)) :
    (univ.filter (Passes b al q Ω φm φ)).card * 4 ^ Fintype.card I ≤ Fintype.card J * Fintype.card (Chal F I J) ∨
    ∀ ω, (Lagrange.nodal univ al).eval ω.1 ≠ 0 → ∀ v, Reads b al q Ω φm φ ω v → ∀ p,
      bar F lam * ((Lagrange.nodal univ al).eval ω.1 * ∑ a, bar F (v p a) * b a) =
        (∑ j, C (bar F (W p j)) * Lagrange.basis univ al j + Lagrange.nodal univ al * C (∑ a, bar F (Y p a) * b a)).eval ω.1 := by
  have c4 : Fintype.card F = 4 ^ Fintype.card I := by
    haveI : Fintype F4 := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm
    rw [Module.card_fintype b, Fintype.card_congr (QuadraticAlgebra.equivProd (1 : ZMod 2) 1)]; simp
  have t2 : (2 : Λ).re = 2 ∧ (2 : Λ).im = 0 := by decide
  have k0 : 0 < Fintype.card J := Fintype.card_pos
  have nq : ∀ x : Λ, (q : Λ) ∣ x → nrm x < q → x = 0 := by
    rintro _ ⟨y, rfl⟩ h
    by_contra n
    have y0 : 1 ≤ y.re ^ 2 - y.re * y.im + y.im ^ 2 := by
      by_contra c
      have a : y.re ^ 2 = 0 := by nlinarith [sq_nonneg (y.re - 2 * y.im), sq_nonneg y.re]
      have a' : y.im ^ 2 = 0 := by nlinarith [sq_nonneg (2 * y.re - y.im), sq_nonneg y.im]
      exact n (by rw [show y = 0 from QuadraticAlgebra.ext (pow_eq_zero_iff two_ne_zero |>.1 a) (pow_eq_zero_iff two_ne_zero |>.1 a'), mul_zero])
    have : 1 ≤ nrm y := by
      refine (pow_le_pow_iff_left₀ one_pos.le (norm_nonneg _) two_ne_zero).1 ?_
      rw [one_pow]; exact (nrm_sq y).symm ▸ (by exact_mod_cast y0)
    rw [nrm, map_mul, norm_mul, map_intCast, Complex.norm_intCast] at h
    have := le_abs_self (q : ℝ); have := abs_nonneg (q : ℝ)
    unfold nrm at *; nlinarith
  have ns : ∀ x y, nrm (x - y) ≤ nrm x + nrm y := fun x y => by rw [nrm, map_sub]; exact norm_sub_le _ _
  have n2 : ∀ x, nrm (2 * x) = 2 * nrm x := fun x => by simp [nrm, map_ofNat]
  have nl : nrm lam = √3 := by
    rw [nrm, ← Real.sqrt_sq (norm_nonneg (emb lam))]; congr 1; exact (nrm_sq lam).trans (by exact_mod_cast (by decide))
  have s3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have ex : ∀ ω, ∃ v, Passes b al q Ω φm φ ω → Reads b al q Ω φm φ ω v := fun ω => by
    by_cases h : Passes b al q Ω φm φ ω
    exacts [h.2.imp fun _ h _ => h, ⟨0, fun c => absurd c h⟩]
  choose V hV using ex
  let e : (F × Unit) × (I → J → Fin 4) ≃ Chal F I J := (Equiv.prodPUnit F).prodCongr (Equiv.refl _)
  have ce : (univ.filter fun ω => Passes b al q Ω φm φ (e ω)).card = (univ.filter (Passes b al q Ω φm φ)).card := card_equiv e (by simp)
  have hβ : ∀ y : I → Λ, ∑ i, bar F (y i) * b i = 0 → ∀ i, bar F (y i) = 0 := fun y h i => by
    have := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => red (y i)) (by simpa [Algebra.smul_def, bar] using h) i
    simp [bar, this]
  rcases LaneReading.two_lift_trichotomy (S := Unit) nrm (fun _ => norm_nonneg _) ns (fun x y => by simp [nrm]) (by simpa [nrm] using (n2 1).le)
    (q : Λ) q Ω (√3) (2 * Fintype.card J) nq
    (by obtain ⟨r, hr⟩ := odd; exact ⟨1, -r, by rw [hr]; push_cast; ring⟩)
    (fun x h => QuadraticAlgebra.ext (by simpa [t2] using congrArg QuadraticAlgebra.re h) (by simpa [t2] using congrArg QuadraticAlgebra.im h))
    lam (fun x a j => half (co b al x.1 a j))
    (fun x a j t t' h => by obtain ⟨u, w, h1, h2⟩ := (facts _ t).2.2.2 t' h; exact ⟨_, h1, by exact_mod_cast nrm_le ⟨u - 2, w - 2⟩ 3 h2⟩)
    (by positivity) (by rw [nl]; linarith) (fun _ => bar F)
    (by rw [← map_ofNat (algebraMap F4 F), show (2 : F4) = 0 by decide, map_zero])
    (fun x h => by
      have := (map_eq_zero (algebraMap F4 F)).1 (h ())
      obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrArg QuadraticAlgebra.re this)
      obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrArg QuadraticAlgebra.im this)
      exact ⟨⟨u, w⟩, QuadraticAlgebra.ext (by simpa [t2] using hu) (by simpa [t2] using hw)⟩)
    id Function.injective_id (fun a => Lagrange.nodal univ al * C (b a)) (Lagrange.basis univ al) (Fintype.card J)
    (fun a => (natDegree_mul_C_le _ _).trans (by simp))
    (fun j => by rw [Lagrange.natDegree_basis hal.injOn (mem_univ _)]; simp)
    (fun _ y u h => by
      have := LaneReading.indep 1 al hal b (fun a => bar F (y a.1)) (fun j => bar F (u j)) (fun _ => hβ y)
        (by simpa [Fintype.sum_prod_type] using h)
      exact ⟨fun a => this.1 (a, 0), this.2⟩)
    (fun x a j => lifts (co b al x.1 a j) 0) φm φ (fun ω => Passes b al q Ω φm φ (e ω)) (fun ω => V (e ω))
    (fun ω h => by
      simp only [← (facts _ _).1]
      refine ⟨hV _ h, fun a => (sum_le_sum fun j _ => nrm_le _ 4 (facts _ _).2.2.1).trans ?_, fun _ j => ?_⟩
      · rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; simp [mul_comm]
      · have hz : (Lagrange.nodal univ al).eval ω.1.1 ≠ 0 := h.1
        rw [id, ← mul_div_cancel₀ ((Lagrange.basis univ al j).eval ω.1.1) hz, ← b.sum_repr (_ / _), mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [bar, RingHom.comp_apply, (facts _ _).2.1, Algebra.smul_def, eval_mul, eval_C, mul_left_comm]; rfl) with h | h | ⟨W', Y', w, y, h⟩
  · left; rw [ce, Fintype.card_congr e, Fintype.card_fin] at h; nlinarith
  · left; rwa [ce, Fintype.card_congr e, c4] at h
  refine .inr fun ω hz v r p => ?_
  obtain ⟨ω, rfl⟩ := e.surjective ω
  have pa : Passes b al q Ω φm φ (e ω) := ⟨hz, v, r⟩
  have kk : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast k0
  have sm : ∀ {y z x : Λ}, (q : Λ) ∣ y - x → (q : Λ) ∣ z - x → nrm y + nrm z < q → y = z := fun d1 d2 l =>
    sub_eq_zero.1 (nq _ (by simpa using dvd_sub d1 d2) ((ns _ _).trans_lt l))
  have big : 0 ≤ Ω → 4 * √3 * Ω < q := fun h => by nlinarith [mul_nonneg (Real.sqrt_nonneg 3) h]
  have e1 : ∀ a, v p a = V (e ω) p a := fun a => by
    have := (r p a).1; have := (hV _ pa p a).1; have O : 0 ≤ Ω := (norm_nonneg _).trans (r p a).1
    exact sm (r p a).2 (hV _ pa p a).2 (by nlinarith [big O])
  have e2 : ∀ j, W p j = W' p j := fun j => by
    have := (hW p j).2 _ (w p j).1; have a := (w p j).2; rw [n2] at a
    have : 0 ≤ nrm (W' p j) := norm_nonneg _
    have O : 0 ≤ Ω := by by_contra c; nlinarith
    exact sm (hW p j).1 (w p j).1 (by nlinarith [big O])
  have e3 : ∀ a, Y p a = Y' p a := fun a => by
    have := (hY p a).2 _ (y p a).1; have a' := (y p a).2; rw [n2] at a'
    have : 0 ≤ nrm (Y' p a) := norm_nonneg _
    exact sm (hY p a).1 (y p a).1 (by linarith)
  have := h ω pa p ()
  simp only [e1, e2, e3, id, eval_add, eval_finset_sum, eval_mul, eval_C, mul_sum] at this ⊢
  rw [add_comm]
  convert this using 2
  · exact congrArg _ (mul_left_comm _ _ _)
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rfl
end Eisenstein
#print axioms Eisenstein.wire_half
