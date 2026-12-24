import Vrf.Qrom.Witness.Samples
import Quantum.Proof.BaseForm
import Quantum.Witness.Grover
/-! # Product vectors, the reflection and the last test -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum Matrix Finset
open scoped ComplexConjugate
variable {N M K : ℕ} [NeZero M]

def tone (j y : ZMod M) : ℂ := ZMod.stdAddChar (j * y) / (√M : ℝ)
/-- Each input in the state `g`, and each answer in the state with the number `j`. -/
def vec (g : Fin N → ℂ) (j : ZMod M) (z : (slots N M K).Basis) : ℂ := ∏ i, g (z.1 i) * tone j (z.2.1 i)
def flat (N : ℕ) : Fin N → ℂ := fun _ => ((√N : ℝ) : ℂ)⁻¹
theorem wave_eq (j : ZMod M) : wave (N := N) (K := K) j = vec (flat N) j := rfl
theorem sum_pi {A : Type} [Fintype A] (F : Fin K → A → ℂ) : ∑ x : Fin K → A, ∏ i, F i (x i) = ∏ i, ∑ a, F i a := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem tone_dot (j j' : ZMod M) : ∑ y, conj (tone j y) * tone j' y = if j = j' then 1 else 0 := by
  have m : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have s : ((√M : ℝ) : ℂ) * (√M : ℝ) = M := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]; rfl
  have e (y : ZMod M) : conj (tone j y) * tone j' y = ZMod.stdAddChar (y * (j' - j)) / M := by
    rw [tone, tone, map_div₀, Complex.conj_ofReal, div_mul_div_comm, s, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [e, ← sum_div]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  by_cases h : j = j'
  · simp [h, m]
  · simp [h, sub_eq_zero, Ne.symm h]
theorem vec_dot (g g' : Fin N → ℂ) (j j' : ZMod M) :
    star (vec (K := K) g j) ⬝ᵥ vec g' j' = ((star g ⬝ᵥ g') * if j = j' then 1 else 0) ^ K := by
  have e (z : (slots N M K).Basis) : star (vec g j) z * vec g' j' z =
      (∏ i, conj (g (z.1 i)) * g' (z.1 i)) * ∏ i, conj (tone j (z.2.1 i)) * tone j' (z.2.1 i) := by
    simp only [Pi.star_apply, vec, RCLike.star_def, map_prod, map_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  simp only [dotProduct, e, Fintype.sum_prod_type, univ_unique, sum_singleton, ← mul_sum, ← sum_mul]
  rw [sum_pi fun _ x => conj (g x) * g' x, sum_pi fun _ y => conj (tone j y) * tone j' y, tone_dot, mul_pow]
  simp
theorem flat_dot (g : Fin N → ℂ) : star (flat N) ⬝ᵥ g = ((√N : ℝ) : ℂ)⁻¹ * ∑ x, g x := by
  simp [dotProduct, flat, mul_sum]
theorem root_sq (N : ℕ) : ((√N : ℝ) : ℂ)⁻¹ * ((√N : ℝ) : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]; rfl
/-- The overlap with the uniform state is the mean. -/
theorem flat_dot_mul (a : Fin N → ℂ) : star (flat N) ⬝ᵥ (fun x => flat N x * a x) = (∑ x, a x) / N := by
  simp only [flat_dot, flat, ← mul_sum]; rw [div_eq_inv_mul, ← root_sq N, mul_assoc]
theorem flat_flat (hN : 0 < N) : star (flat N) ⬝ᵥ flat N = 1 := by
  have := flat_dot_mul (N := N) fun _ => 1
  simpa [hN.ne'] using this
theorem shift_vec (v : Fin N → ZMod M) (g : Fin N → ℂ) (j : ZMod M) :
    shift (S := slots N M K) univ v (vec g j) = vec (fun x => g x * ZMod.stdAddChar (-(j * v x))) j := funext fun z => by
  simp only [shift, vec, mem_univ, if_true, tone]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]; ring
theorem mirror_mulVec (ψ : (slots N M K).Basis → ℂ) (z) :
    (mirror *ᵥ ψ) z = ∑ x, (∏ i, (2 / N - if z.1 i = x i then 1 else 0 : ℂ)) * ψ (x, z.2) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => (sum_eq_single z.2 (fun y _ h => by simp [mirror, h.symm]) (by simp)).trans (by simp [mirror])
theorem mirror_vec (g : Fin N → ℂ) (j : ZMod M) :
    mirror *ᵥ vec (K := K) g j = vec (fun x => 2 * ((∑ y, g y) / N) - g x) j := funext fun z => by
  simp only [mirror_mulVec, vec, ← prod_mul_distrib]
  rw [sum_pi fun i x => (2 / N - if z.1 i = x then 1 else 0 : ℂ) * (g x * tone j (z.2.1 i))]
  refine prod_congr rfl fun i _ => ?_
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul]
  ring
theorem mirror_keeps (hN : 0 < N) : (mirror (N := N) (M := M) (K := K))ᴴ * mirror = 1 := by
  have n : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have sym : (mirror (N := N) (M := M) (K := K))ᴴ = mirror := by
    ext z z'
    simp only [conjTranspose_apply, mirror, eq_comm (a := z.2), RCLike.star_def]
    split_ifs
    · rw [map_prod]
      exact prod_congr rfl fun i _ => by by_cases h : z.1 i = z'.1 i <;> simp [h, eq_comm (a := z'.1 i), map_ofNat]
    · simp
  ext z z'
  rw [sym, mul_apply, show ∑ y, mirror z y * mirror y z' = (mirror *ᵥ fun y => mirror y z') z from rfl, mirror_mulVec, one_apply]
  by_cases e : z.2 = z'.2
  · simp only [mirror, e, if_true, ← prod_mul_distrib]
    rw [sum_pi fun i x => (2 / N - if z.1 i = x then 1 else 0 : ℂ) * (2 / N - if x = z'.1 i then 1 else 0)]
    have (i : Fin K) : ∑ x, (2 / N - if z.1 i = x then 1 else 0 : ℂ) * (2 / N - if x = z'.1 i then 1 else 0) =
        if z.1 i = z'.1 i then 1 else 0 := by
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum, sum_ite_eq',
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    simp only [this, Fintype.prod_boole]
    simp only [← funext_iff, Prod.ext_iff (x := z), e, and_true]
  · simp only [mirror, e, if_false, mul_zero, sum_const_zero]
    exact (if_neg fun h => e (by rw [h])).symm
section
variable {S : Regs} {ψ : S.Basis → ℂ}
theorem proj_mulVec (ψ φ : S.Basis → ℂ) : vecMulVec ψ (star ψ) *ᵥ φ = (star ψ ⬝ᵥ φ) • ψ := by
  funext z; simp [mulVec, dotProduct, vecMulVec_apply, mul_sum, sum_mul, mul_comm, mul_left_comm]
theorem proj_keeps (h : mass ψ = 1) : ∑ o : Fin 2, (if o = 0 then vecMulVec ψ (star ψ) else 1 - vecMulVec ψ (star ψ))ᴴ *
    (if o = 0 then vecMulVec ψ (star ψ) else 1 - vecMulVec ψ (star ψ)) = 1 := by
  have a : (vecMulVec ψ (star ψ))ᴴ = vecMulVec ψ (star ψ) := by ext; simp [vecMulVec_apply, mul_comm]
  have b : vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ) := by
    rw [vecMulVec_mul_vecMulVec, ← mass_eq_dot, h]; simp
  simp [Fin.sum_univ_two, a, b, mul_sub, sub_mul]
end
theorem real_same {ψ : (slots N M K).Basis → ℂ} (h : mass ψ = 1) (g val) (φ) :
    (same ψ).real g val (· = true) φ = ‖star ψ ⬝ᵥ φ‖ ^ 2 := by
  simp [same, Tree.real, Fin.sum_univ_two, proj_mulVec, mass_smul, h]
theorem caps_same {ψ : (slots N M K).Basis → ℂ} (h : mass ψ = 1) {o ok q d n} : (same ψ).Caps o ok q d n :=
  ⟨by convert proj_keeps h, fun _ => trivial⟩
theorem caps_reflect (hN : 0 < N) {k : Run N M K} {o ok q d n} (h : k.Caps o ok q d n) : (reflect k).Caps o ok q d n :=
  ⟨by rw [Fin.sum_univ_one]; convert mirror_keeps hN, fun _ => h⟩
theorem caps_read (e : Bool → ZMod M) {k : Run N M K} {o ok q d n} (h : k.Caps o ok q d n)
    (hok : ∀ x, ok (.ask (.inr x) fun y => .ret (e y)) := by exact fun _ _ => trivial) : (read e k).Caps o ok (K + q) (d + 1) n :=
  ⟨hok, by simp, by simp, by simpa using h⟩
theorem reads_read (e : Bool → ZMod M) {k : Run N M K} {n} (h : Reads k n) (hN : 0 < N) : Reads (read e k) (K + n) := by
  have : readers (S := slots N M K) (G := Empty) (RG := fun _ => Unit) univ (fun x => .ask (.inr x) fun y => .ret (e y)) = univ :=
    if_pos ⟨⟨0, hN⟩, rfl⟩
  exact ⟨by simp [this], by simpa [this] using h⟩
theorem mass_wave (hN : 0 < N) (j : ZMod M) : mass (wave (N := N) (K := K) j) = 1 := by
  have := mass_eq_dot (wave (N := N) (K := K) j)
  rw [wave_eq, vec_dot, flat_flat hN, if_pos rfl, one_mul, one_pow] at this
  exact Complex.ofReal_eq_one.1 this
end Vrf.Qrom.Samples.Witness
