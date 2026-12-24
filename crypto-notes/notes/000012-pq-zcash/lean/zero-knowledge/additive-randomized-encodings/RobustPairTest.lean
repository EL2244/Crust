import Mathlib
import InnerProductEncoding
import LeftoverHash
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Polynomial Finset
namespace ZeroErrorEncodings
section
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- Robust encoding, one pair (G = F* written additively): given the total w, fixing the part on S is
seen by a symmetric test within (1/2) sqrt((|G|-1)/C(|ι|-1,|S|-1)); C(2n-1,n-1) = C(2n,n)/2. -/
theorem robust_pair (S : Finset ι) (e0 : ι) (h0 : e0 ∈ S) (hS : S ≠ univ) (a w : G)
    (g : (ι → G) → ℝ)
    (g0 : ∀ c, 0 ≤ g c) (g1 : ∀ c, g c ≤ 1) (hg : ∀ (σ : Equiv.Perm ι) c, g (c ∘ σ) = g c) :
    |Fintype.card G * ∑ c with (∑ e ∈ S, c e = a ∧ ∑ e, c e = w), g c - ∑ c with ∑ e, c e = w, g c|
      ≤ #{c : ι → G | ∑ e, c e = w} *
        (√((Fintype.card G - 1) / (Fintype.card ι - 1).choose (#S - 1)) / 2) := by
  set 𝒮 := (powersetCard #S (univ : Finset ι)).filter (e0 ∈ ·) with h𝒮
  have hm : S ∈ 𝒮 := by simp [h𝒮, h0]
  have hc : #𝒮 = (Fintype.card ι - 1).choose (#S - 1) := by
    have := card_filter_powersetCard_subset {e0} (univ : Finset ι) #S (subset_univ _)
      (by simpa using ⟨e0, h0⟩)
    simpa [h𝒮] using this
  have sub : ∀ f : (ι → G) → ℝ, ∑ ω : {c : ι → G // ∑ e, c e = w}, f ω
      = ∑ c with ∑ e, c e = w, f c := fun f => (sum_subtype _ (by simp) f).symm
  have p0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have U : (Fintype.card G : ℝ) * #{c : ι → G | ∑ e, c e = w} = Fintype.card (ι → G) := by
    exact_mod_cast uniform univ ⟨e0, mem_univ _⟩ w
  have H := lhl 𝒮 ⟨S, hm⟩ (Fintype.card G)
    (fun T (c : {c : ι → G // ∑ e, c e = w}) => if ∑ e ∈ T, c.1 e = a then 1 else 0)
    (by intro s c; split_ifs <;> simp)
    (by
      intro T hT
      simp only [h𝒮, mem_filter, mem_powersetCard] at hT
      obtain ⟨x, hx⟩ : ∃ x, x ∉ T := by
        by_contra! h'; apply hS; apply eq_univ_of_card
        rw [← hT.1.2, eq_univ_of_forall h', card_univ]
      rw [sub fun c => if ∑ e ∈ T, c e = a then 1 else 0, sum_boole, Fintype.card_subtype,
        filter_filter]
      apply mul_left_cancel₀ p0
      rw [U, ← fiber ((ss univ).prod (ss (G := G) T)) ?_ (w, a)]
      · simp [ss, mul_assoc]
      rintro ⟨y, z⟩
      exact ⟨Pi.single x (y - z) + Pi.single e0 z, by simp [ss_single, *]⟩)
    (by
      intro T hT T' hT' h
      simp only [h𝒮, mem_filter, mem_powersetCard] at hT hT'
      have hc : #T = #T' := hT.1.2.trans hT'.1.2.symm
      obtain ⟨x, hx, hx'⟩ : ∃ a ∈ T, a ∉ T' := by
        by_contra! h'; exact h (eq_of_subset_of_card_le h' hc.ge)
      obtain ⟨y, hy, hy'⟩ : ∃ a ∈ T', a ∉ T := by
        by_contra! h'; exact h (eq_of_subset_of_card_le h' hc.le).symm
      simp only [ite_zero_mul_ite_zero, mul_one]
      rw [sub fun c => if ∑ e ∈ T, c e = a ∧ ∑ e ∈ T', c e = a then 1 else 0, sum_boole,
        Fintype.card_subtype, filter_filter]
      apply mul_left_cancel₀ p0
      rw [U, ← fiber ((ss univ).prod ((ss (G := G) T).prod (ss T'))) ?_ (w, a, a)]
      · simp [ss, mul_assoc, sq]
      rintro ⟨u, s, t⟩
      refine ⟨Pi.single x (u - t) + Pi.single y (u - s) + Pi.single e0 (s + t - u), ?_⟩
      simp [ss_single, *]; abel)
    (fun c => g c) (fun c => g0 c) (fun c => g1 c)
  have E : ∀ T ∈ 𝒮, (Fintype.card G : ℝ) * ∑ c : {c : ι → G // ∑ e, c e = w},
        (if ∑ e ∈ T, c.1 e = a then 1 else 0) * g c
       = Fintype.card G * ∑ c with (∑ e ∈ S, c e = a ∧ ∑ e, c e = w), g c := by
    intro T hT
    obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq S T
      (mem_powersetCard.1 (mem_filter.1 hT).1).2.symm
    congr 1
    rw [sub fun c => (if ∑ e ∈ S.map σ.toEmbedding, c e = a then 1 else 0) * g c,
      sum_filter, sum_filter]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl G)) _ _ fun c => ?_
    have : (Equiv.arrowCongr σ.symm (Equiv.refl G)) c = c ∘ σ := by ext; simp
    rw [this, hg]; simp [Equiv.sum_comp σ c, ite_and]; split_ifs <;> rfl
  rw [sum_congr rfl E, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (by
    exact_mod_cast (card_pos.2 ⟨S, hm⟩).ne'), hc, sub, Fintype.card_subtype] at H
  exact H
end
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
/-- Robust encoding correctness: c on S has product ρ ≠ 0 (party 1), c off S has product y = ∏_{i>1} x_i. -/
theorem robust_correct [Nonempty ι] (c r : ι → F) (S : Finset ι) (ρ y x z : F) (hρ : ρ ≠ 0)
    (h1 : ∏ e ∈ S, c e = ρ) (h2 : ∏ e ∈ Sᶜ, c e = y) :
    pair (Fintype.card ι) ((fun i => if i = Fintype.card ι then z else
      if i = 0 then (-1) ^ Fintype.card ι * x / ρ else 0) + noise c r) (PC c) = z + x * y := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have a1 : (PC c).coeff (M+1) = 1 := by
    have := (PC_monic c).coeff_natDegree; rwa [PC_deg, hM] at this
  have a0 : (PC c).coeff 0 = (-1) ^ (M+1) * (ρ * y) := by
    rw [coeff_zero_eq_eval_zero, PC, eval_prod, ← h1, ← h2, prod_mul_prod_compl, ← hM]
    simp [prod_neg]
  rw [pair_add, kills, add_zero]
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, hM]
  rw [sum_range_succ, sum_eq_single 0, a0, a1]
  · have : ((-1 : F) ^ (M+1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [if_true, smul_eq_mul, one_mul, if_neg (by omega : ¬ 0 = M + 1)]
    field_simp; rw [this]; ring
  · intro i hi h; have := mem_range.1 hi; rw [if_neg (by omega), if_neg h, smul_zero]
  · simp

/-- Packed decoding: interpolating the N small outputs and reducing mod Z gives X+βG. -/
theorem packed_correct [DecidableEq F] (z : ι → F) (hz : Function.Injective z) (Z Xp G β T M r : F[X])
    (hd : (Xp + Z * M + (β + Z * r) * (G + Z * T)).degree < Fintype.card ι) :
    Z ∣ Lagrange.interpolate univ z (fun i => (Xp + Z * M).eval (z i)
      + (β + Z * r).eval (z i) * (G + Z * T).eval (z i)) - (Xp + β * G) := by
  have := Lagrange.eq_interpolate (s := univ) hz.injOn (by simpa using hd)
  simp only [← eval_mul, ← eval_add]
  rw [← this]; exact ⟨M + β * T + r * (G + Z * T), by ring⟩
example := robust_pair (G := ZMod 4) ({0, 1} : Finset (Fin 4)) 0 (by simp) (by decide) 3 1
  (fun c => if ∑ e, c e ^ 2 = 0 then 1 else 0) (by intro; positivity)
  (by intro; split_ifs <;> simp) (by intro σ c; simp [Equiv.sum_comp σ fun e => c e ^ 2])
example (r : Fin 2 → ℚ) := robust_correct ![2, 2] r {0} 2 2 5 7 (by simp) (by simp)
  (by rw [show ({0}ᶜ : Finset (Fin 2)) = {1} by decide]; simp)
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.robust_pair
#print axioms ZeroErrorEncodings.robust_correct
#print axioms ZeroErrorEncodings.packed_correct
