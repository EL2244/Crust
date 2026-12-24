import CubicBaseField
import PolyMultipliers.ShortAgreementDecoding
import PolyMultipliers.CompilerAssembly
/-! The fraction lemma for c = 3, (d_0, s_0) = (2, 27), over B. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K B I ι : Type} [Field K] [IsAlgClosed K] [Fintype ι] [Field B] [Algebra B K] [Fintype I]
  {φ : K →ₐ[B] K} {t : K} {μ k : ℕ}

lemma Three.ne (ht : Three φ t) {c0 c1 c2 : B[X]} (h : c1 ≠ 0 ∨ c2 ≠ 0) : Nt t c0 c1 c2 ≠ 0 := fun e =>
  h.elim (fun h => h (Polynomial.ext fun i => (ht.coeff (by rw [e]; rfl)).2.1))
    fun h => h (Polynomial.ext fun i => (ht.coeff (by rw [e]; rfl)).2.2)

lemma Nt_deg {c0 c1 c2 : B[X]} {n : ℕ} (h0 : c0.natDegree ≤ n) (h1 : c1.natDegree ≤ n)
    (h2 : c2.natDegree ≤ n) : (Nt t c0 c1 c2).natDegree ≤ n :=
  natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_map_le.trans h0)
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans h1)))
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans h2))

/-- a submodule of rank two has an annihilator D and a primitive functional into (D) -/
lemma smith (N : Submodule B[X] (Fin 2 → B[X])) {Δ : B[X]} (hΔ : Δ ≠ 0) (hN : ∀ v, Δ • v ∈ N) :
    ∃ D c1 c2 : B[X], D.Monic ∧ IsCoprime c1 c2 ∧ (∀ v, D • v ∈ N) ∧ ∀ v ∈ N, D ∣ v 0 * c1 + v 1 * c2 := by
  obtain ⟨b, a, ab, h⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun B[X] (Fin 2))
    (N := N) (le_antisymm N.finrank_le (LinearMap.finrank_le_finrank_of_injective
      (f := (Δ • LinearMap.id).codRestrict N hN) fun x y e =>
        smul_right_injective _ hΔ (congrArg Subtype.val e)))
  have a0 : ∀ i, a i ≠ 0 := fun i e => ab.ne_zero i (Subtype.ext (by rw [h, e, zero_smul]; rfl))
  obtain ⟨x, y, hx, hy, hu⟩ := extract_gcd (a 0) (a 1)
  generalize gcd (a 0) (a 1) = g at hx hy
  have n0 : g * x * y ≠ 0 := mul_ne_zero (hx ▸ a0 0) (right_ne_zero_of_mul (hy ▸ a0 1))
  let f := y • b.coord 0 + x • b.coord 1
  have hf : ∀ v, f v = v 0 * f (Pi.single 0 1) + v 1 * f (Pi.single 1 1) := fun v => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext i : 1; fin_cases i <;> simp
  have f0 : f (b 0) = y := by simp [f]
  have f1 : f (b 1) = x := by simp [f]
  obtain ⟨u, w, e⟩ := (gcd_isUnit_iff x y).1 hu
  refine ⟨_, f (Pi.single 0 1), f (Pi.single 1 1), monic_mul_leadingCoeff_inv n0,
    ⟨u * b 1 0 + w * b 0 0, u * b 1 1 + w * b 0 1, by
      linear_combination e + u * f1 + w * f0 - u * hf (b 1) - w * hf (b 0)⟩, fun v => ?_, fun v hv => ?_⟩
  · rw [mul_comm, mul_smul, ← b.sum_repr v, Fin.sum_univ_two]
    refine N.smul_mem _ ?_
    convert N.add_mem (N.smul_mem (y * b.repr v 0) (ab 0).2) (N.smul_mem (x * b.repr v 1) (ab 1).2) using 1
    rw [h, h, hx, hy]; module
  · rw [(isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 n0)).isUnit).mul_right_dvd, ← hf]
    have := congrArg (fun v : N => f v) (ab.sum_repr ⟨v, hv⟩)
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, h, map_add, map_smul, f0, f1,
      smul_eq_mul, hx, hy] at this
    exact ⟨ab.repr ⟨v, hv⟩ 0 + ab.repr ⟨v, hv⟩ 1, by rw [← this]; ring⟩

set_option maxHeartbeats 400000 in
/-- **Fractions, c = 3.** W0 + t W1 + t² W2 is the word, p z = [t], q z = [t²], g z the fit on T. -/
theorem fraction3 (σ : PolyMultLevels.Split B B I μ) (hι : 28 ≤ Fintype.card ι) (ht : Three φ t) (ζ : ι → K)
    (hζ : ∀ z, Three φ (ζ z)) (hi : Function.Injective ζ) (p q : ι → B[X])
    (hp : ∀ z, (p z).natDegree ≤ 2 ∧ aeval (ζ z) (p z) = t)
    (hq : ∀ z, (q z).natDegree ≤ 2 ∧ aeval (ζ z) (q z) = t ^ 2) {Dom : Finset B} (T : Finset Dom)
    (hT : k + 4 * μ ≤ #T) (W0 W1 W2 : Dom → B) (g : ι → B[X]) (hg : ∀ z, (g z).natDegree < k)
    (fit : ∀ z, ∀ x ∈ T, PolyMultLevels.ev (g z) x = W0 x + PolyMultLevels.ev (aeval σ.sg (p z)) x * W1 x +
      PolyMultLevels.ev (aeval σ.sg (q z)) x * W2 x) : ∃ D P0 P1 P2 : B[X], D.Monic ∧ D.natDegree ≤ 2 ∧
    P0.degree < (k + 2 * μ : ℕ) ∧ P1.degree < (k + 2 * μ : ℕ) ∧ P2.degree < (k + 2 * μ : ℕ) ∧
    (∀ x ∈ T, PolyMultLevels.ev (aeval σ.sg D) x * W0 x = PolyMultLevels.ev P0 x ∧ PolyMultLevels.ev (aeval σ.sg D) x * W1 x = PolyMultLevels.ev P1 x ∧
      PolyMultLevels.ev (aeval σ.sg D) x * W2 x = PolyMultLevels.ev P2 x) ∧
    ∀ z, aeval σ.sg D * g z = P0 + aeval σ.sg (p z) * P1 + aeval σ.sg (q z) * P2 := by
  obtain ⟨z1⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card ι by omega)
  obtain ⟨u, hu⟩ : ∃ u : ι → B[X], ∀ z, p z = p z1 + u z := ⟨fun z => p z - p z1, by simp⟩
  obtain ⟨w, hw⟩ : ∃ w : ι → B[X], ∀ z, q z = q z1 + w z := ⟨fun z => q z - q z1, by simp⟩
  obtain ⟨G, hG⟩ : ∃ G : ι → B[X], ∀ z, g z = g z1 + G z := ⟨fun z => g z - g z1, by simp⟩
  have sb : ∀ {a b c : B[X]} {n : ℕ}, a = b + c → a.natDegree ≤ n → b.natDegree ≤ n → c.natDegree ≤ n :=
    fun e h1 h2 => by rw [← sub_eq_of_eq_add' e]; exact (natDegree_sub_le _ _).trans (max_le h1 h2)
  have du := fun z => sb (hu z) (hp z).1 (hp z1).1
  have dw := fun z => sb (hw z) (hq z).1 (hq z1).1
  have dG := fun z => sb (n := k - 1) (hG z) (by have := hg z; omega) (by have := hg z1; omega)
  have rt : ∀ c0 c1 c2 : B[X], c1 ≠ 0 ∨ c2 ≠ 0 → c0.natDegree ≤ 4 → c1.natDegree ≤ 4 → c2.natDegree ≤ 4 →
      ∃ z, c0 + p z * c1 + q z * c2 ≠ 0 := fun c0 c1 c2 h h0 h1 h2 => not_forall.1 fun e =>
    ht.ne h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi (fun z => by
      simpa [Nt, eval_map_algebraMap, (hp z).2, (hq z).2] using congrArg (aeval (ζ z)) (e z))
      ((Nt_deg h0 h1 h2).trans_lt (by omega)))
  obtain ⟨z2, h2⟩ := rt (-p z1) 1 0 (by simp) (by simpa using (hp z1).1.trans (by omega)) (by simp) (by simp)
  obtain ⟨z3, h3⟩ := rt (w z2 * p z1 - u z2 * q z1) (-w z2) (u z2) (Or.inr (by simpa [hu z2] using h2))
    ((natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le (dw _) (hp _).1)
      (natDegree_mul_le_of_le (du _) (hq _).1))) (by simpa using (dw z2).trans (by omega))
    ((du z2).trans (by omega))
  replace h3 : u z2 * w z3 - w z2 * u z3 ≠ 0 := fun e => h3 (by rw [hu z3, hw z3]; linear_combination e)
  obtain ⟨s, hs⟩ : ∃ s : B[X] →ₐ[B] B[X], s = aeval σ.sg := ⟨_, rfl⟩
  have ds : ∀ {a : B[X]}, a.natDegree ≤ 2 → (s a).natDegree ≤ 2 * μ := fun h => by
    rw [hs, PolyMultLevels.natDegree_aeval, σ.deg]; exact Nat.mul_le_mul_right _ h
  simp only [← hs] at fit ⊢
  have ft : ∀ z, ∀ x ∈ T, PolyMultLevels.ev (G z) x = PolyMultLevels.ev (s (u z)) x * W1 x + PolyMultLevels.ev (s (w z)) x * W2 x :=
    fun z x hx => by
      have := fit z x hx
      rw [hG z, hu z, hw z] at this
      simp only [PolyMultLevels.ev, map_add, eval_add] at this fit ⊢
      linear_combination this - fit z1 x hx
  let N := Submodule.span B[X] (Set.range fun z => ![u z, w z])
  have mN : ∀ z, ![u z, w z] ∈ N := fun z => Submodule.subset_span ⟨z, rfl⟩
  obtain ⟨D, c1, c2, hD, cop, hN, hd⟩ := smith N h3 fun v => by
    convert N.add_mem (N.smul_mem (v 0 * w z3 - v 1 * u z3) (mN z2))
      (N.smul_mem (v 1 * u z2 - v 0 * w z2) (mN z3)) using 1
    ext i : 1; fin_cases i <;> simp <;> ring
  have base : ∀ z, s (u z2 * w z3 - w z2 * u z3) * G z = s (u z) * (G z2 * s (w z3) - G z3 * s (w z2)) +
      s (w z) * (s (u z2) * G z3 - s (u z3) * G z2) := fun z => by
    have m : ∀ {a b : B[X]} (y), a.natDegree ≤ 2 → b.natDegree ≤ 2 → (s a * s b * G y).degree < (#T : ℕ) :=
      fun y h1 h2 => degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (ds h1) (ds h2)) (dG y)).trans_lt (by have := hg y; omega)))
    have := PolyMultLevels.eq_zero_of_ev (PolyMultLevels.deg_sub_lt (PolyMultLevels.deg_sub_lt (PolyMultLevels.deg_sub_lt (m z (du z2) (dw z3))
      (m z (dw z2) (du z3))) (PolyMultLevels.deg_sub_lt (m z2 (du z) (dw z3)) (m z3 (du z) (dw z2))))
      (PolyMultLevels.deg_sub_lt (m z3 (dw z) (du z2)) (m z2 (dw z) (du z3)))) fun x hx => by
        simp only [PolyMultLevels.ev_sub, PolyMultLevels.ev_mul, ft _ x hx]; ring
    rw [map_sub, map_mul, map_mul]
    linear_combination this
  generalize G z2 * s (w z3) - G z3 * s (w z2) = Q1, s (u z2) * G z3 - s (u z3) * G z2 = Q2,
    u z2 * w z3 - w z2 * u z3 = Δ at base h3
  have key : ∀ v ∈ N, ∃ R : B[X], (∀ x ∈ T, PolyMultLevels.ev R x = PolyMultLevels.ev (s (v 0)) x * W1 x +
      PolyMultLevels.ev (s (v 1)) x * W2 x) ∧ s Δ * R = s (v 0) * Q1 + s (v 1) * Q2 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨z, rfl⟩ := hv; exact ⟨G z, ft z, base z⟩
    | zero => exact ⟨0, by simp [PolyMultLevels.ev], by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨A, a1, a2⟩, C, b1, b2⟩ := And.intro ha hb
      refine ⟨A + C, fun x hx => ?_, by simp only [Pi.add_apply, map_add]; linear_combination a2 + b2⟩
      simp only [PolyMultLevels.ev, Pi.add_apply, map_add, eval_add] at a1 b1 ⊢
      linear_combination a1 x hx + b1 x hx
    | smul r a _ ha =>
      obtain ⟨A, a1, a2⟩ := ha
      refine ⟨s r * A, fun x hx => ?_, by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]; linear_combination s r * a2⟩
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, PolyMultLevels.ev_mul, a1 x hx]; ring
  obtain ⟨P1, a1, b1⟩ := key _ (hN ![1, 0])
  obtain ⟨P2, a2, b2⟩ := key _ (hN ![0, 1])
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    map_zero, PolyMultLevels.ev_zero, zero_mul, add_zero, zero_add] at a1 b1 a2 b2
  obtain ⟨P0, e0⟩ : ∃ P0, P0 = s D * g z1 - s (p z1) * P1 - s (q z1) * P2 := ⟨_, rfl⟩
  have id : ∀ z, s D * g z = P0 + s (p z) * P1 + s (q z) * P2 := fun z =>
    mul_left_cancel₀ (show s Δ ≠ 0 from hs ▸ σ.aeval_ne h3) (by
      rw [e0, hG z, hu z, hw z, map_add, map_add]
      linear_combination s D * base z - s (u z) * b1 - s (w z) * b2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 28) (β := ι) (by simpa)
  have k0 : 0 < k := Nat.zero_lt_of_lt (hg z1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left k σ.pos)
  obtain ⟨c0, e1⟩ : ∃ c0, c0 = -(p z1 * c1 + q z1 * c2) := ⟨_, rfl⟩
  obtain ⟨m, m0, m1, m2⟩ : ∃ m, c0.natDegree ≤ m ∧ 2 + c1.natDegree ≤ m ∧ 2 + c2.natDegree ≤ m :=
    ⟨c0.natDegree + c1.natDegree + c2.natDegree + 2, by omega⟩
  have hz : ∀ (l : B[X] →ₗ[B] B) z R, R = c0 + D * X ^ m * σ.lamOf l (X ^ j * P0) +
      p z * (c1 + D * X ^ m * σ.lamOf l (X ^ j * P1)) + q z * (c2 + D * X ^ m * σ.lamOf l (X ^ j * P2)) →
      D ∣ R ∧ R.natDegree ≤ D.natDegree + m + (k - 1) + D.natDegree := fun l z R hR => by
    have h1 := congrArg (fun r => σ.lamOf l (X ^ j * r)) (id z)
    simp only [mul_add, mul_left_comm (X ^ j : B[X]), hs, σ.lamOf_add, σ.lamOf_semi] at h1
    have h2 := PolyMultLevels.natDegree_le_pred (σ.lamOf_deg l (H := k) (PolyMultLevels.deg_mul_lt (natDegree_X_pow_le j)
      ((PolyMultLevels.deg_lt_iff _ _).2 (Or.inr (hg z))) hj.ge))
    have h4 : D ∣ u z * c1 + w z * c2 := by simpa using hd _ (mN z)
    generalize σ.lamOf l (X ^ j * g z) = Y at h1 h2
    obtain rfl : R = u z * c1 + w z * c2 + D * X ^ m * (D * Y) := by
      rw [hR, h1, e1, hu z, hw z]; ring
    have i1 := natDegree_mul_le_of_le (du z) (le_refl c1.natDegree)
    have i2 := natDegree_mul_le_of_le (dw z) (le_refl c2.natDegree)
    have i3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le (le_refl D.natDegree)
      (natDegree_X_pow_le m)) (natDegree_mul_le_of_le (le_refl D.natDegree) h2)
    exact ⟨dvd_add h4 ((dvd_mul_right D _).mul_right _), natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by omega) (by omega)) (by omega)⟩
  have main := fun l : B[X] →ₗ[B] B => cubicB (Fintype.card_fin 28) ht (fun z => ζ (e z)) (fun z => hζ _)
    (hi.comp e.2) (fun z => p (e z)) (fun z => q (e z)) (fun z => hp _) (fun z => hq _) hD
    (fun y a b c => by
      obtain ⟨x1, x2, h⟩ := cop
      simp only [map_add, map_mul, a, zero_mul, add_zero] at b c
      simpa [b, c] using congrArg (aeval y) h) fun z => hz l (e z) _ rfl
  have dP : ∀ c P : B[X], c.natDegree ≤ m → (∀ l, (c + D * X ^ m * σ.lamOf l (X ^ j * P)).natDegree ≤
      D.natDegree + m + (k - 1) + 2) → P.degree < (k + 2 * μ : ℕ) := fun c P hc h => by
    have := σ.asm_deg (H := k + 2) (f := σ.cmp (X ^ j * P)) fun i => by
      obtain ⟨l, hl⟩ := σ.cmp_eq i
      have := sb rfl (h l) (by omega)
      rw [hl, PolyMultLevels.deg_lt_iff, or_iff_not_imp_left]
      intro h0
      rw [(hD.mul (monic_X_pow m)).natDegree_mul' h0, hD.natDegree_mul (monic_X_pow m),
        natDegree_X_pow] at this
      omega
    rw [σ.asm_cmp, PolyMultLevels.deg_lt_iff] at this
    rw [PolyMultLevels.deg_lt_iff, or_iff_not_imp_left]
    intro h0
    have := this.resolve_left (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
    rw [natDegree_X_pow_mul _ h0, mul_add, hj] at this
    omega
  refine ⟨D, P0, P1, P2, hD, (main 0).1, dP _ _ m0 fun l => (main l).2.1, dP _ _ (by omega)
    fun l => (main l).2.2.1, dP _ _ (by omega) fun l => (main l).2.2.2,
    fun x hx => ⟨?_, (a1 x hx).symm, (a2 x hx).symm⟩, id⟩
  simp only [e0, PolyMultLevels.ev_sub, PolyMultLevels.ev_mul, fit z1 x hx, a1 x hx, a2 x hx]; ring
#print axioms fraction3
end ShortAgreementSets
