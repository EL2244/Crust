import AffineExtractors.Fields.Arithmetic
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# Linear equations modulo a polynomial

The ring `𝔽₂[X]/(f)` is a vector space, and squaring is a linear map on it. So Gaussian elimination finds the elements
that a power of the Frobenius map fixes. Both Berlekamp's algorithm and the last step of Shoup's rest on this.
-/

noncomputable section

namespace AffineExtractors.Fields

open Complexity Matrix Polynomial

variable {α : Type*} {e : α → Tree} {f : α → 𝔽₂[X]} {m n : α → ℕ}

/-- An object with the property `Spec` can be found in polynomial time whenever there is one. -/
abbrev FindsIfAny (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (Spec : ∀ a, β a → Prop) : Prop :=
  Finds e fun a x => ∀ y, Spec a y → Spec a x

/-- A nonzero column of the projection on the kernel is a nonzero solution. -/
theorem finds_kernel_vector {A : ∀ a, Matrix (Fin (m a)) (Fin (n a)) 𝔽₂} (hn : PTime e n) (hA : PTime e A) :
    FindsIfAny e fun a c => c ≠ 0 ∧ A a *ᵥ c = 0 := by
  obtain ⟨K, hK, eq⟩ : Finds e fun a (K : Fin (n a) → Fin (n a) → 𝔽₂) => kernelProjection (A a) = K :=
    ⟨_, .rows (.kernelProjection (.const _) (.fin hn) hA), fun _ => rfl⟩
  obtain ⟨i, hi, spec⟩ := PDec.exists_ptime_nat (p := fun a i => (∀ j, orZero (K a j) i = 0) → ∀ j i, K a j i = 0)
    hn.pbound (by polytime) fun a => by
      by_cases zero : ∀ j i, K a j i = 0
      · exact ⟨0, Nat.zero_le _, fun _ => zero⟩
      · obtain ⟨j, i, ne⟩ : ∃ j i, K a j i ≠ 0 := by simpa using zero
        exact ⟨i, i.2.le, fun h => absurd (by simpa [orZero] using h j) ne⟩
  refine ⟨fun a j => orZero (K a j) (i a), by polytime, fun a c ⟨ne, solves⟩ => ⟨fun zero => ne ?_, ?_⟩⟩
  · have : kernelProjection (A a) = 0 := (eq a).trans (Matrix.ext ((spec a).2 (congrFun zero)))
    rw [← kernelProjection_mulVec _ solves, this, zero_mulVec]
  · by_cases lt : i a < n a
    · simp only [orZero, dite_eq_left lt, ← eq]
      exact funext fun j => congrFun₂ (mul_kernelProjection (A a)) j _
    · simp only [orZero, dite_eq_right lt]
      exact mulVec_zero _

/-- A nonzero polynomial of degree less than `n` that an additive map `φ` sends to a multiple of `f`. It is enough to
know `φ` on the powers of `X`. -/
theorem finds_solution (φ : α → 𝔽₂[X] → 𝔽₂[X]) (add : ∀ a p q, φ a (p + q) = φ a p + φ a q) (ne : ∀ a, f a ≠ 0)
    (hf : PTime e f) (hn : PTime e n) (hφ : PTime (ext e fun a => Fin (n a)) fun x => φ x.1 (X ^ x.2.val) % f x.1) :
    FindsIfAny e fun a p => p ≠ 0 ∧ p.natDegree < n a ∧ f a ∣ φ a p := by
  obtain ⟨v, hv, eq⟩ : Finds e fun a (v : Fin (n a) → 𝔽₂[X]) => ∀ i, v i = φ a (X ^ i.val) % f a :=
    ⟨_, .lam (.fin hn) hφ, fun _ _ => rfl⟩
  let A (a) : Matrix (Fin ((f a).natDegree + 1)) (Fin (n a)) 𝔽₂ := .of fun j i => (v a i).coeff j
  have system (a c) : A a *ᵥ c = 0 ↔ f a ∣ φ a (ofFn (n a) c) := by
    let ψ := modByMonicHom (f a) ∘ₗ (AddMonoidHom.mk' (φ a) (add a)).toZModLinearMap 2
    have hψ (p) : φ a p % f a = ψ p := (modByMonic_eq_mod _ (monic_of_ne_zero (ne a))).symm
    have entry (j) : (A a *ᵥ c) j = (φ a (ofFn (n a) c) % f a).coeff j := by
      simp only [mulVec, dotProduct, A, of_apply, eq, hψ, ofFn_eq_sum_monomial, ← smul_X_eq_monomial, map_sum,
        ψ.map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul, mul_comm]
    simp only [← EuclideanDomain.mod_eq_zero, funext_iff, entry, Pi.zero_apply]
    refine ⟨fun h => leadingCoeff_eq_zero.1 (h ⟨_, Nat.lt_succ_of_le (natDegree_mod_le (ne a))⟩), fun h j => ?_⟩
    rw [h, coeff_zero]
  obtain ⟨c, hc, spec⟩ := finds_kernel_vector (A := A) hn (by polytime)
  refine ⟨fun a => ofFn (n a) (c a), ptime_ofFn hn hc, fun a q ⟨nonzero, low, dvd⟩ => ?_⟩
  rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt low] at nonzero dvd
  obtain ⟨nonzero, solves⟩ := spec a _ ⟨(map_ne_zero_iff _ (injective_ofFn _)).1 nonzero, (system a _).2 dvd⟩
  exact ⟨(map_ne_zero_iff _ (injective_ofFn _)).2 nonzero, ofFn_natDegree_lt (by omega) _, (system a _).1 solves⟩

/-- Modulo `f`, the polynomial `g` is not a constant and returns to itself after `j` squarings. -/
def IsFixed (f : 𝔽₂[X]) (j : ℕ) (g : 𝔽₂[X]) : Prop := f ∣ g ^ 2 ^ j - g ∧ ∀ c, ¬f ∣ g - C c

theorem nonconstant_iff {f g : 𝔽₂[X]} : (∀ c, ¬f ∣ g - C c) ↔ ¬f ∣ g ∧ ¬f ∣ g - 1 := by
  have cases (P : 𝔽₂ → Prop) : (∀ c, P c) ↔ P 0 ∧ P 1 := Fin.forall_fin_two
  simp only [cases, map_zero, sub_zero, map_one]

/-- We may take `g = X p` of lower degree than `f`, and then the condition is a linear equation for `p ≠ 0`. -/
theorem finds_fixed {j : α → ℕ} (pos : ∀ a, 0 < (f a).natDegree) (hf : PTime e f) (hj : PTime e j) :
    FindsIfAny e fun a => IsFixed (f a) (j a) := by
  have ne (a) := ne_zero_of_natDegree_gt (pos a)
  have power := ptime_mul (.const X) (ptime_X_pow (e := ext e fun a => Fin ((f a).natDegree - 1)) (.finVal .var))
  have conjugate := ptime_pow_two_pow_mod (fun x => ne x.1) power hj.weaken hf.weaken
  obtain ⟨p, hp, spec⟩ := finds_solution (fun a p => (X * p) ^ 2 ^ j a - X * p)
    (fun a p q => by rw [mul_add, add_pow_char_pow]; ring) ne hf (ptime_natDegree hf).pred <|
      (ptime_mod (ptime_sub conjugate power) hf.weaken).congr fun x =>
        (mod_eq_of_dvd_sub (by simpa using dvd_mod_sub _ _)).symm
  refine ⟨fun a => X * p a, ptime_mul (.const X) hp, fun a g ⟨fixed, nonconstant⟩ => ?_⟩
  obtain ⟨q, c, low, dvd⟩ : ∃ q c, (X * q + C c).natDegree < (f a).natDegree ∧ f a ∣ X * q + C c - g :=
    ⟨(g % f a).divX, (g % f a).coeff 0, by rw [X_mul_divX_add]; exact ⟨natDegree_mod_lt g (pos a).ne', dvd_mod_sub g _⟩⟩
  have nonzero : q ≠ 0 := fun zero => nonconstant c (dvd_sub_comm.1 (by simpa [zero] using dvd))
  rw [natDegree_add_C, natDegree_X_mul nonzero] at low
  have solves : f a ∣ (X * q + C c) ^ 2 ^ j a - (X * q + C c) := by
    rw [← AdjoinRoot.mk_eq_mk] at fixed dvd ⊢
    rwa [map_pow, dvd, ← map_pow]
  rw [add_pow_char_pow, ← C_pow, ZMod.pow_card_pow, add_sub_add_right_eq_sub] at solves
  obtain ⟨nonzero, low, solves⟩ := spec a q ⟨nonzero, by omega, solves⟩
  have degree (c) : (X * p a - C c).natDegree = (p a).natDegree + 1 := by rw [natDegree_sub_C, natDegree_X_mul nonzero]
  exact ⟨solves, fun c =>
    not_dvd_of_natDegree_lt (ne_zero_of_natDegree_gt (degree c).ge) ((degree c).trans_lt (by omega))⟩

end AffineExtractors.Fields
