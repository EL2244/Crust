import Shared.Algebra.Fields.Defs

/-! The degree of an element over a finite field is its period under the Frobenius map. This describes the
roots of an irreducible polynomial, and the subfields of a finite field. -/

noncomputable section

open Finset Polynomial Module

namespace FiniteField

variable {K L : Type*} [Field K] [Fintype K]

theorem pow_pow_eq_self_of_dvd {M : Type*} [Monoid M] {x : M} {q d n : ℕ} (h : x ^ q ^ d = x) (hd : d ∣ n) : x ^ q ^ n = x := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => rw [mul_zero, pow_zero, pow_one]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul x, ih, h]

variable (K) in
/-- The order of the Frobenius map is the degree of the extension. -/
theorem forall_pow_card_pow_eq_self_iff (L : Type*) [Field L] [Finite L] [Algebra K L] (n : ℕ) :
    (∀ x : L, x ^ Fintype.card K ^ n = x) ↔ finrank K L ∣ n := by
  rw [← orderOf_frobeniusAlgHom K L, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff]
  simp only [frobeniusAlgHom_pow_apply, AlgHom.one_apply]

/-- The irreducible factors of `X ^ q ^ n - X` are the irreducible polynomials whose degree divides `n`. -/
theorem dvd_X_pow_card_pow_sub_X_iff {f : K[X]} (hf : Irreducible f) (n : ℕ) :
    f ∣ X ^ Fintype.card K ^ n - X ↔ f.natDegree ∣ n := by
  rw [hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]

variable [Field L] [Algebra K L]

theorem pow_card_pow_eq_self_iff_of_aeval_eq_zero {f : K[X]} (hf : Irreducible f) {x : L} (hx : aeval x f = 0) (n : ℕ) :
    x ^ Fintype.card K ^ n = x ↔ f.natDegree ∣ n := by
  rw [← dvd_X_pow_card_pow_sub_X_iff hf]
  refine ⟨fun h => hf.dvd_iff_not_isCoprime.2 fun ⟨a, b, e⟩ => ?_, fun h => ?_⟩
  · simpa [hx, h] using congrArg (aeval x) e
  · simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero h hx

theorem pow_card_pow_eq_self_iff {x : L} (hx : IsIntegral K x) (n : ℕ) :
    x ^ Fintype.card K ^ n = x ↔ (minpoly K x).natDegree ∣ n :=
  pow_card_pow_eq_self_iff_of_aeval_eq_zero (minpoly.irreducible hx) (minpoly.aeval K x) n

/-- The conjugates `x, x ^ q, x ^ q ^ 2, …` of a root of an irreducible polynomial are distinct. -/
theorem injOn_pow_card_pow {f : K[X]} (hf : Irreducible f) {x : L} (hx : aeval x f = 0) :
    Set.InjOn (fun i => x ^ Fintype.card K ^ i) (range f.natDegree) := by
  have key (i k : ℕ) (hk : k < f.natDegree) (e : x ^ Fintype.card K ^ (i + k) = x ^ Fintype.card K ^ i) : k = 0 := by
    rw [pow_add, pow_mul] at e
    exact Nat.eq_zero_of_dvd_of_lt ((pow_card_pow_eq_self_iff_of_aeval_eq_zero hf
      (by rw [aeval_pow_card_pow, hx, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]) k).1 e) hk
  intro i hi j hj e
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  rcases le_total i j with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  · rw [key i k (by omega) e.symm, add_zero]
  · rw [key j k (by omega) e, add_zero]

/-- An irreducible polynomial with a root `x` is the product of `X - x ^ q ^ i`. -/
theorem map_eq_prod_X_sub_C_pow {f : K[X]} (hf : Irreducible f) (hm : f.Monic) {x : L} (hx : aeval x f = 0) :
    f.map (algebraMap K L) = ∏ i ∈ range f.natDegree, (X - C (x ^ Fintype.card K ^ i)) := by
  classical
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hm.map _) ?_
    (by rw [natDegree_map, natDegree_finsetProd_X_sub_C_eq_card, card_range])
  rw [← prod_image (f := fun a => X - C a) (injOn_pow_card_pow hf hx)]
  refine prod_X_sub_C_dvd_of_eval_eq_zero (forall_mem_image.2 fun i _ => ?_)
  rw [eval_map_algebraMap, aeval_pow_card_pow, hx, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

variable [Finite L]

variable (K) in
theorem natDegree_minpoly_dvd_finrank (x : L) : (minpoly K x).natDegree ∣ finrank K L :=
  minpoly.degree_dvd (.of_finite K x)

variable (L) in
theorem splits_of_natDegree_dvd_finrank {f : K[X]} (hf : Irreducible f) (h : f.natDegree ∣ finrank K L) :
    (f.map (algebraMap K L)).Splits := by
  have := Fintype.ofFinite L
  have hd := Polynomial.map_dvd (algebraMap K L) ((dvd_X_pow_card_pow_sub_X_iff hf _).2 h)
  rw [← Module.card_eq_pow_finrank, Polynomial.map_sub, Polynomial.map_pow, map_X] at hd
  refine .of_dvd ?_ (X_pow_card_sub_X_ne_zero L Fintype.one_lt_card) hd
  rw [← prod_X_sub_C]
  exact .prod fun a _ => .X_sub_C a

variable (L) in
theorem exists_aeval_eq_zero {f : K[X]} (hf : Irreducible f) (h : f.natDegree ∣ finrank K L) : ∃ x : L, aeval x f = 0 := by
  simpa only [eval_map_algebraMap] using (splits_of_natDegree_dvd_finrank L hf h).exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible hf).ne')

variable {E : Type*} [Field E] [Finite E] [Algebra K E]

theorem nonempty_algEquiv_of_finrank_eq (h : finrank K E = finrank K L) : Nonempty (E ≃ₐ[K] L) := by
  have := Fintype.ofFinite E
  have := Fintype.ofFinite L
  obtain ⟨φ⟩ := nonempty_algHom_of_finrank_dvd h.dvd
  exact ⟨.ofBijective φ ((Fintype.bijective_iff_injective_and_card _).2 ⟨φ.toRingHom.injective, by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), Module.card_eq_pow_finrank (K := K) (V := L), h]⟩)⟩

/-- The field with `q` elements embeds in the field with `q ^ n` elements. -/
theorem nonempty_ringHom_of_card_eq_pow {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (h : Fintype.card F = Fintype.card K ^ n) : Nonempty (K →+* F) := by
  obtain ⟨p, _, k, hp, hk⟩ := card' K
  have := Fact.mk hp
  have : CharP F p := charP_of_card_eq_prime_pow (f := k * n) (by rw [h, hk, pow_mul])
  let _ := ZMod.algebra K p
  let _ := ZMod.algebra F p
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), Module.card_eq_pow_finrank (K := ZMod p) (V := K), ← pow_mul] at h
  exact (nonempty_algHom_of_finrank_dvd ⟨n, Nat.pow_right_injective Fintype.one_lt_card h⟩).map AlgHom.toRingHom

variable (K L) in
/-- The solutions of `x ^ q ^ d = x`. If `d` divides the degree of `L`, they are its subfield with `q ^ d` elements. -/
def fixedSubfield (d : ℕ) : IntermediateField K L :=
  (AlgHom.equalizer (frobeniusAlgHom K L ^ d) (AlgHom.id K L)).toIntermediateField fun x hx =>
    (map_inv₀ (frobeniusAlgHom K L ^ d) x).trans (congrArg _ hx)

omit [Finite L] in
theorem mem_fixedSubfield {d : ℕ} {x : L} : x ∈ fixedSubfield K L d ↔ x ^ Fintype.card K ^ d = x := by
  rw [← frobeniusAlgHom_pow_apply]; rfl

theorem natCard_fixedSubfield {d : ℕ} (h : d ∣ finrank K L) : Nat.card (fixedSubfield K L d) = Fintype.card K ^ d := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' h
  obtain ⟨φ⟩ := nonempty_algHom_of_finrank_dvd ((finrank_extensionOfDegree K hd).dvd.trans h)
  let _ := φ.toRingHom.toAlgebra
  rw [← card_extension K hd, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofInjective _ φ.toRingHom.injective)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [mem_fixedSubfield, ← card_extension K hd]
  exact pow_card_eq_self_iff

theorem finrank_fixedSubfield {d : ℕ} (h : d ∣ finrank K L) : finrank K (fixedSubfield K L d) = d :=
  Nat.pow_right_injective (Fintype.one_lt_card (α := K)) (by
    beta_reduce
    rw [← natCard_fixedSubfield h, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank.symm)

end FiniteField
