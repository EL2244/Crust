import Shared.Algebra.Fields.Defs

/-! The trace of an extension of finite fields takes every value equally often, and every linear functional is
`x ↦ trace (a * x)` for exactly one `a`. -/

noncomputable section

open Finset Polynomial Module

namespace FiniteField

section Linearized
variable {L : Type*} [Field L] {q n : ℕ}

/-- A nonzero linearized polynomial `c₀ x + c₁ x ^ q + ⋯` with `n` terms has at most `q ^ (n - 1)` roots. -/
theorem card_le_of_linearized_eq_zero (hq : 1 < q) {c : Fin n → L} (hc : c ≠ 0) {s : Finset L}
    (h : ∀ x ∈ s, ∑ i, c i * x ^ q ^ (i : ℕ) = 0) : #s ≤ q ^ (n - 1) := by
  refine (card_le_natDegree_of_eval_eq_zero (p := ∑ i : Fin n, monomial (q ^ (i : ℕ)) (c i)) (fun k => hc ?_)
    (by simpa only [eval_finsetSum, eval_monomial] using h)).trans
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  funext j
  simpa [finsetSum_coeff, coeff_monomial, (Nat.pow_right_injective hq).eq_iff, Fin.val_inj]
    using congrArg (coeff · (q ^ (j : ℕ))) k

variable {K : Type*} [Field K] [Fintype K] [Algebra K L]

/-- The Moore matrix of linearly independent elements is invertible. -/
theorem exists_mul_moore_eq_one {b : Fin n → L} (hb : LinearIndependent K b) :
    ∃ N : Matrix (Fin n) (Fin n) L, N * Matrix.of (fun i j : Fin n => b j ^ Fintype.card K ^ (i : ℕ)) = 1 := by
  classical
  set M := Matrix.of fun i j : Fin n => b j ^ Fintype.card K ^ (i : ℕ)
  have hinj : Function.Injective M.vecMulLinear := (injective_iff_map_eq_zero _).2 fun c hc => by
    by_contra h0
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 h0
    have hb' : Function.Injective fun a : Fin n → K => ∑ j, a j • b j := fun a a' e => funext fun j =>
      sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hb (a - a') (by
        simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]; exact sub_eq_zero.2 e) j)
    have h := card_le_of_linearized_eq_zero (Fintype.one_lt_card (α := K)) h0
      (s := univ.image fun a : Fin n → K => ∑ j, a j • b j) (forall_mem_image.2 fun a _ => by
        simp only [sum_pow_card_pow, _root_.smul_pow, pow_card_pow, mul_sum, mul_smul_comm]
        rw [sum_comm]
        exact sum_eq_zero fun j _ => by rw [← Finset.smul_sum]; exact smul_eq_zero_of_right _ (congrFun hc j))
    rw [card_image_of_injective _ hb', card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact not_lt.2 h (Nat.pow_lt_pow_right Fintype.one_lt_card (by have := i₀.2; omega))
  choose N hN using fun i => LinearMap.surjective_of_injective hinj ((1 : Matrix (Fin n) (Fin n) L) i)
  exact ⟨Matrix.of N, funext hN⟩

end Linearized

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]

theorem pow_card_pow_finrank (x : L) : x ^ Fintype.card K ^ finrank K L = x := by
  rw [← Module.card_eq_pow_finrank, pow_card]

theorem trace_pow_card_pow (x : L) (k : ℕ) : Algebra.trace K L (x ^ Fintype.card K ^ k) = Algebra.trace K L x := by
  refine (algebraMap K L).injective ?_
  rw [← pow_card_pow k (Algebra.trace K L x), map_pow (algebraMap K L), algebraMap_trace_eq_sum_pow, algebraMap_trace_eq_sum_pow,
    sum_pow_card_pow]
  exact sum_congr rfl fun i _ => pow_right_comm _ _ _

theorem algebraTrace_pow_card (x : L) : Algebra.trace K L (x ^ Fintype.card K) = Algebra.trace K L x := by
  simpa only [pow_one] using trace_pow_card_pow K L x 1

theorem exists_trace_eq_one : ∃ x : L, Algebra.trace K L x = 1 := Algebra.trace_surjective K L 1

variable {L} in
/-- The trace form is nondegenerate. -/
theorem exists_trace_mul_eq {a : L} (ha : a ≠ 0) (c : K) : ∃ b : L, Algebra.trace K L (a * b) = c :=
  let ⟨x, hx⟩ := Algebra.trace_surjective K L c
  ⟨a⁻¹ * x, by rwa [mul_inv_cancel_left₀ ha]⟩

variable {L} in
theorem eq_of_forall_trace_mul_eq {a a' : L} (h : ∀ x, Algebra.trace K L (a * x) = Algebra.trace K L (a' * x)) : a = a' := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_trace_mul_eq K (sub_ne_zero.2 hne) 1
  rw [sub_mul, map_sub, h, sub_self] at hb
  exact zero_ne_one hb

variable {K L} in
/-- Every linear functional is `x ↦ trace (a * x)` for some `a`. -/
theorem exists_forall_eq_trace_mul (f : L →ₗ[K] K) : ∃ a : L, ∀ x, f x = Algebra.trace K L (a * x) := by
  obtain ⟨a, rfl⟩ := ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).surjective f
  exact ⟨a, fun _ => rfl⟩

variable {K L} in
/-- Every basis has a dual basis, against which the trace reads off coordinates. -/
theorem exists_traceDual {ι : Type*} (b : Basis ι K L) : ∃ b' : ι → L, ∀ i x, b.repr x i = Algebra.trace K L (b' i * x) := by
  choose b' h using fun i => exists_forall_eq_trace_mul (b.coord i)
  exact ⟨b', h⟩

theorem finrank_ker_trace : finrank K (LinearMap.ker (Algebra.trace K L)) = finrank K L - 1 := by
  have := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [LinearMap.range_eq_top.2 (Algebra.trace_surjective K L), finrank_top, Module.finrank_self] at this
  omega

/-- The trace takes every value equally often. -/
theorem card_trace_eq [DecidableEq K] (c : K) :
    #{x : L | Algebra.trace K L x = c} = Fintype.card K ^ (finrank K L - 1) := by
  obtain ⟨y, rfl⟩ := Algebra.trace_surjective K L c
  rw [← finrank_ker_trace, ← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.subRight y).subtypeEquiv fun x => by simp [sub_eq_zero])

/-- The elements of trace zero are those of the form `y ^ q - y` (the additive form of Hilbert's Theorem 90). -/
theorem trace_eq_zero_iff (x : L) : Algebra.trace K L x = 0 ↔ ∃ y : L, y ^ Fintype.card K - y = x := by
  let φ : L →ₗ[K] L := (frobeniusAlgHom K L).toLinearMap - LinearMap.id
  have hker : LinearMap.ker φ = LinearMap.range (Algebra.linearMap K L) :=
    Submodule.ext fun y => sub_eq_zero.trans pow_card_eq_self_iff
  have hrange : LinearMap.range φ = LinearMap.ker (Algebra.trace K L) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (algebraTrace_pow_card K L y))
    · have := LinearMap.finrank_range_add_finrank_ker φ
      rw [hker, LinearMap.finrank_range_of_inj (f := Algebra.linearMap K L) (algebraMap K L).injective,
        Module.finrank_self] at this
      rw [finrank_ker_trace]
      omega
  exact (SetLike.ext_iff.1 hrange x).symm

end FiniteField
