import BlockCiphers.SumsOfProducts.NumberOnTheForehead.SpansAndSubalgebras

/-! A subalgebra of the functions into a finite field contains every function of finitely many of its members
(`comp_mem`), because it contains the indicators of their values. A vector of functions can be written in binary, as
a vector of idempotents that generates the same subalgebra (`exists_word`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K Ω ι : Type} [Field K] [Fintype K]

open Classical in
/-- The indicator function of the set of points where `v` equals `p`. -/
noncomputable def ind (v : ι → Ω → K) (p : ι → K) : Ω → K := fun x => if (fun i => v i x) = p then 1 else 0

theorem ind_mem [Finite ι] {A : Subalgebra K (Ω → K)} {v : ι → Ω → K} (hv : ∀ i, v i ∈ A) (p : ι → K) :
    ind v p ∈ A := by
  have := Fintype.ofFinite ι
  have eq : ind v p = ∏ i, (1 - (v i - algebraMap K _ (p i)) ^ (Fintype.card K - 1)) := by
    ext x
    simp only [ind, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs with h
    · have : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
      simp [← h, this]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 hi), sub_self]
  exact eq ▸ prod_mem fun i _ => sub_mem (one_mem A) (pow_mem (sub_mem (hv i) (A.algebraMap_mem _)) _)

omit [Fintype K] in
/-- A function of `v` is a linear combination of the indicators, its values being the coefficients. -/
theorem comp_eq_sum_ind [Fintype (ι → K)] (v : ι → Ω → K) (g : (ι → K) → K) :
    (fun x => g fun i => v i x) = ∑ p, g p • ind v p := by
  ext x
  rw [Finset.sum_apply, Fintype.sum_eq_single (fun i => v i x) fun p hp => by simp [ind, hp.symm]]
  simp [ind]

/-- Any function of finitely many members of a subalgebra lies in that subalgebra. -/
theorem comp_mem [Finite ι] {A : Subalgebra K (Ω → K)} {v : ι → Ω → K} (hv : ∀ i, v i ∈ A) (g : (ι → K) → K) :
    (fun x => g fun i => v i x) ∈ A := by
  have := Fintype.ofFinite (ι → K)
  exact comp_eq_sum_ind v g ▸ sum_mem fun p _ => A.smul_mem (ind_mem hv p) _

/-- The value of `v` is guessed. -/
theorem mul_alg_le_iSup [Finite ι] (U : Submodule K (Ω → K)) (v : ι → Ω → K) :
    U * (alg K v).toSubmodule ≤ ⨆ p, (K ∙ ind v p) * U := by
  have := Fintype.ofFinite (ι → K)
  refine mul_alg_le fun u hu l => ?_
  have eq : (l.map v).prod = ∑ p, (l.map p).prod • ind v p := by
    rw [← comp_eq_sum_ind v fun p => (l.map p).prod]
    ext x
    simp [Pi.multiset_prod_apply]
  rw [eq, mul_comm, Finset.sum_mul]
  exact sum_mem fun p _ => Submodule.mem_iSup_of_mem p
    (Submodule.mul_mem_mul (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hu)

/-- The entries of a vector, written in binary digits. -/
theorem exists_word [Fintype ι] {lam V : ℕ} (hK : Fintype.card K ≤ 2 ^ lam) (hV : lam * Fintype.card ι ≤ V)
    (v : ι → Ω → K) : ∃ w : Fin V → Ω → K, (∀ j, IsIdempotentElem (w j) ∧ w j ∈ alg K v) ∧ ∀ i, v i ∈ alg K w := by
  classical
  obtain ⟨code⟩ : Nonempty ((ι → K) ↪ (Fin V → Bool)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hK _).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos hV))
  let bits : (ι → K) → Fin V → K := fun p j => if code p j then 1 else 0
  have hbits : Function.Injective bits := fun p q h => code.injective <| funext fun j => by
    have := congrFun h j
    cases hp : code p j <;> cases hq : code q j <;> simp_all [bits]
  obtain ⟨decode, hdecode⟩ := hbits.hasLeftInverse
  let w : Fin V → Ω → K := fun j x => bits (fun i => v i x) j
  refine ⟨w, fun j => ⟨funext fun x => by simp [w, bits], comp_mem (mem_alg v) (bits · j)⟩, fun i => ?_⟩
  simpa [w, hdecode _] using comp_mem (mem_alg (K := K) w) (decode · i)

end Pke.Keys.Forehead
