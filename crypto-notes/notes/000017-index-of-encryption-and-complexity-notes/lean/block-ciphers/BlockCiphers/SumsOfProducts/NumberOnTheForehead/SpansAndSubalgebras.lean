import Mathlib
import Foundations.Extra

/-! For a family of elements of a commutative algebra, `lin` is its span, `aff` its span together with 1, and `alg`
the subalgebra it generates. Lemmas give inclusions between products and powers of these spaces. In particular,
products of at most `e` entries span the `e`-th power of `aff` (`mul_aff_pow_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable (K : Type) {R ι : Type} [Field K] [CommRing R] [Algebra K R]

/-- The subspace spanned by the entries of `v`. -/
def lin (v : ι → R) : Submodule K R := Submodule.span K (Set.range v)

/-- The subspace spanned by `1` together with the entries of `v`. -/
def aff (v : ι → R) : Submodule K R := 1 ⊔ lin K v

/-- The subalgebra of polynomial expressions in the entries of `v`. -/
def alg (v : ι → R) : Subalgebra K R := Algebra.adjoin K (Set.range v)

variable {K} {v : ι → R} {U W : Submodule K R} {A : Subalgebra K R} {e e' : ℕ}

theorem mem_lin (v : ι → R) (i : ι) : v i ∈ lin K v := Submodule.subset_span ⟨i, rfl⟩

theorem lin_le : lin K v ≤ W ↔ ∀ i, v i ∈ W := by simp [lin, Submodule.span_le, Set.range_subset_iff]

theorem one_le_aff (v : ι → R) : 1 ≤ aff K v := le_sup_left

theorem mem_aff (v : ι → R) (i : ι) : v i ∈ aff K v := (le_sup_right : lin K v ≤ aff K v) (mem_lin v i)

theorem aff_le : aff K v ≤ W ↔ 1 ≤ W ∧ ∀ i, v i ∈ W := by rw [aff, sup_le_iff, lin_le]

theorem mem_alg (v : ι → R) (i : ι) : v i ∈ alg K v := Algebra.subset_adjoin ⟨i, rfl⟩

theorem alg_le : alg K v ≤ A ↔ ∀ i, v i ∈ A := by simp [alg, Algebra.adjoin_le_iff, Set.range_subset_iff]

theorem aff_pow_mono (v : ι → R) (h : e ≤ e') : aff K v ^ e ≤ aff K v ^ e' := pow_le_pow_right' (one_le_aff v) h

theorem prod_mem_aff_pow {l : Multiset ι} (h : l.card ≤ e) : (l.map v).prod ∈ aff K v ^ e := by
  refine aff_pow_mono v h ?_
  clear h
  induction l using Multiset.induction with
  | empty => exact Submodule.one_le.1 (pow_zero _).ge
  | cons i l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Submodule.mul_mem_mul (mem_aff v i) ih

theorem one_le_toSubmodule (A : Subalgebra K R) : 1 ≤ A.toSubmodule := Submodule.one_le.2 A.one_mem

theorem mul_le_toSubmodule (hU : U ≤ A.toSubmodule) (hW : W ≤ A.toSubmodule) : U * W ≤ A.toSubmodule :=
  Submodule.mul_le.2 fun _ hu _ hw => A.mul_mem (hU hu) (hW hw)

theorem pow_le_toSubmodule (hU : U ≤ A.toSubmodule) (e : ℕ) : U ^ e ≤ A.toSubmodule := by
  induction e with
  | zero => exact (pow_zero U).trans_le (one_le_toSubmodule A)
  | succ e ih => exact (pow_succ U e).trans_le (mul_le_toSubmodule ih hU)

theorem prod_le_toSubmodule {κ : Type} {s : Finset κ} {U : κ → Submodule K R} (h : ∀ k ∈ s, U k ≤ A.toSubmodule) :
    ∏ k ∈ s, U k ≤ A.toSubmodule :=
  Finset.prod_induction _ (· ≤ A.toSubmodule) (fun _ _ => mul_le_toSubmodule) (one_le_toSubmodule A) h

theorem aff_pow_le_toSubmodule (h : ∀ i, v i ∈ A) (e : ℕ) : aff K v ^ e ≤ A.toSubmodule :=
  pow_le_toSubmodule (aff_le.2 ⟨one_le_toSubmodule A, h⟩) e

theorem mul_lin_le : U * lin K v ≤ W ↔ ∀ u ∈ U, ∀ i, u * v i ∈ W := by
  rw [mul_comm, ← Submodule.le_div_iff_mul_le, lin_le]
  simp only [Submodule.mem_div_iff_forall_mul_mem, mul_comm (v _)]
  exact ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

theorem mul_aff_le : U * aff K v ≤ W ↔ U ≤ W ∧ ∀ u ∈ U, ∀ i, u * v i ∈ W := by
  rw [aff, Submodule.mul_sup, mul_one, sup_le_iff, mul_lin_le]

theorem lin_mul_lin_le {κ : Type} {w : κ → R} : lin K v * lin K w ≤ W ↔ ∀ i j, v i * w j ∈ W := by
  simp [lin, Submodule.span_mul_span, Submodule.span_le, Set.mul_subset_iff]

theorem lin_init_sup {p : ℕ} (v : Fin (p + 1) → R) : lin K (Fin.init v) ⊔ (K ∙ v (Fin.last p)) = lin K v := by
  conv_rhs => rw [← Fin.snoc_init_self v, lin, Fin.range_snoc, Submodule.span_insert, sup_comm]
  rfl

theorem lin_cons_one {p : ℕ} (v : Fin p → R) : lin K (Fin.cons 1 v : Fin (p + 1) → R) = aff K v := by
  rw [lin, Fin.range_cons, Submodule.span_insert, ← Submodule.one_eq_span]
  rfl

theorem mul_le_toSubmodule_mul {X : Submodule K R} (hU : U ≤ A.toSubmodule) (hX : X ≤ A.toSubmodule * W) :
    U * X ≤ A.toSubmodule * W :=
  (mul_le_mul' hU hX).trans ((mul_assoc ..).symm.trans_le (mul_le_mul' (mul_le_toSubmodule le_rfl le_rfl) le_rfl))

theorem pow_le_toSubmodule_mul_pow (h : U ≤ A.toSubmodule * W) (e : ℕ) : U ^ e ≤ A.toSubmodule * W ^ e :=
  (pow_le_pow_left' h e).trans ((mul_pow ..).trans_le (mul_le_mul' (pow_le_toSubmodule le_rfl e) le_rfl))

/-- A power of a sum of two spaces, expanded binomially. -/
theorem mul_sup_pow_le {X Y : Submodule K R} (h : ∀ i j, i + j = e → U * X ^ i * Y ^ j ≤ W) : U * (X ⊔ Y) ^ e ≤ W := by
  induction e generalizing U with
  | zero => simpa using h 0 0 rfl
  | succ e ih =>
    rw [pow_succ', ← mul_assoc, Submodule.mul_sup, Submodule.sup_mul, sup_le_iff]
    exact ⟨ih fun i j hij => by simpa only [pow_succ', mul_assoc] using h (i + 1) j (by omega),
      ih fun i j hij => by simpa only [pow_succ', mul_assoc, mul_left_comm] using h i (j + 1) (by omega)⟩

/-- The product of finitely many subalgebras, taken as subspaces, equals the subalgebra they generate. -/
theorem prod_toSubmodule {κ : Type} (s : Finset κ) (A : κ → Subalgebra K R) :
    ∏ k ∈ s, (A k).toSubmodule = (⨆ k ∈ s, A k).toSubmodule := by
  classical
  induction s using Finset.induction with
  | empty => simp [Algebra.toSubmodule_bot]
  | insert k s hk ih => rw [Finset.prod_insert hk, ih, Finset.iSup_insert, Subalgebra.mul_toSubmodule]

/-- Products of at most `e` entries of `v` span the power `aff v ^ e`. -/
theorem mul_aff_pow_le (h : ∀ u ∈ U, ∀ l : Multiset ι, l.card ≤ e → u * (l.map v).prod ∈ W) : U * aff K v ^ e ≤ W := by
  induction e generalizing W with
  | zero => exact (mul_one U).trans_le fun u hu => by simpa using h u hu 0 le_rfl
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, mul_aff_le]
    refine ⟨ih fun u hu l hl => h u hu l (by omega), fun x hx i => ?_⟩
    refine ih (W := W.comap (LinearMap.mulRight K (v i))) (fun u hu l hl => ?_) hx
    simpa [mul_assoc, mul_comm (v i)] using h u hu (i ::ₘ l) (by simpa using hl)

/-- Products of entries of `v` span the polynomials in `v`. -/
theorem mul_alg_le (h : ∀ u ∈ U, ∀ l : Multiset ι, u * (l.map v).prod ∈ W) : U * (alg K v).toSubmodule ≤ W := by
  have hprod : ∀ x ∈ Submonoid.closure (Set.range v), ∃ l : Multiset ι, (l.map v).prod = x := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact hx.elim fun i hi => ⟨{i}, by simpa using hi⟩
    | one => exact ⟨0, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨l', rfl⟩ := hy
      exact ⟨l + l', by simp⟩
  refine (mul_le_mul_right (?_ : _ ≤ lin K fun l : Multiset ι => (l.map v).prod) U).trans (mul_lin_le.2 h)
  rw [alg, Algebra.adjoin_eq_span]
  exact Submodule.span_mono hprod

/-- When the entries are idempotent, products of distinct entries already span the polynomials in them. -/
theorem mul_alg_le_of_idempotent (hv : ∀ i, IsIdempotentElem (v i))
    (h : ∀ u ∈ U, ∀ s : Finset ι, u * ∏ i ∈ s, v i ∈ W) : U * (alg K v).toSubmodule ≤ W := by
  classical
  refine mul_alg_le fun u hu l => ?_
  rw [Finset.prod_multiset_map_count, Finset.prod_congr rfl fun i hi =>
    (hv i).pow_eq (Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 hi))]
  exact h u hu _

end Pke.Keys.Forehead
