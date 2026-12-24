import Shared.LinearAlgebra.Projections
import Shared.LinearAlgebra.OperatorNorm

/-! # The eigenvalues in order

`A.nthEigenvalue k`, for `k` below the dimension, is the `k`-th largest eigenvalue of the Hermitian matrix `A`, counting
from `0`. This file has the Courant-Fischer characterization and its consequences: the inequalities of Weyl, Cauchy and
Ky Fan, and the usual description of the second eigenvalue. -/

noncomputable section

open scoped ComplexOrder MatrixOrder
open RCLike (re)
open Module (finrank)
open Finset (univ)

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {A B U : Matrix n n 𝕜}
  {d : n → ℝ} {c : ℝ} {j k : ℕ}

/-! ## Sorting -/

theorem IsHermitian.nthEigenvalue_eq_eigenvalues₀ (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    A.nthEigenvalue k = hA.eigenvalues₀ k :=
  dite_eq_left ⟨hA, k.2⟩

theorem nthEigenvalue_of_card_le (A : Matrix n n 𝕜) (h : Fintype.card n ≤ k) : A.nthEigenvalue k = 0 :=
  dite_eq_right fun h' => h.not_gt h'.2

theorem nthEigenvalue_anti (A : Matrix n n 𝕜) (h : j ≤ k) (hk : k < Fintype.card n) :
    A.nthEigenvalue k ≤ A.nthEigenvalue j := by
  by_cases hA : A.IsHermitian
  · rw [hA.nthEigenvalue_eq_eigenvalues₀ ⟨k, hk⟩, hA.nthEigenvalue_eq_eigenvalues₀ ⟨j, h.trans_lt hk⟩]
    exact hA.eigenvalues₀_antitone h
  · simp [nthEigenvalue, hA]

theorem IsHermitian.sum_range_nthEigenvalue (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ k ∈ Finset.range (Fintype.card n), f (A.nthEigenvalue k) = ∑ i, f (hA.eigenvalues i) := by
  simp only [Finset.sum_range, hA.nthEigenvalue_eq_eigenvalues₀]
  exact (Equiv.sum_comp _ fun k => f (hA.eigenvalues₀ k)).symm

/-- The sorted eigenvalues are a rearrangement of the diagonal of any diagonalization. -/
theorem IsDiagonalization.exists_equiv_nthEigenvalue (h : A.IsDiagonalization U d) :
    ∃ σ : Fin (Fintype.card n) ≃ n, ∀ k, d (σ k) = A.nthEigenvalue k := by
  refine ⟨Equiv.ofFiberEquiv (f := fun k => A.nthEigenvalue k.1) (g := d) fun c => Fintype.equivOfCardEq ?_,
    Equiv.ofFiberEquiv_map _⟩
  have := (h.isHermitian.sum_range_nthEigenvalue fun x => if x = c then 1 else 0).trans
    (h.sum_eigenvalues fun x => if x = c then 1 else 0)
  rw [Finset.sum_range, Finset.sum_boole, Finset.sum_boole] at this
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact_mod_cast this

private theorem lt_card_iff {N : ℕ} (σ : Fin N ≃ n) (hd : Antitone fun k => d (σ k)) (p : ℝ → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≤ y → p x → p y) (k : Fin N) : p (d (σ k)) ↔ k < (univ.filter fun i => p (d i)).card := by
  rw [← Finset.card_equiv σ (s := univ.filter fun j => p (d (σ j))) (by simp)]
  refine ⟨fun h => ?_, fun h => not_not.1 fun hn => h.not_ge ?_⟩
  · exact (Fin.card_Iic k).ge.trans (Finset.card_le_card fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hp _ _ (hd (Finset.mem_Iic.1 hj)) h⟩)
  · exact (Finset.card_le_card fun j hj => Finset.mem_Iio.2 (not_le.1 fun l =>
      hn (hp _ _ (hd l) (Finset.mem_filter.1 hj).2))).trans (Fin.card_Iio k).le

namespace IsDiagonalization

private theorem nth_iff (h : A.IsDiagonalization U d) (p : ℝ → Prop) [DecidablePred p] (hp : ∀ x y, x ≤ y → p x → p y)
    (hk : k < Fintype.card n) : p (A.nthEigenvalue k) ↔ k < (univ.filter fun i => p (d i)).card := by
  obtain ⟨σ, e⟩ := h.exists_equiv_nthEigenvalue
  simpa only [e] using lt_card_iff (d := d) σ (fun a b l => by simpa only [e] using A.nthEigenvalue_anti l b.2) p hp ⟨k, hk⟩

theorem le_nthEigenvalue_iff (h : A.IsDiagonalization U d) (hk : k < Fintype.card n) :
    c ≤ A.nthEigenvalue k ↔ k < (univ.filter fun i => c ≤ d i).card :=
  h.nth_iff (c ≤ ·) (fun _ _ a b => b.trans a) hk

theorem nthEigenvalue_le_iff (h : A.IsDiagonalization U d) (hk : k < Fintype.card n) :
    A.nthEigenvalue k ≤ c ↔ (univ.filter fun i => c < d i).card ≤ k := by
  simpa only [not_lt] using (h.nth_iff (c < ·) (fun _ _ a b => b.trans_le a) hk).not

/-- Any decreasing arrangement of the diagonal gives the sorted eigenvalues. -/
theorem nthEigenvalue_eq (h : A.IsDiagonalization U d) {N : ℕ} (σ : Fin N ≃ n) (hd : Antitone fun k => d (σ k))
    (k : Fin N) : A.nthEigenvalue k = d (σ k) :=
  eq_of_forall_le_iff fun c => (h.le_nthEigenvalue_iff (by rw [← Fintype.card_congr σ, Fintype.card_fin]; exact k.2)).trans
    (lt_card_iff σ hd (c ≤ ·) (fun _ _ a b => b.trans a) k).symm

/-- A function that increases on the eigenvalues keeps their order. -/
theorem nthEigenvalue_map (h : A.IsDiagonalization U d) (f : ℝ → ℝ) {V : Matrix n n 𝕜}
    (h' : B.IsDiagonalization V fun i => f (d i)) (hf : ∀ i j, d i ≤ d j → f (d i) ≤ f (d j)) (hk : k < Fintype.card n) :
    B.nthEigenvalue k = f (A.nthEigenvalue k) := by
  obtain ⟨σ, e⟩ := h.exists_equiv_nthEigenvalue
  simpa only [e] using
    h'.nthEigenvalue_eq σ (fun a b l => hf _ _ (by simpa only [e] using A.nthEigenvalue_anti l b.2)) ⟨k, hk⟩

private theorem exists_submodule (U : Matrix n n 𝕜) (s : Finset n) :
    ∃ V : Submodule 𝕜 (n → 𝕜), Fintype.card n ≤ finrank 𝕜 V + s.card ∧ ∀ v ∈ V, ∀ i ∈ s, (Uᴴ *ᵥ v) i = 0 := by
  let M : Matrix s n 𝕜 := of fun i => Uᴴ i
  refine ⟨LinearMap.ker M.mulVecLin, ?_, fun v hv i hi => congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩⟩
  rw [← M.rank_add_finrank_ker, add_comm]
  exact Nat.add_le_add_left (M.rank_le_card_height.trans_eq (Fintype.card_coe s)) _

/-- The form is at most `c` on vectors orthogonal to the eigenvectors whose eigenvalues exceed `c`. -/
theorem re_dotProduct_le (h : A.IsDiagonalization U d) {v : n → 𝕜} (hv : ∀ i, c < d i → (Uᴴ *ᵥ v) i = 0) :
    re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2 := by
  rw [h.re_dotProduct_mulVec_eq, l2Norm_sq, ← h.sum_norm_sq v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain l | l := lt_or_ge c (d i)
  · rw [hv i l]; simp
  · exact mul_le_mul_of_nonneg_right l (sq_nonneg _)

theorem le_re_dotProduct (h : A.IsDiagonalization U d) {v : n → 𝕜} (hv : ∀ i, d i < c → (Uᴴ *ᵥ v) i = 0) :
    c * l2Norm v ^ 2 ≤ re (star v ⬝ᵥ A *ᵥ v) := by
  simpa only [neg_mulVec, dotProduct_neg, map_neg, _root_.neg_mul, neg_le_neg_iff] using
    h.neg.re_dotProduct_le (c := -c) fun i l => hv i (neg_lt_neg_iff.1 l)

end IsDiagonalization

namespace IsHermitian

variable (hA : A.IsHermitian)
include hA

theorem exists_eigenvalues_eq_nthEigenvalue (hk : k < Fintype.card n) : ∃ i, hA.eigenvalues i = A.nthEigenvalue k :=
  hA.isDiagonalization.exists_equiv_nthEigenvalue.elim fun _ e => ⟨_, e ⟨k, hk⟩⟩

theorem exists_nthEigenvalue_eq (i : n) : ∃ k < Fintype.card n, A.nthEigenvalue k = hA.eigenvalues i := by
  obtain ⟨σ, e⟩ := hA.isDiagonalization.exists_equiv_nthEigenvalue
  exact ⟨_, (σ.symm i).2, by rw [← e, σ.apply_symm_apply]⟩

theorem exists_eigenvector_nthEigenvalue (hk : k < Fintype.card n) :
    ∃ v, l2Norm v = 1 ∧ A *ᵥ v = A.nthEigenvalue k • v ∧ re (star v ⬝ᵥ A *ᵥ v) = A.nthEigenvalue k := by
  obtain ⟨i, e⟩ := hA.exists_eigenvalues_eq_nthEigenvalue hk
  have h := hA.isDiagonalization
  exact e ▸ ⟨_, l2Norm_eq_one_iff.2 (h.star_col_dotProduct_self i), h.mulVec_col i, h.re_col_dotProduct_mulVec i⟩

theorem eigenvalues_le_nthEigenvalue_zero (i : n) : hA.eigenvalues i ≤ A.nthEigenvalue 0 := by
  obtain ⟨k, hk, e⟩ := hA.exists_nthEigenvalue_eq i
  exact e ▸ A.nthEigenvalue_anti k.zero_le hk

theorem nthEigenvalue_last_le_eigenvalues (i : n) : A.nthEigenvalue (Fintype.card n - 1) ≤ hA.eigenvalues i := by
  obtain ⟨k, hk, e⟩ := hA.exists_nthEigenvalue_eq i
  exact e ▸ A.nthEigenvalue_anti (by omega) (by omega)

theorem nthEigenvalue_cfc {f : ℝ → ℝ} (hf : Monotone f) (hk : k < Fintype.card n) :
    (cfc f A).nthEigenvalue k = f (A.nthEigenvalue k) :=
  hA.isDiagonalization.nthEigenvalue_map f (hA.isDiagonalization_cfc f) (fun _ _ l => hf l) hk

theorem nthEigenvalue_smul (hc : 0 ≤ c) (hk : k < Fintype.card n) : (c • A).nthEigenvalue k = c * A.nthEigenvalue k :=
  hA.isDiagonalization.nthEigenvalue_map (c * ·) (hA.isDiagonalization.smul c)
    (fun _ _ l => mul_le_mul_of_nonneg_left l hc) hk

theorem nthEigenvalue_add_smul_one (c : ℝ) (hk : k < Fintype.card n) :
    (A + c • 1).nthEigenvalue k = A.nthEigenvalue k + c :=
  have h := hA.isDiagonalization
  h.nthEigenvalue_map (· + c) (h.add (isDiagonalization_smul_one h.1 c)) (fun _ _ l => add_le_add l le_rfl) hk

theorem nthEigenvalue_neg (hk : k < Fintype.card n) :
    (-A).nthEigenvalue k = -A.nthEigenvalue (Fintype.card n - (k + 1)) := by
  obtain ⟨σ, e⟩ := hA.isDiagonalization.exists_equiv_nthEigenvalue
  refine (hA.isDiagonalization.neg.nthEigenvalue_eq (Fin.revPerm.trans σ) (fun a b l => neg_le_neg ?_) ⟨k, hk⟩).trans
    (congrArg (-·) (e _))
  exact (e a.rev).trans_le ((A.nthEigenvalue_anti (Fin.rev_le_rev.2 l) a.rev.2).trans (e b.rev).ge)

/-! ## Rayleigh quotients -/

theorem re_dotProduct_le_nthEigenvalue_zero (v : n → 𝕜) : re (star v ⬝ᵥ A *ᵥ v) ≤ A.nthEigenvalue 0 * l2Norm v ^ 2 :=
  hA.isDiagonalization.re_dotProduct_le fun i l => (l.not_ge (hA.eigenvalues_le_nthEigenvalue_zero i)).elim

theorem nthEigenvalue_last_le_re_dotProduct (v : n → 𝕜) :
    A.nthEigenvalue (Fintype.card n - 1) * l2Norm v ^ 2 ≤ re (star v ⬝ᵥ A *ᵥ v) :=
  hA.isDiagonalization.le_re_dotProduct fun i l => (l.not_ge (hA.nthEigenvalue_last_le_eigenvalues i)).elim

private theorem upper (hk : k < Fintype.card n) (h : c ≤ A.nthEigenvalue k) :
    ∃ V : Submodule 𝕜 (n → 𝕜), k < finrank 𝕜 V ∧ ∀ v ∈ V, c * l2Norm v ^ 2 ≤ re (star v ⬝ᵥ A *ᵥ v) := by
  obtain ⟨V, hV, z⟩ := IsDiagonalization.exists_submodule hA.eigenvectors (univ.filter fun i => c ≤ hA.eigenvalues i)ᶜ
  refine ⟨V, ?_, fun v hv => hA.isDiagonalization.le_re_dotProduct fun i l => z v hv i (by simpa using l)⟩
  rw [hA.isDiagonalization.le_nthEigenvalue_iff hk] at h
  rw [Finset.card_compl] at hV
  omega

private theorem lower (hk : k < Fintype.card n) (h : A.nthEigenvalue k ≤ c) : ∃ V : Submodule 𝕜 (n → 𝕜),
    Fintype.card n ≤ finrank 𝕜 V + k ∧ ∀ v ∈ V, re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2 := by
  obtain ⟨V, hV, z⟩ := IsDiagonalization.exists_submodule hA.eigenvectors (univ.filter fun i => c < hA.eigenvalues i)
  exact ⟨V, hV.trans (Nat.add_le_add_left ((hA.isDiagonalization.nthEigenvalue_le_iff hk).1 h) _),
    fun v hv => hA.isDiagonalization.re_dotProduct_le fun i l => z v hv i (by simpa using l)⟩

omit hA in
private theorem meet {V W : Submodule 𝕜 (n → 𝕜)} {a b : ℝ} {q : (n → 𝕜) → ℝ} (hV : k < finrank 𝕜 V)
    (hW : Fintype.card n ≤ finrank 𝕜 W + k) (ha : ∀ v ∈ V, a * l2Norm v ^ 2 ≤ q v) (hb : ∀ v ∈ W, q v ≤ b * l2Norm v ^ 2) :
    a ≤ b := by
  obtain ⟨v, h₁, h₂, h0⟩ := Submodule.exists_mem_ne_zero_of_finrank_lt_add (S := V) (T := W) (by
    rw [Module.finrank_fintype_fun_eq_card]; omega)
  exact le_of_mul_le_mul_right ((ha v h₁).trans (hb v h₂)) (pow_pos (l2Norm_pos.2 h0) 2)

/-- **Courant-Fischer**, the max-min form: `λₖ ≥ c` if and only if the Rayleigh quotient is at least `c` on a subspace of
dimension more than `k`. -/
theorem le_nthEigenvalue_iff (hk : k < Fintype.card n) : c ≤ A.nthEigenvalue k ↔
    ∃ V : Submodule 𝕜 (n → 𝕜), k < finrank 𝕜 V ∧ ∀ v ∈ V, c * l2Norm v ^ 2 ≤ re (star v ⬝ᵥ A *ᵥ v) :=
  ⟨hA.upper hk, fun ⟨_, hV, h⟩ => (hA.lower hk le_rfl).elim fun _ h' => meet hV h'.1 h h'.2⟩

/-- **Courant-Fischer**, the min-max form: `λₖ ≤ c` if and only if the Rayleigh quotient is at most `c` on a subspace of
codimension at most `k`. -/
theorem nthEigenvalue_le_iff (hk : k < Fintype.card n) : A.nthEigenvalue k ≤ c ↔ ∃ V : Submodule 𝕜 (n → 𝕜),
    Fintype.card n ≤ finrank 𝕜 V + k ∧ ∀ v ∈ V, re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2 :=
  ⟨hA.lower hk, fun ⟨_, hV, h⟩ => (hA.upper hk le_rfl).elim fun _ h' => meet h'.1 hV h'.2 h⟩

/-- A bound on the form under `k` linear constraints bounds `λₖ`. -/
theorem nthEigenvalue_le_of_ker {l : Type*} (M : Matrix l n 𝕜) (hM : M.rank ≤ k) (hk : k < Fintype.card n)
    (h : ∀ v, M *ᵥ v = 0 → re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2) : A.nthEigenvalue k ≤ c :=
  (hA.nthEigenvalue_le_iff hk).2 ⟨LinearMap.ker M.mulVecLin,
    by rw [← M.rank_add_finrank_ker, add_comm]; exact Nat.add_le_add_left hM _, fun v hv => h v (LinearMap.mem_ker.1 hv)⟩

/-- The second eigenvalue is at most any bound on the form orthogonally to one vector. -/
theorem nthEigenvalue_one_le (hn : 1 < Fintype.card n) (u : n → 𝕜)
    (h : ∀ v, star u ⬝ᵥ v = 0 → re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2) : A.nthEigenvalue 1 ≤ c :=
  hA.nthEigenvalue_le_of_ker (of fun _ : Unit => star u) (rank_le_card_height _) hn fun v hv => h v (congrFun hv ())

/-- The second eigenvalue bounds the form orthogonally to an eigenvector of the largest eigenvalue. -/
theorem re_dotProduct_le_nthEigenvalue_one {u v : n → 𝕜} (h0 : u ≠ 0) (hu : A *ᵥ u = A.nthEigenvalue 0 • u)
    (hv : star u ⬝ᵥ v = 0) : re (star v ⬝ᵥ A *ᵥ v) ≤ A.nthEigenvalue 1 * l2Norm v ^ 2 := by
  obtain ⟨U, d, h⟩ : ∃ U d, A.IsDiagonalization U d := ⟨_, _, hA.isDiagonalization⟩
  obtain ⟨σ, e⟩ := h.exists_equiv_nthEigenvalue
  have top (a) (ha : A.nthEigenvalue 1 < d (σ a)) : a.1 = 0 :=
    not_not.1 fun l => ha.not_ge (e a ▸ A.nthEigenvalue_anti (Nat.pos_of_ne_zero l) a.2)
  refine h.re_dotProduct_le (σ.surjective.forall.2 fun a ha => ?_)
  have supp (i) (hi : (Uᴴ *ᵥ u) i ≠ 0) : i = σ a := by
    obtain ⟨b, rfl⟩ := σ.surjective i
    have : d (σ b) = d (σ a) := RCLike.ofReal_injective (K := 𝕜) <| mul_right_cancel₀ hi <| by
      rw [← mulVec_diagonal (fun i => (d i : 𝕜)), mulVec_mulVec, ← h.conjTranspose_mul_eq, ← mulVec_mulVec, hu,
        mulVec_smul, e a, top a ha, ← RCLike.real_smul_eq_coe_mul]
      rfl
    exact congrArg σ (Fin.ext ((top b (this ▸ ha)).trans (top a ha).symm))
  obtain ⟨i, hi⟩ := h.exists_coeff_ne_zero h0
  have : star (Uᴴ *ᵥ u) ⬝ᵥ Uᴴ *ᵥ v = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_conjTranspose, h.mul_conjTranspose_self, one_mulVec, hv]
  rw [dotProduct, Finset.sum_eq_single_of_mem (σ a) (Finset.mem_univ _) fun j _ hj => by
    rw [Pi.star_apply, not_not.1 (mt (supp j) hj), star_zero, zero_mul]] at this
  exact (mul_eq_zero.1 this).resolve_left (star_ne_zero.2 (supp i hi ▸ hi))

/-! ## Perturbation and interlacing -/

/-- **Weyl's inequality.** -/
theorem nthEigenvalue_add_le (hB : B.IsHermitian) (h : j + k < Fintype.card n) :
    (A + B).nthEigenvalue (j + k) ≤ A.nthEigenvalue j + B.nthEigenvalue k := by
  obtain ⟨V, hV, a⟩ := hA.lower (k := j) (by omega) le_rfl
  obtain ⟨W, hW, b⟩ := hB.lower (k := k) (by omega) le_rfl
  refine ((hA.add hB).nthEigenvalue_le_iff h).2 ⟨V ⊓ W, ?_, fun v hv => ?_⟩
  · have := V.finrank_add_finrank_le_finrank_inf_add W
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  · rw [add_mulVec, dotProduct_add, map_add, add_mul]
    exact add_le_add (a v hv.1) (b v hv.2)

theorem nthEigenvalue_mono (h : A ≤ B) (hk : k < Fintype.card n) : A.nthEigenvalue k ≤ B.nthEigenvalue k := by
  obtain ⟨V, hV, a⟩ := hA.upper hk le_rfl
  exact ((hA.of_le h).le_nthEigenvalue_iff hk).2 ⟨V, hV, fun v hv => (a v hv).trans (re_dotProduct_le_of_le h v)⟩

/-- A perturbation moves no eigenvalue by more than its operator norm. -/
theorem abs_nthEigenvalue_sub_le (hB : B.IsHermitian) (hk : k < Fintype.card n) :
    |A.nthEigenvalue k - B.nthEigenvalue k| ≤ (A - B).opNorm := by
  have key {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
      A.nthEigenvalue k - B.nthEigenvalue k ≤ (A - B).opNorm := by
    rw [sub_le_iff_le_add', ← hB.nthEigenvalue_add_smul_one _ hk]
    exact hA.nthEigenvalue_mono (sub_le_iff_le_add'.1 (hA.sub hB).le_opNorm_smul_one) hk
  exact abs_sub_le_iff.2 ⟨key hA hB, by rw [← neg_sub B A, opNorm_neg]; exact key hB hA⟩

/-- **Cauchy's interlacing theorem**, the upper bound, for the compression by an isometry. -/
theorem nthEigenvalue_conj_le {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (hk : k < Fintype.card m) :
    (Wᴴ * A * W).nthEigenvalue k ≤ A.nthEigenvalue k := by
  have back (y) : Wᴴ *ᵥ W *ᵥ y = y := by rw [mulVec_mulVec, hW, one_mulVec]
  obtain ⟨V, hV, a⟩ := (isHermitian_conjTranspose_mul_mul W hA).upper hk le_rfl
  rw [← V.finrank_map_of_injective (f := W.mulVecLin) (Function.LeftInverse.injective (g := (Wᴴ *ᵥ ·)) back)] at hV
  refine (hA.le_nthEigenvalue_iff (hV.trans_le (Submodule.finrank_le_card _))).2 ⟨_, hV, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  simpa only [l2Norm_sq_eq_re, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec, back, ← mulVec_mulVec] using a v hv

/-- **Cauchy's interlacing theorem**, the lower bound. -/
theorem le_nthEigenvalue_conj {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (hk : k < Fintype.card m) :
    A.nthEigenvalue (k + (Fintype.card n - Fintype.card m)) ≤ (Wᴴ * A * W).nthEigenvalue k := by
  have hmn : Fintype.card m ≤ Fintype.card n := by
    simpa only [hW, rank_one] using (rank_mul_le_right Wᴴ W).trans W.rank_le_card_height
  have := hA.neg.nthEigenvalue_conj_le hW (k := Fintype.card m - (k + 1)) (by omega)
  rwa [Matrix.mul_neg, Matrix.neg_mul, (isHermitian_conjTranspose_mul_mul W hA).nthEigenvalue_neg (by omega),
    hA.nthEigenvalue_neg (by omega), neg_le_neg_iff, show Fintype.card m - (Fintype.card m - (k + 1) + 1) = k by omega,
    show Fintype.card n - (Fintype.card m - (k + 1) + 1) = k + (Fintype.card n - Fintype.card m) by omega] at this

/-- The eigenvalues of a principal submatrix interlace those of the matrix. -/
theorem nthEigenvalue_submatrix {e : m → n} (he : e.Injective) (hk : k < Fintype.card m) :
    A.nthEigenvalue (k + (Fintype.card n - Fintype.card m)) ≤ (A.submatrix e e).nthEigenvalue k ∧
      (A.submatrix e e).nthEigenvalue k ≤ A.nthEigenvalue k := by
  obtain ⟨W, h⟩ : ∃ W : Matrix n m 𝕜, ∀ X : Matrix n n 𝕜, Wᴴ * X * W = X.submatrix e e :=
    ⟨(1 : Matrix n n 𝕜).submatrix (Equiv.refl n) e, fun X => by
      rw [conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul, mul_submatrix_one]; rfl⟩
  have hW : Wᴴ * W = 1 := by simpa only [Matrix.mul_one, submatrix_one e he] using h 1
  exact h A ▸ ⟨hA.le_nthEigenvalue_conj hW hk, hA.nthEigenvalue_conj_le hW hk⟩

/-- **Ky Fan's inequality**: against `0 ≤ P ≤ 1` of trace `k`, such as a projection of rank `k`, the trace of `A` is at most
the sum of its `k` largest eigenvalues. -/
theorem re_trace_mul_le_sum_nthEigenvalue {P : Matrix n n 𝕜} (h0 : 0 ≤ P) (h1 : P ≤ 1) (ht : re P.trace = k) :
    re (A * P).trace ≤ ∑ j ∈ Finset.range k, A.nthEigenvalue j := by
  obtain ⟨U, d, h⟩ : ∃ U d, A.IsDiagonalization U d := ⟨_, _, hA.isDiagonalization⟩
  obtain ⟨σ, e⟩ := h.exists_equiv_nthEigenvalue
  have hk : k ≤ Fintype.card n := by simpa only [ht, trace_one, RCLike.natCast_re, Nat.cast_le] using re_trace_le_re_trace h1
  have w0 (i) : 0 ≤ re ((Uᴴ * P * U) i i) :=
    (RCLike.nonneg_iff.1 ((nonneg_iff_posSemidef.1 h0).conjTranspose_mul_mul_same U).diag_nonneg).1
  have w1 (i) : re ((Uᴴ * P * U) i i) ≤ 1 := by
    simpa only [Matrix.mul_one, h.conjTranspose_mul_self, one_apply_eq, RCLike.one_re] using
      re_diag_le_of_le (conjTranspose_mul_mul_le h1 U) i
  have ws : ∑ a, re ((Uᴴ * P * U) (σ a) (σ a)) = k := by
    rw [σ.sum_comp fun i => re ((Uᴴ * P * U) i i), ← map_sum, ← ht]
    exact congrArg re ((trace_mul_cycle Uᴴ P U).trans (by rw [h.mul_conjTranspose_self, Matrix.one_mul]))
  have term (a : Fin (Fintype.card n)) : d (σ a) * re ((Uᴴ * P * U) (σ a) (σ a)) ≤
      A.nthEigenvalue (k - 1) * re ((Uᴴ * P * U) (σ a) (σ a)) +
        if a.1 < k then A.nthEigenvalue a - A.nthEigenvalue (k - 1) else 0 := by
    rw [e]
    split
    · linarith [mul_nonneg (sub_nonneg.2 (A.nthEigenvalue_anti (j := a) (k := k - 1) (by omega) (by omega)))
        (sub_nonneg.2 (w1 (σ a)))]
    · rw [add_zero]; exact mul_le_mul_of_nonneg_right (A.nthEigenvalue_anti (by omega) a.2) (w0 _)
  rw [h.trace_mul_eq, map_sum, ← σ.sum_comp]
  simp only [RCLike.re_ofReal_mul]
  refine (Finset.sum_le_sum fun a _ => term a).trans_eq ?_
  have r : (Finset.range (Fintype.card n)).filter (· < k) = Finset.range k := by
    ext; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ws,
    ← Finset.sum_range fun a => if a < k then A.nthEigenvalue a - A.nthEigenvalue (k - 1) else 0, ← Finset.sum_filter, r,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `(tr A)² ≤ rank A · tr A²`. -/
theorem re_trace_sq_le_rank_mul : re A.trace ^ 2 ≤ A.rank * re (A * A).trace := by
  have h := hA.isDiagonalization
  rw [h.re_trace_eq, (h.mul h).re_trace_eq, h.rank_eq, ← Finset.sum_filter_ne_zero]
  simp only [← pow_two]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))

end IsHermitian

end Matrix
