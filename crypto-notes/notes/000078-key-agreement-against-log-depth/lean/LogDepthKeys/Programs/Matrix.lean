import LogDepthKeys.Protocol.Statement
import LogDepthKeys.Programs.Paths
import Shared.LinearAlgebra.Determinant
import Shared.Probability.Basic

/-!
# Programs as matrices, after Ishai and Kushilevitz (Lemma 7.1)

The labels of a program can be laid out as a matrix whose determinant is the value of the program. Nothing has to be
evaluated for this. The matrices `R₁` form a group, as do the matrices `R₂`, and all matrices of this shape with one
determinant lie in one orbit. So multiplying by a random `R₁` and `R₂` hides everything but the value.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

namespace Key

variable {N : ℕ} {H H' : Key N} {b : F2}

/-! ## The determinant, by solving for the last column -/

/-- Without its first row and last column, the matrix is triangular with ones on the diagonal. -/
theorem HasValue.adjugate_corner (h : HasValue H b) : H.adjugate (Fin.last N) 0 = 1 := by
  have triangular : (H.submatrix Fin.succ Fin.castSucc).det = 1 := by
    rw [det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => (h.shape _ _ (Nat.lt_succ_self i)).trans (ite_eq_left rfl)
    · exact fun i j (hij : j.val < i.val) => (h.shape _ _ (Nat.lt_succ_of_lt hij)).trans (ite_eq_right (by simp; omega))
  simp [adjugate_fin_succ_eq_det_submatrix, triangular]

/-- So the other columns can clear the last, except for its first entry. What remains there is the determinant. -/
theorem HasValue.exists_mulVec (h : HasValue H b) : ∃ k, k (Fin.last N) = 1 ∧ H *ᵥ k = Pi.single 0 b := by
  refine ⟨(H.adjugate · 0), h.adjugate_corner, funext fun i => ?_⟩
  exact (congrFun (congrFun (mul_adjugate H) i) 0).trans (by simp [h.det, Matrix.one_apply, Pi.single_apply])

/-- This determines the determinant. -/
theorem hasValue_of_mulVec (shape : ∀ i j, j < i → H i j = if i.val = j.val + 1 then 1 else 0) {k : Fin (N + 1) → F2}
    (last : k (Fin.last N) = 1) (hk : H *ᵥ k = Pi.single 0 b) : HasValue H b := by
  refine ⟨shape, ?_⟩
  calc H.det = (H.adjugate *ᵥ H *ᵥ k) (Fin.last N) := by simp [mulVec_mulVec, adjugate_mul, smul_mulVec, last]
    _ = H.adjugate (Fin.last N) 0 * b := hk ▸ dotProduct_single ..
    _ = b := by rw [HasValue.adjugate_corner ⟨shape, rfl⟩, one_mul]

theorem M₀_last (i : Fin (N + 1)) : M₀ N i (Fin.last N) = 0 := ite_eq_right i.2.ne

theorem secret_last (r : Str (N + 1)) : secret r (Fin.last N) = 1 := Function.update_self ..

theorem M₀_mulVec : M₀ N *ᵥ secret 0 = 0 := (mulVec_single_one _ _).trans (funext M₀_last)

theorem hasValue_M₀ : HasValue (M₀ N) 0 :=
  hasValue_of_mulVec (fun _ _ _ => rfl) (secret_last 0) (by rw [M₀_mulVec, Pi.single_zero])

/-- **Lemma 7.1 (b).** Adding a bit to the upper right entry adds it to the determinant. -/
theorem HasValue.add_corner (h : HasValue H b) (c : F2) : HasValue (H + corner N c) (b + c) := by
  obtain ⟨k, last, hk⟩ := h.exists_mulVec
  refine hasValue_of_mulVec (fun i j hij => by simp [corner, (Fin.ne_zero_of_lt hij).symm, h.shape i j hij]) last ?_
  rw [add_mulVec, hk, corner, single_mulVec, last, mul_one, Pi.single_add]
  rfl

/-! ## The two groups -/

theorem det_R₁ (r) : (R₁ r : Key N).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [R₁]
  · exact fun i j (hij : j < i) => by simp [R₁, hij.ne', hij.not_gt]

/-- Multiplication by one matrix `R₁` permutes them all. -/
theorem exists_R₁_mul (r : Fin (N + 1) × Fin (N + 1) → F2) :
    ∃ σ : _ → _, Function.Bijective σ ∧ ∀ s, R₁ s * R₁ r = R₁ (σ s) := by
  let σ (s : Fin (N + 1) × Fin (N + 1) → F2) (p : Fin (N + 1) × Fin (N + 1)) :=
    if p.1 < p.2 then (R₁ s * R₁ r) p.1 p.2 else s p
  have product (s) : R₁ s * R₁ r = R₁ (σ s) := by
    ext i j
    by_cases hij : i < j
    · exact ((ite_eq_right hij.ne).trans ((ite_eq_left hij).trans (ite_eq_left hij))).symm
    · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
      · simp [R₁, hij]
      · obtain hl | hl := lt_or_gt_of_ne hl
        · simp [R₁, hl.ne', hl.not_gt]
        · have := (not_lt.1 hij).trans_lt hl
          simp [R₁, this.ne', this.not_gt]
  refine ⟨σ, Finite.injective_iff_bijective.1 fun s s' h => funext fun p => ?_, product⟩
  by_cases hp : p.1 < p.2
  · have : R₁ s = R₁ s' :=
      (isUnit_iff_det_ne_zero.2 ((det_R₁ r).trans_ne one_ne_zero)).mul_right_cancel (by rw [product, product, h])
    simpa [R₁, hp, hp.ne] using congrFun (congrFun this p.1) p.2
  · simpa only [σ, ite_eq_right hp] using congrFun h p

/-- `R₂` adds the other columns to the last. -/
theorem mul_R₂_apply (H : Key N) (r) (i j) : (H * R₂ r) i j = if j = Fin.last N then (H *ᵥ secret r) i else H i j := by
  rw [R₂, mul_updateCol, mul_one, updateCol_apply]

theorem R₂_mulVec_secret (r r' : Str (N + 1)) : R₂ r *ᵥ secret r' = secret (r + r') := by
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  have inner (j : Fin N) : j.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last j).ne
  induction i using Fin.lastCases with
  | last => simp [R₂, secret, inner, (inner _).symm]
  | cast i => simp [R₂, secret, inner, Matrix.one_apply, add_comm]

theorem R₂_mul_R₂ (r r' : Str (N + 1)) : R₂ r * R₂ r' = R₂ (r + r') := by
  rw [R₂.eq_1 r', mul_updateCol, mul_one, R₂_mulVec_secret]
  exact updateCol_idem ..

theorem R₂_mul_self (r : Str (N + 1)) : R₂ r * R₂ r = 1 := by
  rw [R₂_mul_R₂, ZModModule.add_self]
  exact (diagonal_updateCol_single 1 _ 1).trans (by simp)

theorem det_randomize (H : Key N) (r r') : (R₁ r * H * R₂ r').det = H.det := by
  have : (R₂ r').det = 1 := by rw [← F2.mul_self (R₂ r').det, ← det_mul, R₂_mul_self, det_one]
  rw [det_mul, det_mul, det_R₁, this, one_mul, mul_one]

theorem HasValue.randomize (h : HasValue H b) (r r') : HasValue (R₁ r * H * R₂ r') b := by
  refine ⟨fun i j hij => ?_, (det_randomize H r r').trans h.det⟩
  rw [mul_R₂_apply, ite_eq_right (hij.trans_le i.le_last).ne, Matrix.mul_apply,
    Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
  · simp [R₁, h.shape i j hij]
  · obtain hl | hl := lt_or_gt_of_ne hl
    · simp [R₁, hl.ne', hl.not_gt]
    · rw [h.shape l j (hij.trans hl), ite_eq_right (by omega), mul_zero]

/-- There is one orbit for each determinant: `R₂` clears the last column, and the others are those of an `R₁`. -/
theorem HasValue.exists_eq_mul (h : HasValue H b) : ∃ r r', H = R₁ r * (M₀ N + corner N b) * R₂ r' := by
  obtain ⟨k, last, hk⟩ := h.exists_mulVec
  have same : secret k = k := Function.update_eq_self_iff.2 last.symm
  let r (p : Fin (N + 1) × Fin (N + 1)) : F2 := Fin.cases 0 (fun j => H p.1 j.castSucc) p.2
  suffices R₁ r * (M₀ N + corner N b) = H * R₂ k from ⟨r, k, by rw [this, mul_assoc, R₂_mul_self, mul_one]⟩
  ext i j
  rw [mul_R₂_apply, same, hk, Matrix.mul_apply]
  induction j using Fin.lastCases with
  | last => simp [M₀_last, corner, R₁, Pi.single_apply, Matrix.single_apply]
  | cast j =>
    have column (l) : (M₀ N + corner N b) l j.castSucc = if l = j.succ then 1 else 0 := by
      simp [M₀, corner, (Fin.castSucc_lt_last j).ne', Fin.ext_iff (b := j.succ)]
    simp only [column, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ite_eq_right (Fin.castSucc_lt_last j).ne]
    by_cases hij : i < j.succ
    · simp [R₁, hij, hij.ne, r]
    · rw [h.shape i j.castSucc (Nat.lt_of_succ_le (not_lt.1 hij))]
      simp [R₁, hij, Fin.ext_iff]

/-- The randomized matrix says nothing but its determinant. -/
theorem HasValue.law_eq (h : HasValue H b) (h' : HasValue H' b) :
    (law fun r : _ × _ => R₁ r.1 * H * R₂ r.2) = law fun r : _ × _ => R₁ r.1 * H' * R₂ r.2 := by
  have invariant (G : Key N) (r r') :
      (law fun s : _ × _ => R₁ s.1 * (R₁ r * G * R₂ r') * R₂ s.2) = law fun s : _ × _ => R₁ s.1 * G * R₂ s.2 := by
    obtain ⟨σ, hσ, product⟩ := exists_R₁_mul r
    refine (law_congr fun s => ?_).trans (law_equiv ((Equiv.ofBijective σ hσ).prodCongr (Equiv.addLeft r')) _)
    change _ = R₁ (σ s.1) * G * R₂ (r' + s.2)
    simp only [← product, ← R₂_mul_R₂, Matrix.mul_assoc]
  obtain ⟨_, _, rfl⟩ := h.exists_eq_mul
  obtain ⟨_, _, rfl⟩ := h'.exists_eq_mul
  rw [invariant, invariant]

instance : Nonempty {H : Key N // HasValue H b} := ⟨_, zero_add b ▸ hasValue_M₀.add_corner b⟩

/-- **Lemma 7.1 (c).** The randomized matrix is uniform among those of its shape and determinant. This is clear if `H`
is itself uniform, and the choice of `H` does not matter. -/
theorem HasValue.law_eq_uniform (h : HasValue H b) :
    (law fun r : _ × _ => R₁ r.1 * H * R₂ r.2) = law fun G : {G : Key N // HasValue G b} => G.1 := by
  have permutes (r r') : Function.Bijective fun G : {G : Key N // HasValue G b} =>
      (⟨R₁ r * G.1 * R₂ r', G.2.randomize r r'⟩ : {G : Key N // HasValue G b}) :=
    Finite.injective_iff_bijective.1 fun G G' same => Subtype.ext <|
      (isUnit_iff_det_ne_zero.2 ((det_R₁ r).trans_ne one_ne_zero)).mul_left_cancel <| by
        simpa only [Matrix.mul_assoc, R₂_mul_self, Matrix.mul_one] using congrArg (·.1 * R₂ r') same
  calc _ = law fun p : {G : Key N // HasValue G b} × _ × _ => R₁ p.2.1 * p.1.1 * R₂ p.2.2 :=
        (law_prod_const fun G => G.2.law_eq h).symm
    _ = _ := (law_prod' _).trans <| (Law.bind_congr _ fun r : _ × _ =>
        law_comp (law_bijective (permutes r.1 r.2)) Subtype.val).trans (Law.bind_const ..)

/-- **Lemma 7.1 (d).** The secret key lies in the kernel of a real public key. -/
theorem mulVec_secret (r) (r' : Str (N + 1)) : (R₁ r * M₀ N * R₂ r') *ᵥ secret r' = 0 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, R₂_mulVec_secret, ZModModule.add_self, M₀_mulVec, mulVec_zero]

end Key

/-- **Lemma 7.1 (a).** The value of a program is the determinant of a matrix whose entries are its labels. -/
theorem HasProgram.exists_matrix {X : Type} {S : Set (X → F2)} {N : ℕ} {f : X → F2} (h : HasProgram S N f) :
    ∃ H : X → Key N, (∀ i j, HasDepth S 0 fun x => H x i j) ∧ ∀ x, Key.HasValue (H x) (f x) := by
  obtain ⟨label, node, labels, paths, rfl⟩ := h.exists_paths
  let H (x : X) : Key N := of fun i j => if i ≤ j then label i (j + 1) x else Key.M₀ N i j
  refine ⟨H, fun i j => ?_, fun x => ?_⟩
  · by_cases hij : i ≤ j
    exacts [(labels _ _).congr fun _ => ite_eq_left hij, (HasDepth.const _).congr fun _ => ite_eq_right hij]
  have value : Key.HasValue (H x) (H x).det := ⟨fun i j hij => ite_eq_right hij.not_ge, rfl⟩
  -- The column `j` says how the value at the node `j + 1` arises from the earlier ones.
  have columns : (fun i : Fin (N + 1) => node i x) ᵥ* H x = Pi.single (Fin.last N) (node (N + 1) x) := by
    funext j
    have term (i : Fin (N + 1)) : node i x * H x i j =
        (if i.val ≤ j then node i x * label i (j + 1) x else 0) + if i.val = j + 1 then node i x else 0 := by
      by_cases hij : i ≤ j
      · simp [H, hij, (Nat.lt_succ_of_le hij).ne]
      · simp [H, hij, Key.M₀]
    rw [vecMul, dotProduct, Finset.sum_congr rfl fun i _ => term i, Finset.sum_add_distrib,
      paths.sum_fin j.2 j.2 x, ← Finset.sum_range fun i => if i = j + 1 then node i x else 0]
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [(Fin.castSucc_lt_last j).ne, CharTwo.add_self_eq_zero]
  obtain ⟨k, last, hk⟩ := value.exists_mulVec
  have := dotProduct_mulVec (fun i : Fin (N + 1) => node i x) (H x) k
  rw [hk, columns, dotProduct_single, single_dotProduct, last, Fin.val_zero, paths.zero, one_mul, mul_one] at this
  exact this ▸ value

end LogDepthKeys
