import EquivalenceEncryption.Background.ComputingWithCodes

/-! # The support of the secret determines its entries

A rigid code has no diagonal symmetries but the scalars. So the matrices that map `C` into `D` and vanish off the secret cells are
the multiples of the secret, and linear algebra finds the one whose entry in the first row is 1. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Equiv LinearCode

section
variable {G : Symmetry} {p : OddPrime} {n B : ℕ} {C D : Code p n} {I : Instance p n} {M M' : Table p n}

/-! ## Small relations -/

theorem Symmetry.Allows.exists_int {a : 𝔽 p} (h : G.Allows a) (hG : G ≠ .monomial) : ∃ s : ℤ, |s| = 1 ∧ (s : 𝔽 p) = a := by
  rcases h.sign hG with rfl | rfl
  exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]

/-- If a small matrix `X` maps `C` into `C M`, then `X Mᵀ` is small and preserves `C`. So it is scalar. -/
theorem Rigid.eq_smul_of_small (rigid : Rigid B I.1) (hG : G ≠ .monomial) (secret : Solves G I M) {X : Table p n}
    (small : ∀ i j, ∃ x : ℤ, |x| ≤ B ∧ X i j = x) (relation : I.1 ⬝ X ≤ I.2) : ∃ a : 𝔽 p, X = a • M := by
  have orthogonal := secret.1.mul_transpose hG
  have preserves : I.1 ⬝ (X * Mᵀ) ≤ I.1 := by
    simpa only [← secret.2, ← imageCode_mul, orthogonal, imageCode_one] using imageCode_mono relation Mᵀ
  obtain ⟨π, d, hd, hM⟩ := secret.1
  choose s unit hs using fun i => (hd i).exists_int hG
  choose x bound hx using small
  have lift : (of fun i j => x i (π j) * s j).map Int.cast = X * Mᵀ := by
    ext i j
    simp [hM, Matrix.mul_apply, monomialMatrix_apply, hx, hs]
  obtain ⟨a, scalar⟩ := rigid _ (fun i j => by simpa [abs_mul, unit] using bound i (π j)) (lift ▸ preserves)
  have product : X * Mᵀ = (a : 𝔽 p) • 1 := by
    rw [← lift, scalar]
    ext i j
    rw [map_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp [Matrix.one_apply]
  exact ⟨a, by rw [← Matrix.mul_one X, ← mul_eq_one_comm.1 orthogonal, ← Matrix.mul_assoc, product, Matrix.smul_mul,
    Matrix.one_mul]⟩

/-- The solution is unique up to sign. -/
theorem Rigid.solution_unique {G' : Symmetry} (rigid : Rigid 1 I.1) (hG : G ≠ .monomial) (hG' : G' ≠ .monomial)
    (secret : Solves G I M) (other : Solves G' I M') : M' = M ∨ M' = -M := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝔽 p, M' = a • M := by
    refine rigid.eq_smul_of_small hG secret (fun i j => ?_) other.2.le
    obtain ⟨π, d, hd, rfl⟩ := other.1
    obtain ⟨s, unit, hs⟩ := (hd i).exists_int hG'
    by_cases h : j = π i
    exacts [⟨s, by simp [unit, monomialMatrix_apply, h, hs]⟩, ⟨0, by simp [monomialMatrix_apply, h]⟩]
  obtain rfl | pos := n.eq_zero_or_pos
  · exact .inl (Matrix.ext fun i => i.elim0)
  have square := other.1.mul_transpose hG'
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, secret.1.mul_transpose hG] at square
  rcases mul_self_eq_one_iff.1 (show a * a = 1 by simpa using congrFun₂ square ⟨0, pos⟩ ⟨0, pos⟩) with rfl | rfl <;> simp

/-! ## Diagonal matrices -/

/-- Lemma 9.4. By Fermat's little theorem, `(Λ - Λᵢ) ^ (p - 1)` has entries 0 and 1, and it preserves `C` if `Λ` does. -/
theorem Rigid.diagonal_const (rigid : Rigid 1 C) {d : Fin n → 𝔽 p} (h : C ⬝ diagonal d ≤ C) (i j : Fin n) : d i = d j := by
  have powers (k : ℕ) : C ⬝ diagonal (fun j => (d j - d i) ^ k) ≤ C := imageCode_le_iff.2 fun u hu => by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      convert C.sub_mem (imageCode_le_iff.1 h _ ih) (C.smul_mem (d i) ih) using 1
      ext j
      simp only [vecMul_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have fermat : (diagonal fun j => if d j = d i then (0 : ℤ) else 1).map Int.cast =
      diagonal fun j => (d j - d i) ^ (p.val - 1) := by
    rw [diagonal_map Int.cast_zero]
    refine congrArg diagonal (funext fun j => ?_)
    split_ifs with same
    · rw [same, sub_self, zero_pow (by have := p.two_lt; omega), Int.cast_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 same), Int.cast_one]
  obtain ⟨a, scalar⟩ := rigid _ (fun k l => by rw [diagonal_apply]; split_ifs <;> simp) (fermat ▸ powers (p.val - 1))
  have entry (k : Fin n) : (if d k = d i then 0 else 1) = a := by
    have entry := congrFun₂ scalar k k
    rwa [diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at entry
  exact Eq.symm (by simpa using (entry j).trans (entry i).symm)

/-- A matrix that vanishes off the secret cells and maps `C` into `D` is a multiple of the secret. -/
theorem Rigid.entries_proportional (rigid : Rigid 1 C) {π : Perm (Fin n)} {d x : Fin n → 𝔽 p} (hd : ∀ i, d i ≠ 0)
    (h : C ⬝ monomialMatrix π x ≤ C ⬝ monomialMatrix π d) (i j : Fin n) : x i * (d i)⁻¹ = x j * (d j)⁻¹ := by
  refine rigid.diagonal_const (d := fun i => x i * (d i)⁻¹) ?_ i j
  simpa [← imageCode_mul, monomialMatrix_mul_transpose, hd] using imageCode_mono h (monomialMatrix π fun i => (d i)⁻¹)ᵀ

/-! ## The linear system -/

/-- The matrix whose row `i` has the entry `x i` in the column with the number `column i`. -/
def placed (column : Fin n → ℕ) (x : Fin n → 𝔽 p) : Table p n := of fun i j => if j.val = column i then x i else 0

theorem placed_perm (π : Perm (Fin n)) (x : Fin n → 𝔽 p) : placed (fun i => (π i).val) x = monomialMatrix π x :=
  Matrix.ext fun i j => (if_congr Fin.val_inj rfl rfl).trans (monomialMatrix_apply π x i j).symm

theorem imageCode_le_iff_basis {X : Table p n} : C ⬝ X ≤ D ↔ ∀ r s, basis (dual D) s ⬝ᵥ basis C r ᵥ* X = 0 := by
  rw [imageCode, Submodule.map_le_iff_le_comap, le_iff_basis]
  refine forall_congr' fun r => ?_
  conv_lhs => rw [Submodule.mem_comap, ← dual_dual D, mem_dual_iff_basis, funext_iff]
  exact Iff.rfl

/-- The coefficients of the equations `C X ⊆ D` in the entries of `X`, and of one more equation for the entry in the first row. -/
def entryEquations (I : Instance p n) (column : Fin n → ℕ) : Matrix (Fin n × Fin n ⊕ Unit) (Fin n) (𝔽 p) :=
  of fun equation i => match equation with
    | .inl (r, s) => basis I.1 r i * ∑ j, if j.val = column i then basis (dual I.2) s j else 0
    | .inr _ => if i.val = 0 then 1 else 0

theorem entryEquations_mulVec (pos : 0 < n) (column : Fin n → ℕ) (x : Fin n → 𝔽 p) :
    entryEquations I column *ᵥ x = Sum.elim (fun _ => 0) (fun _ => 1) ↔ I.1 ⬝ placed column x ≤ I.2 ∧ x ⟨0, pos⟩ = 1 := by
  rw [funext_iff, Sum.forall, Prod.forall, imageCode_le_iff_basis]
  refine and_congr (forall₂_congr fun r s => Eq.congr_left ?_) ?_
  · simp only [entryEquations, placed, mulVec, vecMul, dotProduct, of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> ring
  · have first (i : Fin n) : i.val = 0 ↔ i = ⟨0, pos⟩ := (Fin.ext_iff (b := ⟨0, pos⟩)).symm
    simp [entryEquations, mulVec, dotProduct, first]

/-- Solves these equations. -/
def findEntries (I : Instance p n) (column : Fin n → ℕ) : Fin n → 𝔽 p :=
  genInverse (entryEquations I column) *ᵥ Sum.elim (fun _ => 0) (fun _ => 1)

/-- Given the secret cells, it finds the entries of the secret, divided by the first. -/
theorem Rigid.findEntries_eq (rigid : Rigid 1 C) (pos : 0 < n) (π : Perm (Fin n)) {d : Fin n → 𝔽 p} (hd : ∀ i, d i ≠ 0) :
    findEntries (C, C ⬝ monomialMatrix π d) (fun i => (π i).val) = fun i => (d ⟨0, pos⟩)⁻¹ * d i := by
  have system := entryEquations_mulVec (I := (C, C ⬝ monomialMatrix π d)) pos fun i => (π i).val
  simp only [placed_perm] at system
  obtain ⟨relation, first⟩ := (system (findEntries _ _)).1 <| mulVec_genInverse _
    ⟨fun i => (d ⟨0, pos⟩)⁻¹ * d i, (system _).2 ⟨smul_monomialMatrix π d _ ▸ imageCode_smul_le .., inv_mul_cancel₀ (hd _)⟩⟩
  funext i
  rw [← mul_inv_eq_iff_eq_mul₀ (hd i), rigid.entries_proportional hd relation i ⟨0, pos⟩, first, one_mul]

/-- Step 3 of Theorem 9.5: the result solves the instance. -/
theorem Rigid.findEntries_solves (rigid : Rigid 1 I.1) (pos : 0 < n) {π : Perm (Fin n)} {d : Fin n → 𝔽 p}
    (hd : ∀ i, G.Allows (d i)) (image : I.1 ⬝ monomialMatrix π d = I.2) :
    Solves G I (placed (fun i => (π i).val) (findEntries I fun i => (π i).val)) := by
  obtain ⟨C, D⟩ := I
  obtain rfl : C ⬝ monomialMatrix π d = D := image
  rw [placed_perm, Rigid.findEntries_eq rigid pos π fun i => (hd i).ne_zero]
  exact ⟨Symmetry.contains_monomialMatrix π fun i => (hd _).inv.mul (hd i),
    smul_monomialMatrix π d _ ▸ imageCode_smul C (inv_ne_zero (hd _).ne_zero) _⟩

end

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ} {I : ∀ a, Instance (p a) (n a)} {column : ∀ a, Fin (n a) → ℕ}

@[ptime] theorem ptime_findEntries (hp : PTime e p) (hn : PTime e n) (hI : PTime e I) (hc : PTime e column) :
    PTime e fun a => findEntries (I a) (column a) := by
  have equations : PTime e fun a => entryEquations (I a) (column a) := by polytime
  polytime

end EquivalenceEncryption
