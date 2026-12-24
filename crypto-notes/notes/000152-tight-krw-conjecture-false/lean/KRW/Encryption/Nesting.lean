import KRW.Encryption.Scheme

/-!
# Keys on the left, ciphertexts on the right (Lemma 9.4)

With `S = (I R)` and `E = (Z; Y)`, decryption is `S E = μ I`. So `E` stretches any vector by `λ` coordinates and `S` brings it
back, multiplied by `μ`, and decryptions under unrelated keys nest inside one another. The paper's matrices grow from one key
to the next. Here they are padded with zeros to a common size.
-/

noncomputable section

namespace KRW

open Complexity Matrix

variable {m : ℕ} {Λ T : Type} [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

/-- The `1 + mλ` coordinates of the longest vector: one to start with, and a block of `λ` for each key. -/
abbrev Coord (m : ℕ) (Λ : Type) : Type := Option (Fin m × Λ)

/-- A way to write the `i`-th key as a matrix `Sᵢ` and the `i`-th ciphertext as a matrix `Eᵢ`, by moving bits around, so that
`S₁ ⋯ Sₘ Eₘ ⋯ E₁ = μ₁ ⋯ μₘ`. The field `E` holds the transposes, so that both products are in increasing order. -/
structure Nesting (m : ℕ) (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T] where
  S : Fin m → Matrix T Λ F2 → Matrix (Coord m Λ) (Coord m Λ) F2
  E : Fin m → Ciphertext Λ T → Matrix (Coord m Λ) (Coord m Λ) F2
  isProj_S : ∀ i, IsProj (S i)
  isProj_E : ∀ i, IsProj (E i)
  collapse : ∀ (R : Fin m → Matrix T Λ F2) (c : Fin m → Ciphertext Λ T) (μ : Fin m → F2), (∀ i, Encrypts (R i) (c i) (μ i)) →
    (List.ofFn fun i => S i (R i)).prod none ⬝ᵥ (List.ofFn fun i => E i (c i)).prod none = ∏ i, μ i

/-- **Lemma 9.4.** The product collapses from the middle outwards. -/
theorem nest {C : Type} [Fintype C] [DecidableEq C] (S E : Fin m → Matrix C C F2) (μ : Fin m → F2) (P : ℕ → Matrix C C F2)
    (h : ∀ i : Fin m, S i * P (i + 1) * (E i)ᵀ = μ i • P i) :
    (List.ofFn S).prod * P m * (List.ofFn E).prodᵀ = (∏ i, μ i) • P 0 := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have inner := ih (fun i => S i.succ) (fun i => E i.succ) (fun i => μ i.succ) (fun n => P (n + 1)) fun i => h i.succ
    calc _ = S 0 * ((List.ofFn fun i => S i.succ).prod * P (m + 1) * (List.ofFn fun i => E i.succ).prodᵀ) * (E 0)ᵀ := by
          simp only [List.ofFn_succ, List.prod_cons, transpose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [inner, Matrix.mul_smul, Matrix.smul_mul, Fin.prod_univ_succ, mul_comm (μ 0), mul_smul]
          exact congrArg _ (h 0)

namespace Coord

/-- The vector has the coordinates of level at most `i` after `i` ciphertexts have stretched it. -/
def level : Coord m Λ → ℕ
  | none => 0
  | some (i, _) => i + 1

/-- The identity matrix on those coordinates. -/
def identityUpTo (n : ℕ) : Matrix (Coord m Λ) (Coord m Λ) F2 := diagonal fun c => if level c ≤ n then 1 else 0

/-- The vector `w` on the first `1 + iλ` coordinates, followed by `v` in the next block, and then by zeros. -/
def append (i : Fin m) (w : Coord m Λ → F2) (v : Λ → F2) : Coord m Λ → F2
  | none => w none
  | some (j, a) => if j < i then w (some (j, a)) else if j = i then v a else 0

theorem append_dotProduct {i : Fin m} {r : Coord m Λ} (hr : level r ≤ i) (w : Coord m Λ → F2) (v v' : Λ → F2) :
    append i (Pi.single r 1) v ⬝ᵥ append i w v' = w r + v ⬝ᵥ v' := by
  have term (c : Coord m Λ) : append i (Pi.single r 1) v c * append i w v' c =
      (if c = r then w c else 0) + c.elim 0 fun q => if q.1 = i then v q.2 * v' q.2 else 0 := by
    rcases c with _ | ⟨j, a⟩
    · simp [append, Pi.single_apply]
    by_cases h : j < i
    · simp [append, Pi.single_apply, h, h.ne]
    · have : some (j, a) ≠ r := by rintro rfl; exact h hr
      simp only [append, h, this, ite_false, zero_add, Option.elim]
      split_ifs <;> simp
  simp only [dotProduct, term]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Fintype.sum_option, Fintype.sum_prod_type_right]
  simp

end Coord

open Coord

/-- `Sᵢ = (I R)`, for the key truncated to the rows that `e` picks. -/
def keyMatrix (e : Coord m Λ → T) (i : Fin m) (R : Matrix T Λ F2) : Matrix (Coord m Λ) (Coord m Λ) F2 :=
  of fun r => if level r ≤ i then append i (Pi.single r 1) (R (e r)) else 0

/-- The transpose of `Eᵢ = (Z; Y)`, for the ciphertext truncated in the same way. -/
def cipherMatrix (e : Coord m Λ → T) (i : Fin m) (c : Ciphertext Λ T) : Matrix (Coord m Λ) (Coord m Λ) F2 :=
  of fun s => if level s ≤ i then append i (fun r => c.2 (e r) (e s)) (fun a => c.1 a (e s)) else 0

/-- Decryption is one matrix product. -/
theorem keyMatrix_mul_cipherMatrix {e : Coord m Λ → T} (he : Set.InjOn e {c | level c < m}) (i : Fin m) {R : Matrix T Λ F2}
    {c : Ciphertext Λ T} {μ : F2} (h : Encrypts R c μ) :
    keyMatrix e i R * identityUpTo (i + 1) * (cipherMatrix e i c)ᵀ = μ • identityUpTo i := by
  have short : keyMatrix e i R * identityUpTo (i + 1) = keyMatrix e i R := by
    ext r (_ | ⟨j, a⟩) <;> rw [identityUpTo, mul_diagonal]
    · simp [level]
    rcases le_or_gt j i with le | gt
    · rw [ite_eq_left (show level (some (j, a)) ≤ i + 1 from Nat.succ_le_succ le), mul_one]
    · by_cases hr : level r ≤ i <;> simp [keyMatrix, hr, append, gt.not_gt, gt.ne']
  ext r s
  rw [short]
  change keyMatrix e i R r ⬝ᵥ cipherMatrix e i c s = μ * identityUpTo i r s
  change (if _ then _ else _) ⬝ᵥ (if _ then _ else _) = μ * if r = s then (if level r ≤ i then 1 else 0) else 0
  by_cases hr : level r ≤ i
  · by_cases hs : level s ≤ i
    · rw [ite_eq_left hr, ite_eq_left hs, append_dotProduct hr, show c.2 = _ from h]
      change (R * c.1) (e r) (e s) + μ * (1 : Matrix T T F2) (e r) (e s) + (R * c.1) (e r) (e s) = _
      simp only [add_add_cancel_middle, Matrix.one_apply, he.eq_iff (hr.trans_lt i.2) (hs.trans_lt i.2), ite_eq_left hr]
    · simp [hs, show r ≠ s from fun eq => hs (eq ▸ hr)]
  · simp [hr]

/-- Ciphertexts of size `t ≥ mλ` can be nested. -/
theorem nonempty_nesting [Nonempty Λ] (hm : 0 < m) (h : m * Fintype.card Λ ≤ Fintype.card T) : Nonempty (Nesting m Λ T) := by
  -- No ciphertext is applied to the last block, so the coordinates that matter fit into `T`.
  obtain ⟨f⟩ : Nonempty ({c : Coord m Λ // level c < m} ↪ T) := Function.Embedding.nonempty_of_card_le <| by
    have := Fintype.card_subtype_lt (p := fun c : Coord m Λ => level c < m) (x := some (⟨m - 1, by omega⟩, Classical.arbitrary Λ))
      (by simp only [level]; omega)
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at this
    omega
  let e (c : Coord m Λ) : T := f (if hc : level c < m then ⟨c, hc⟩ else ⟨none, hm⟩)
  have he : Set.InjOn e {c | level c < m} := fun r (hr : level r < m) s (hs : level s < m) eq => by simpa [e, hr, hs] using eq
  refine ⟨keyMatrix e, cipherMatrix e, fun i => ?_, fun i => ?_, fun R c μ h => ?_⟩
  · refine IsProj.pi (f := fun R r => keyMatrix e i R r) fun r => .ite _ (.pi ?_) (.const _)
    rintro (_ | ⟨j, a⟩)
    exacts [.const _, .ite _ (.const _) (.ite _ (isProj_entry .id _ _) (.const _))]
  · refine IsProj.pi (f := fun c s => cipherMatrix e i c s) fun s => .ite _ (.pi ?_) (.const _)
    have c := IsProj.id (α := Ciphertext Λ T)
    rintro (_ | ⟨j, a⟩)
    exacts [isProj_entry c.snd _ _, .ite _ (isProj_entry c.snd _ _) (.ite _ (isProj_entry c.fst _ _) (.const _))]
  · have full : identityUpTo (m := m) (Λ := Λ) m = 1 := congrArg diagonal <| funext fun
      | none => ite_eq_left m.zero_le
      | some (j, _) => ite_eq_left j.2
    have := nest _ _ μ identityUpTo fun i => keyMatrix_mul_cipherMatrix he i (h i)
    rw [full, Matrix.mul_one] at this
    exact (congrFun (congrFun this none) none).trans (by simp [identityUpTo, level])

namespace Nesting

variable (N : Nesting m Λ T) {M : Measure} {a b : ℝ}

/-- The row `S₁ ⋯ Sₘ`, which depends on the keys only. -/
def row (R : Fin m → Matrix T Λ F2) : Coord m Λ → F2 := (List.ofFn fun i => N.S i (R i)).prod none

/-- The column `Eₘ ⋯ E₁`, which depends on the ciphertexts only. -/
def column (c : Fin m → Ciphertext Λ T) : Coord m Λ → F2 := (List.ofFn fun i => N.E i (c i)).prod none

theorem row_dotProduct_column {R : Fin m → Matrix T Λ F2} {c : Fin m → Ciphertext Λ T} {μ : Fin m → F2}
    (h : ∀ i, Encrypts (R i) (c i) (μ i)) : N.row R ⬝ᵥ N.column c = ∏ i, μ i := N.collapse R c μ h

theorem computes_row (ha : lg m ≤ a) (hb : lg (Fintype.card (Coord m Λ)) ≤ b) : M.Computes ((a + 1) * (2 * b + 3)) N.row := by
  have := Measure.Computes.matProd (M := M) (A := fun i (R : Fin m → Matrix T Λ F2) => N.S i (R i)) ha hb le_rfl
    fun i => .proj ((N.isProj_S i).comp (.apply i))
  rw [zero_add] at this
  exact .pi this.nonneg (this.entry none)

theorem computes_column (ha : lg m ≤ a) (hb : lg (Fintype.card (Coord m Λ)) ≤ b) :
    M.Computes ((a + 1) * (2 * b + 3)) N.column := by
  have := Measure.Computes.matProd (M := M) (A := fun i (c : Fin m → Ciphertext Λ T) => N.E i (c i)) ha hb le_rfl
    fun i => .proj ((N.isProj_E i).comp (.apply i))
  rw [zero_add] at this
  exact .pi this.nonneg (this.entry none)

end Nesting

end KRW
