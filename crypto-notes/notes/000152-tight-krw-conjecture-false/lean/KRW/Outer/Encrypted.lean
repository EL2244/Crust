import KRW.Outer.Lift
import KRW.Encryption.Evaluation

/-!
# An outer function that encryption barely slows down (Lemma 11.8)

The lift of `f` has the same form as the column of ciphertexts in the homomorphic evaluation. So to evaluate it under encryption
is to evaluate it in the clear on larger matrices.
-/

noncomputable section

namespace KRW

open Complexity Matrix Measure

variable {M : Measure} {m r l t : ℕ} {d : ℝ} {f : BoolFn (Fin m)}

/-- `Mat_r(f)`: the entry `(p, q)` of the lift of `f` to `r × r` matrices, as a function of `2mr²` bits. -/
def matrixFn (f : BoolFn (Fin m)) (p q : Fin r) : BoolFn (Fin m × Bool × Fin r × Fin r) := fun x =>
  lift f (fun i a => Matrix.of fun p q => toF2 (x (i, a, p, q))) true p q = 1

/-- Bounds on all entries in dimension `r` hold in smaller dimensions too. -/
theorem computes_lift_of_matrixFn (K : Type) [Fintype K] [DecidableEq K] (hK : Fintype.card K ≤ r)
    (h : ∀ p q : Fin r, M.of (matrixFn f p q) ≤ d) (p q : K) :
    M.Computes d fun C : Fin m → Bool → Matrix K K F2 => lift f C true p q := by
  obtain ⟨e⟩ : Nonempty (K ↪ Fin r) := Function.Embedding.nonempty_of_card_le (by simpa using hK)
  refine Decides.computes (((of_le_iff.1 (h (e p) (e q))).comp_proj
    (fun (C : Fin m → Bool → Matrix K K F2) v => pad e (C v.1 v.2.1) v.2.2.1 v.2.2.2 = 1)
    (.pi fun v => isProj_decide ?_)).congr fun C => ?_)
  · have block : IsProj fun C : Fin m → Bool → Matrix K K F2 => C v.1 v.2.1 := (IsProj.apply v.2.1).comp (.apply v.1)
    exact (IsProj.apply (v.2.2.1, v.2.2.2)).comp
      (IsProj.extend (Prod.map e e) (.pi fun w : K × K => isProj_entry block w.1 w.2) (.const fun _ => 0))
  · simp only [matrixFn, toF2_decide, decide_eq_true_eq, ← lift_pad e f C]
    rfl

/-- **Lemma 11.7.** The function `f` is a projection of its lift. -/
theorem of_le_of_matrixFn (hr : 0 < r) (h : ∀ p q : Fin r, M.of (matrixFn f p q) ≤ d) : M.of f ≤ d := by
  have lifted := computes_lift_of_matrixFn Unit hr h () ()
  have literals : M.Computes 0 fun (x : Fin m → Bool) i a => scalar Unit (if x i = a then 1 else 0 : F2) :=
    .pi le_rfl fun i => .pi le_rfl fun a => .matrix le_rfl fun _ _ => Decides.computes <| by
      cases a
      exacts [(Decides.var i).not.congr fun x => by cases x i <;> simp, (Decides.var i).congr fun x => by cases x i <;> simp]
  refine of_le_iff.2 (((lifted.comp literals).eq_one.mono (by simp)).congr fun x => ?_)
  rw [← map_lift, lift]
  simp only [prod_ofFn_ite, Finset.sum_ite_eq]
  cases h : f x <;> simp [h]

/-- Several ciphertexts under different keys are ciphertexts under one key, the keys side by side. -/
def widen {κ : Type} [DecidableEq κ] (v : κ) (c : Ciphertext (Fin l) (Fin t)) : Ciphertext (κ × Fin l) (Fin t) :=
  (.of fun a s => if a.1 = v then c.1 a.2 s else 0, c.2)

theorem Encrypts.widen {κ : Type} [Fintype κ] [DecidableEq κ] {R : κ → Matrix (Fin t) (Fin l) F2} {v : κ}
    {c : Ciphertext (Fin l) (Fin t)} {μ : F2} (h : Encrypts (R v) c μ) : Encrypts (.of fun s a => R a.1 s a.2) (widen v c) μ := by
  refine Eq.trans h (congrArg (· + _) ?_)
  ext s s'
  simp [KRW.widen, Matrix.mul_apply, Fintype.sum_prod_type_right]

set_option synthInstance.maxSize 512 in
/-- **Lemma 11.8.** Under encryption, `Mat_r(f)` costs no more than `Mat_{r'}(f)` does in the clear, for `r' ≥ r(t + 1)`. -/
theorem evaluates_matrixFn {u r' : ℕ} (hm : 2 ≤ m) (ht : 2 ≤ t) (fits : m * (2 * (r * r) * 2 ^ u) ≤ t) (large : r * (t + 1) ≤ r')
    (h : ∀ p q : Fin r', M.of (matrixFn f p q) ≤ d) (p q : Fin r) :
    M.Evaluates (2 ^ u) t (max (Δ M u) d + 21 * (lg m * lg t)) (matrixFn f p q) := by
  let Λ := (Bool × Fin r × Fin r) × Fin (2 ^ u)
  let X := Fin m × Bool × Fin r × Fin r → Puzzle (2 ^ u) t
  have : Nonempty Λ := ⟨(true, p, q), 0⟩
  have fits : m * Fintype.card Λ ≤ t := by simpa [Λ] using fits
  obtain ⟨N⟩ := nonempty_nesting (m := m) (Λ := Λ) (T := Fin t) (by omega) (by rwa [Fintype.card_fin])
  -- The `2r²` puzzles for `Cᵢ(0)` and `Cᵢ(1)` share one step of the nesting, and their matrices `E` become blocks.
  let keys (χ : X) (i : Fin m) : Matrix (Fin t) Λ F2 := .of fun s a => (χ (i, a.1)).key s a.2
  let blocks (χ : X) (i : Fin m) (a : Bool) : Matrix (Fin r) (Fin r) (Matrix (Coord m Λ) (Coord m Λ) F2) :=
    .of fun p q => N.E i (widen (a, p, q) (χ (i, a, p, q)).2)
  have hkeys : M.Computes (Δ M u) keys := .pi (Δ_nonneg M u) fun i => .matrix (Δ_nonneg M u) fun s a =>
    ((computes_mul_inv M u (Fin t)).comp_proj (fun χ : X => (χ (i, a.1)).1) (IsProj.apply (i, a.1)).fst).entry s a.2
  have hblocks : IsProj fun (χ : X) i a => compRingEquiv _ _ F2 (blocks χ i a) := by
    refine .pi fun i => .pi fun a => isProj_matrix fun v w => ?_
    have c : IsProj fun χ : X => (χ (i, a, v.1, w.1)).2 := (IsProj.apply (i, a, v.1, w.1)).snd
    have wide : IsProj fun χ : X => widen (a, v.1, w.1) (χ (i, a, v.1, w.1)).2 :=
      .prodMk (isProj_matrix fun _ _ => .ite _ (isProj_entry c.fst _ _) (.const _)) c.snd
    exact isProj_entry ((N.isProj_E i).comp wide) v.2 w.2
  have dim : Fintype.card (Fin r × Coord m Λ) ≤ r' := le_trans (by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; gcongr) large
  have entry (c : Coord m Λ) := (computes_lift_of_matrixFn _ dim h (p, none) (q, c)).comp_proj _ hblocks
  refine ⟨_, N.decides_decrypt hm ht fits hkeys (result := fun χ => lift f (blocks χ) true p q none)
    (.pi (entry none).nonneg fun c => (entry c).congr fun χ => by rw [← map_lift]; rfl), fun χ b holds => ?_⟩
  -- Decryption is additive, and it is right on each product of blocks.
  let decrypt : Matrix (Coord m Λ) (Coord m Λ) F2 →+ F2 :=
    .mk' (fun E => N.row (keys χ) ⬝ᵥ E none) fun _ _ => dotProduct_add _ _ _
  suffices decrypt (lift f (blocks χ) true p q) = lift f (fun i a => Matrix.of fun p q => toF2 (b (i, a, p, q))) true p q by
    rw [matrixFn, decide_eq_true_eq, ← this]
    rfl
  simp only [lift, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => (map_prod_entry decrypt 1 _ _ (fun v => ?_) p q).trans (one_mul _)
  rw [one_mul, List.prod_ofFn (M := F2)]
  exact N.row_dotProduct_column fun i => Encrypts.widen (R := fun w => (χ (i, w)).key) (holds (i, a i, v i))

end KRW
