import PlantedXor.Factoring.Basic

/-!
# Building a product one factor at a time

Nothing is masked in this file. It has the rules for recognizing that a matrix, as a function of public data and of a
secret, is a product in which each secret factor touches few digits.
-/

noncomputable section
namespace PlantedXor.Factoring
open Complexity Cryptography Filter
open scoped Kronecker

section
variable {A B R I : Type} [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] {Λ : ℕ}

/-- Makes room for a secret factor on the left of a word. The old left end becomes a public factor. -/
def push (χ : A → R × I) (w : Word A B (R × I) Λ) : Word A B (R × I) (Λ + 1 + 1) :=
  (pickRows χ, Fin.cons 0 (Fin.cons (pickCols χ * w.1) w.2.1), w.2.2)

theorem wordValue_push (χ : A → R × I) (w : Word A B (R × I) Λ) (T : Matrix R R F2) (Z : Fin Λ → Matrix R R F2) :
    wordValue (push χ w) (Fin.cons T (Fin.cons 0 Z)) = (T ⊗ₖ (1 : Matrix I I F2)).submatrix χ χ * wordValue w Z := by
  rw [submatrix_eq_mul]
  simp only [wordValue, push, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, Matrix.zero_kronecker, zero_add,
    add_zero, Matrix.mul_assoc]

theorem pickRows_kronecker (τ : R → R) : pickRows τ ⊗ₖ (1 : Matrix I I F2) = pickRows fun x => (τ x.1, x.2) := by
  ext ⟨r, i⟩ ⟨r', i'⟩
  by_cases h : i = i' <;> simp [pickRows, Matrix.one_apply, h]

end

variable {D : ℕ} {α : Type} [Setting D α] {P S A A' B R I : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (A' a)] [∀ a, Fintype (A' a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
  [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]

/-- `M a p s` is a product of `Λ` factors with `σ + ι` digits. Their public parts are computed from `p`. Their secret parts
are computed from `s`, and touch `σ` digits. -/
def IsWord (Λ σ ι : ℕ) (M : ∀ a, P a → S a → Matrix (A a) (B a) F2) : Prop :=
  ∃ (w : ∀ a, P a → Word (A a) (B a) (Fin (q a ^ σ) × Fin (q a ^ ι)) Λ)
    (Z : ∀ a, S a → Fin Λ → Matrix (Fin (q a ^ σ)) (Fin (q a ^ σ)) F2),
    Fast w ∧ Fast Z ∧ ∀ᶠ a in large α, ∀ p s, M a p s = wordValue (w a p) (Z a s)

namespace IsWord
variable {M N : ∀ a, P a → S a → Matrix (A a) (B a) F2} {Λ Λ' σ ι : ℕ}

theorem congr (h : IsWord Λ σ ι M) (length : Λ = Λ') (eq : ∀ᶠ a in large α, ∀ p s, N a p s = M a p s) :
    IsWord Λ' σ ι N := by
  subst length
  obtain ⟨w, Z, hw, hZ, value⟩ := h
  exact ⟨w, Z, hw, hZ, (eq.and value).mono fun _ h p s => (h.1 p s).trans (h.2 p s)⟩

/-- A public matrix is a product of any length. -/
theorem of_public (Λ σ : ℕ) (hA : Sized A ι) (hB : Listed code B) (f : ∀ a, P a → Matrix (A a) (B a) F2)
    (hf : Fast f := by fast) : IsWord Λ σ ι fun a p (_ : S a) => f a p := by
  classical
  obtain ⟨χ, hχ, inj⟩ : Embeds A fun a => Fin (q a ^ σ) × Fin (q a ^ ι) :=
    let ⟨ψ, hψ, inj⟩ := hA.exists_injective
    ⟨fun a x => (⟨0, Nat.pow_pos (q_pos a)⟩, ψ a x), PTime.pair (.finMk (.const 0)) hψ,
      inj.mono fun _ inj _ _ eq => inj (congrArg Prod.snd eq)⟩
  have listed := hA.listed
  refine ⟨fun a p => (pickRows (χ a), fun _ => 1, pickCols (χ a) * f a p), fun _ _ _ => 0, by fast, by fast,
    inj.mono fun a inj p _ => ?_⟩
  rw [wordValue, List.prod_eq_one (by simp [List.mem_ofFn]), ← Matrix.mul_assoc, ← submatrix_eq_mul,
    Matrix.submatrix_one _ inj, Matrix.one_mul]

theorem public_mul (h : IsWord Λ σ ι M) (f : ∀ a, P a → Matrix (A' a) (A a) F2) (hf : Fast f := by fast) :
    IsWord Λ σ ι fun a p s => f a p * M a p s := by
  obtain ⟨w, Z, hw, hZ, value⟩ := h
  exact ⟨fun a p => (f a p * (w a p).1, (w a p).2), Z, by fast, hZ, value.mono fun a value p s => by
    simp only [value, wordValue, Matrix.mul_assoc]⟩

theorem rows (h : IsWord Λ σ ι M) (f : ∀ a, A' a → A a) (hA' : Listed code A' := by fast) (hf : Fast f := by fast) :
    IsWord Λ σ ι fun a p s => (M a p s).submatrix (f a) id := by
  obtain ⟨w, Z, hw, hZ, value⟩ := h
  exact ⟨fun a p => ((w a p).1.submatrix (f a) id, (w a p).2), Z, by fast, hZ,
    value.mono fun a value p s => congrArg (Matrix.submatrix · (f a) id) (value p s)⟩

theorem secret_mul [∀ a, DecidableEq (I a)] {M : ∀ a, P a → S a → Matrix (R a × I a) (B a) F2} (h : IsWord Λ σ ι M)
    (hR : Sized R σ) (hI : Sized I ι) (T : ∀ a, S a → Matrix (R a) (R a) F2) (hT : Fast T := by fast) :
    IsWord (Λ + 1 + 1) σ ι fun a p s => (T a s ⊗ₖ (1 : Matrix (I a) (I a) F2)) * M a p s := by
  obtain ⟨w, Z, hw, hZ, value⟩ := h
  obtain ⟨φ, hφ, inj⟩ := hR.exists_injective
  obtain ⟨ψ, hψ, inj'⟩ := hI.exists_injective
  have small := hR.listed
  have spare := hI.listed
  refine ⟨fun a p => push (fun x => (φ a x.1, ψ a x.2)) (w a p),
    fun a s => Fin.cons (extend (φ a) (φ a) (T a s)) (Fin.cons 0 (Z a s)), by fast, by fast, ?_⟩
  filter_upwards [value, inj, inj'] with a value inj inj' p s
  rw [wordValue_push, value]
  refine congrArg (· * wordValue (w a p) (Z a s)) (Matrix.ext fun x y => ?_)
  simp [extend_apply inj inj, Matrix.one_apply, inj'.eq_iff]

/-- The rows may be rearranged by a secret map `τ` that touches few digits. -/
theorem secret_rows (h : IsWord Λ σ ι M) (hR : Sized R σ) (hI : Sized I ι) (split : ∀ a, A a → R a × I a)
    (join : ∀ a, R a × I a → A a) (τ : ∀ a, S a → R a → R a) (hA : Listed code A := by fast)
    (hsplit : Fast split := by fast) (hjoin : Fast join := by fast) (hτ : Fast₂ τ := by fast) :
    IsWord (Λ + 2) σ ι fun a p s => (M a p s).submatrix (fun x => join a (τ a s (split a x).1, (split a x).2)) id := by
  classical
  have small := hR.listed
  refine (((h.rows join (hR.prod hI).listed hjoin).secret_mul hR hI fun a s => pickRows (τ a s)).rows split hA hsplit).congr
    rfl (.of_forall fun a p s => ?_)
  rw [pickRows_kronecker, pickRows_mul]
  rfl

end IsWord
end PlantedXor.Factoring
