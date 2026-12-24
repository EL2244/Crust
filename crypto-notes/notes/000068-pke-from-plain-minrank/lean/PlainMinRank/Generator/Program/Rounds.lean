import PlainMinRank.Generator.Program.ReadOnce
import PlainMinRank.Generator.Program.Masks
import PlainMinRank.Relations.Homogeneous

/-!
# Evaluating the generator under masks (Lemma 23.5(a) and Step 2 of Section 23.4)

Each round applies one matrix of the generator to a list of families. Each step publishes, for every value of the symbol that it
reads, its result plus a mask, and goes on with the secret part of that mask. So the seed is never used. Undoing the masks of a
round takes an operator that depends on the seed, and the next round computes that operator along with its own matrix.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity Matrix
open scoped Kronecker

variable {Y Z J P R S N U ι : Type} [Fintype R] [Fintype S] [Fintype N] [Fintype U] [Fintype ι]

/-! ## Linear maps on arrays -/

section
variable {V I : Type} [AddCommGroup V] [Module F2 V]

theorem codeword_apply (A : U → I → V) (s : U → F2) (i : I) : codeword A s i = codeword (fun u => A u i) s :=
  Finset.sum_apply _ _ _

/-- Applies `Ψ` to the first index of an array, and `W` to the second. -/
def mix (Ψ : Matrix S S F2) (W : Matrix N N F2) (X : S × N → V) (c : S × N) : V := codeword X ((Ψ ⊗ₖ W) c)

theorem affine_mix_first (W : Matrix N N F2) (X : S × N → V) : Affine fun Ψ => mix Ψ W X := by unfold mix; affine

theorem affine_mix_second (Ψ : Matrix S S F2) (X : S × N → V) : Affine fun W => mix Ψ W X := by unfold mix; affine

theorem affine_mix (Ψ : Matrix S S F2) (W : Matrix N N F2) : Affine fun X : S × N → V => mix Ψ W X := by unfold mix; affine

theorem codeword_mix (Ψ : Matrix S S F2) (W : Matrix N N F2) (X : S × N → V) (v : S → F2) (u : N → F2) :
    codeword (mix Ψ W X) (fun c => v c.1 * u c.2) = codeword X fun c => (v ᵥ* Ψ) c.1 * (u ᵥ* W) c.2 := by
  refine (codeword_vecMul X (Ψ ⊗ₖ W) _).symm.trans (congrArg _ (funext fun c => ?_))
  simp only [vecMul, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

end

/-- The product `W (n - 1) ⋯ W 0`. -/
def product [DecidableEq N] (W : ℕ → Matrix N N F2) (n : ℕ) : Matrix N N F2 := (List.ofFn fun i : Fin n => W i).reverse.prod

theorem product_succ [DecidableEq N] (W : ℕ → Matrix N N F2) (n : ℕ) : product W (n + 1) = W n * product W n := by
  rw [product, List.ofFn_succ_last, List.reverse_append]
  rfl

/-- Combining the rows of an array of noise keeps its inner dimensions. -/
theorem combine_mem_compression {a w : ℕ} {E : U × J → Matrix P P F2} (h : E ∈ compression a w) (v : U → F2) :
    codeword (fun u j => E (u, j)) v ∈ compression a w := by
  obtain ⟨L, R, Y, X, h⟩ := h
  exact ⟨L, fun j => codeword (fun u => R (u, j)) v, fun j => codeword (fun u => Y (u, j)) v, X, fun j => by
    simp only [codeword, Finset.sum_apply, Pi.smul_apply, h, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]⟩

/-! ## One step -/

variable [Fintype P] [DecidableEq P] {𝒜 𝒜₁ 𝒜₂ : Subalgebra F2 (Matrix P P F2)} {T : ι → J → Matrix P P F2} {θ : ℕ}

theorem Mask.Fits.commutes_codeword {m : Mask Y U Z J P} (fits : m.Fits 𝒜₁ 𝒜₂ θ) (v : U → F2) (A) (hA : A ∈ 𝒜₁) (e j) :
    A * codeword m.X v e j = codeword m.X v e j * A := by
  simp only [codeword, Finset.sum_apply, Pi.smul_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    fits.commutes A hA]

variable [Fintype Z]

/-- If an array `X` has been published under a mask, then the operator of the mask recovers it from the secret part. -/
theorem Mask.Fits.recovers {m : Mask Y U Z J P} (fits : m.Fits 𝒜₁ 𝒜₂ θ) {y : Y} {X : U → Tuple Z J P}
    (published : ∀ u e, (X u + m.value y u) e ∈ code T) (v : U → F2) (e) :
    Explained 𝒜 T θ ((act (m.O y) (codeword m.X v) + codeword X v) e) := by
  have known : Explained 𝒜 T 0 (codeword (X + ((fun u => act (m.O y) (m.X u)) + m.E y)) v e) := by
    rw [codeword_apply]
    exact .of_mem_code (code_le (published · e) (codeword_mem _ v))
  have noise : Explained 𝒜 T θ (codeword (m.E y) v e) := by
    rw [codeword_apply]
    exact .of_noise (combine_mem_compression (fits.noise y e) v)
  refine (noise.add known).congr ?_
  rw [codeword_add_left, codeword_add_left, ← map_codeword]
  simp only [Pi.add_apply]
  cancel_pairs

/-! ## The rounds -/

namespace MergeProgram
variable [DecidableEq Z] {k : ℕ} (G : MergeProgram 𝒜 Z R S k)

/-- Between two rounds the data is a list with one entry for each coordinate of the merged operator. This is the array from which
the next round starts. -/
def load (D : Option R → N → Tuple Z J P) (c : S × N) : Tuple Z J P := codeword (fun r => D r c.2) fun r => G.start r c.1

/-- The data at the end of a round. -/
def unload (X : S × N → Tuple Z J P) (r : Option R) (n : N) : Tuple Z J P :=
  act (r.elim 0 G.basis) (codeword (fun a => X (a, n)) G.finish)

/-- What the data stands for, combined along the row `u`, if the operators of its round were `O`. -/
def decode (O : ℕ → Operator Z P) (D : Option R → N → Tuple Z J P) (u : N → F2) : Tuple Z J P :=
  codeword (fun r => codeword (D r) u) fun r => G.state O 0 ⬝ᵥ G.start r

theorem codeword_load (O) (D : Option R → N → Tuple Z J P) (u : N → F2) :
    codeword (G.load D) (fun c => G.state O 0 c.1 * u c.2) = G.decode O D u := by
  simp only [decode, load, codeword, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type_right, Finset.sum_mul, Finset.sum_smul, mul_right_comm]

theorem decode_unload {O : ℕ → Operator Z P} (h : ∀ s e e', O s e e' ∈ 𝒜) (X : S × N → Tuple Z J P) (u : N → F2) :
    G.decode O (G.unload X) u = act (merged k O) (codeword X fun c => G.finish c.1 * u c.2) := by
  have (r : _) : codeword (G.unload X r) u = act (r.elim 0 G.basis) (codeword X fun c => G.finish c.1 * u c.2) := by
    refine (map_codeword (act _) _ u).symm.trans (congrArg _ ?_)
    simp only [codeword, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]
  simp only [decode, this, ← (G.value O h).2]
  generalize (codeword X fun c => G.finish c.1 * u c.2) = X'
  refine (map_codeword (.mk' (act · X') (by simp)) _ _).symm.trans ?_
  simp [codeword]

/-- The data before round `i`, if it starts as `D`. The mask of step `s` of round `i` is `w i s`. -/
def data (D : Option R → N → Tuple Z J P) (w : ℕ → ℕ → Mask Y (S × N) Z J P) : ℕ → Option R → N → Tuple Z J P
  | 0 => D
  | i + 1 => G.unload (w i (steps k - 1)).X

/-- The array before step `s` of a round. -/
def current (D : Option R → N → Tuple Z J P) (w : ℕ → Mask Y (S × N) Z J P) : ℕ → S × N → Tuple Z J P
  | 0 => G.load D
  | s + 1 => (w s).X

variable [DecidableEq N]

/-- Step `s` runs the program for the last round's operator `O`. If it is the step `read`, it also applies the matrix `W`. -/
def advance (read s : ℕ) (O : Operator Z P) (W : Matrix N N F2) (X : S × N → Tuple Z J P) : S × N → Tuple Z J P :=
  mix (G.layer s O) (if s = read then W else 1) X

variable {tower : ℕ → Subalgebra F2 (Matrix P P F2)} (mono : Monotone tower) (below : ∀ i, tower i ≤ 𝒜)
include mono below

/-- **One round,** equation (23.7). Up to noise and published families, it applies `W` to what the data stands for. -/
theorem round (O : ℕ → Operator Z P) (D : Option R → N → Tuple Z J P) (w : ℕ → Mask Y (S × N) Z J P) (x : ℕ → Y)
    (W : Matrix N N F2) {read : ℕ} (lt : read < steps k) (valid : ∀ s e e', (w s).O (x s) e e' ∈ 𝒜)
    (fits : ∀ s < steps k, (w s).Fits (tower (order k s)) (tower (order k s + 1)) θ)
    (published : ∀ s < steps k, ∀ c e, (G.advance read s (O s) W (G.current D w s) c + (w s).value (x s) c) e ∈ code T)
    (u : N → F2) (e) :
    Explained 𝒜 T ((3 * Fintype.card (Bool × Z)) ^ (k + 1) * θ)
      ((G.decode (fun s => (w s).O (x s)) (G.unload (w (steps k - 1)).X) u + G.decode O D (u ᵥ* W)) e) := by
  -- The row along which the result is combined, pulled back to the start of step `s`.
  let row (s : ℕ) (c : S × N) : F2 := G.state O s c.1 * (if s ≤ read then u ᵥ* W else u) c.2
  have step (s) (hs : s < steps k) (X : S × N → Tuple Z J P) :
      codeword (G.advance read s (O s) W X) (row (s + 1)) = codeword X (row s) := by
    have backwards : (if s + 1 ≤ read then u ᵥ* W else u) ᵥ* (if s = read then W else 1) = if s ≤ read then u ᵥ* W else u := by
      split_ifs <;> first | omega | simp
    exact (codeword_mix _ _ X _ _).trans (by rw [backwards, ← G.step O s hs])
  have first : codeword (G.current D w 0) (row 0) = G.decode O D (u ᵥ* W) := by
    simp only [← codeword_load, row, Nat.zero_le, ite_true, current]
  have last : codeword (G.current D w (steps k)) (row (steps k)) =
      codeword (w (steps k - 1)).X fun c => G.finish c.1 * u c.2 := by
    simp only [row, G.last, ite_eq_right lt.not_ge]
    rw [← Nat.sub_add_cancel (show 1 ≤ steps k by omega)]
    rfl
  rw [G.decode_unload valid, ← first, ← last]
  refine merged_recovers tower mono below k (fun s => (w s).O (x s)) (fun s => codeword (G.current D w s) (row s))
    (fun s hs => ⟨(fits s hs).mem _, (fits s hs).commutes_codeword _, fun e => ?_⟩) e
  have := (fits s hs).recovers (𝒜 := 𝒜) (published s hs) (row (s + 1)) e
  rwa [step s hs] at this

/-- **All rounds.** They apply the product of the matrices, and their noise adds up. -/
theorem rounds (O : ℕ → ℕ → Operator Z P) (D : Option R → N → Tuple Z J P) (w : ℕ → ℕ → Mask Y (S × N) Z J P) (x : ℕ → Y)
    (W : ℕ → Matrix N N F2) {read : ℕ → ℕ} (lt : ∀ i, read i < steps k) (next : ∀ i, O (i + 1) = fun s => (w i s).O (x s))
    (valid : ∀ i s e e', (w i s).O (x s) e e' ∈ 𝒜)
    (fits : ∀ i, ∀ s < steps k, (w i s).Fits (tower (order k s)) (tower (order k s + 1)) θ) (n : ℕ)
    (published : ∀ i < n, ∀ s < steps k, ∀ c e,
      (G.advance (read i) s (O i s) (W i) (G.current (G.data D w i) (w i) s) c + (w i s).value (x s) c) e ∈ code T)
    (u : N → F2) (e) :
    Explained 𝒜 T (n * ((3 * Fintype.card (Bool × Z)) ^ (k + 1) * θ))
      (G.decode (O n) (G.data D w n) u e + G.decode (O 0) D (u ᵥ* product W n) e) := by
  induction n generalizing u with
  | zero =>
    rw [show product W 0 = 1 by simp [product], vecMul_one, data, ZModModule.add_self]
    exact .of_noise zero_mem_compression
  | succ n ih =>
    have one := G.round mono below (O n) (G.data D w n) (w n) x (W n) (lt n) (valid n) (fits n) (published n n.lt_succ_self) u e
    rw [Nat.succ_mul n, product_succ, ← vecMul_vecMul, next, data]
    refine ((ih (fun i hi => published i (by omega)) (u ᵥ* W n)).add one).congr ?_
    rw [Pi.add_apply]
    cancel_pairs

end MergeProgram
end PlainMinRank.Program
