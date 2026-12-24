import RandomizedEncodings.Fourier.Pair
import RandomizedEncodings.Junk.Lines

/-!
# Shifting in the Fourier basis

The state is a string `x`, and the symbols are its parities. For each `ξ ≠ 0` they fall into pairs that differ by
`ξ ⬝ x`, so multiplication by `(-1) ^ (ξ ⬝ x)` is local apart from a little junk. By Fourier inversion, `2 ^ p` times a
shift by `x` is a signed sum of these multiplications.
-/

noncomputable section

namespace RandomizedEncodings.Fourier

open Complexity Finset Matrix Junk

variable {P ι ι' M M' : Type} [Fintype P] {a n : ℕ}

/-- An address made of parities of the state. -/
def parities {L : Type} (ω : L → P → F2) (x : P → F2) : L → F2 := fun l => ω l ⬝ᵥ x

/-- `F` is local apart from junk `Z S` of width `n`. The matrix `Z` is local too, and each row of `S` depends on `a + 1`
parities. -/
def NearlyLocal (ω : ι → Fin a → P → F2) (n : ℕ) (F : (P → F2) → Matrix ι M ℤ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (ω' : κ → Option (Fin a) → P → F2) (Z : (P → F2) → Matrix ι κ ℤ)
    (S : (P → F2) → Matrix κ M ℤ), Fintype.card κ ≤ n ∧ IsLocal (fun i => parities (ω i)) Z ∧
      IsLocal (fun c => parities (ω' c)) S ∧ IsLocal (fun i => parities (ω i)) fun x => F x + Z x * S x

/-- Rows and columns may be repeated and scaled. The same junk serves all the copies. -/
theorem NearlyLocal.scale {ω : ι → Fin a → P → F2} {F : (P → F2) → Matrix ι M ℤ} (h : NearlyLocal ω n F)
    (row : ι' → ι) (column : M' → M) (b : ι' → ℤ) (b' : M' → ℤ) :
    NearlyLocal (fun i => ω (row i)) n fun x => of fun i m => b i * F x (row i) (column m) * b' m := by
  obtain ⟨κ, _, ω', Z, S, hn, hZ, hS, hF⟩ := h
  refine ⟨κ, inferInstance, ω', fun x => of fun i c => b i * Z x (row i) c,
    fun x => of fun c m => S x c (column m) * b' m, hn, fun i c => (hZ (row i) c).comp_left (b i * ·),
    fun c m => (hS c (column m)).comp_left (· * b' m), fun i m x x' e => ?_⟩
  simpa only [Matrix.add_apply, Matrix.mul_apply, of_apply, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    using congrArg (b i * · * b' m) (hF (row i) (column m) e)

/-- The junk of each term of a sum is kept separately. -/
theorem NearlyLocal.sum {β : Type} [Fintype β] {ω : ι → Fin a → P → F2} {F : β → (P → F2) → Matrix ι M ℤ}
    (h : ∀ b, NearlyLocal ω n (F b)) : NearlyLocal ω (Fintype.card β * n) fun x => ∑ b, F b x := by
  choose κ _ ω' Z S hn hZ hS hF using h
  refine ⟨Σ b, κ b, inferInstance, fun c => ω' c.1 c.2, fun x => of fun i c => Z c.1 x i c.2,
    fun x => of fun c m => S c.1 x c.2 m, ?_, fun i c => hZ c.1 i c.2, fun c => hS c.1 c.2, fun i m x x' e => ?_⟩
  · simpa using sum_le_sum fun b (_ : b ∈ univ) => hn b
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => hF b i m e

/-- The positions of a batch. The address of a position consists of the parities given by its first components. -/
abbrev Position (P : Type) (a : ℕ) : Type := Fin a → (P → F2) × F2

variable [DecidableEq P]

/-- Multiplication by `(-1) ^ (ξ ⬝ x)`. The positions fall into blocks, and each block is a copy of Lemma 9.2. -/
theorem nearlyLocal_sign (t : ℕ) (ξ : P → F2) :
    NearlyLocal (fun (j : Position P (32 * t)) l => (j l).1) (4 * Fintype.card (Position P (32 * t)) / 2 ^ t)
      fun x => sign (ξ ⬝ᵥ x) • (1 : Matrix _ (Position P (32 * t)) ℤ) := by
  by_cases hξ : ξ = 0
  · exact ⟨Empty, inferInstance, nofun, fun _ => 0, fun _ => 0, by simp, .const 0, .const 0,
      fun _ _ _ _ _ => by simp [hξ]⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, ξ l ≠ 0 := Function.ne_iff.1 hξ
  obtain ⟨Rep, _, _, rep, e, he⟩ : ∃ (Rep : Type) (_ : Fintype Rep) (_ : DecidableEq Rep) (rep : Rep → P → F2)
      (e : (P → F2) ≃ Rep × F2), ∀ w, rep (e w).1 + (e w).2 • ξ = w :=
    ⟨{w : P → F2 // w l₀ = 0}, inferInstance, inferInstance, Subtype.val, (parallelLines hl₀).symm,
      (parallelLines hl₀).apply_symm_apply⟩
  obtain ⟨κ, _, Z, S, hκ, hZ, hF⟩ := exists_pair t
  let block (j : Position P (32 * t)) : Fin (32 * t) → Rep := fun l => (e (j l).1).1
  let place (j : Position P (32 * t)) : Fin (32 * t) → F2 × F2 := fun l => ((e (j l).1).2, (j l).2)
  let state (b : Fin (32 * t) → Rep) (x : P → F2) : (Fin (32 * t) → F2) × F2 := (fun l => rep (b l) ⬝ᵥ x, ξ ⬝ᵥ x)
  have address (j x) : pairAddress (place j) (state (block j) x) = parities (fun l => (j l).1) x := funext fun l => by
    rw [parities, ← he (j l).1, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm _ (ξ ⬝ᵥ x)]
    rfl
  have same {j j'} (h : block j' = block j) : place j = place j' ↔ j = j' :=
    ⟨fun h' => funext fun l => Prod.ext (e.injective (Prod.ext (congrFun h l).symm (congrArg (fun p => (p l).1) h')))
      (congrArg (fun p => (p l).2) h'), congrArg place⟩
  refine ⟨(Fin (32 * t) → Rep) × κ, inferInstance, fun c l => l.elim ξ fun l => rep (c.1 l),
    fun x => of fun j c => if block j = c.1 then Z (state (block j) x) (place j) c.2 else 0,
    fun x => of fun c j => if block j = c.1 then S (state c.1 x) c.2 (place j) else 0,
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).2 ?_, fun j c x x' h => ?_, fun c j x x' h => ?_,
    fun j j' x x' h => ?_⟩
  · rw [Fintype.card_fun (α := Fin (32 * t)), Fintype.card_prod (P → F2), Fintype.card_congr e]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [mul_assoc, mul_assoc _ 2 2, mul_pow, mul_left_comm 4]
    exact Nat.mul_le_mul_left _ hκ
  · simp only [of_apply, hZ _ _ ((address j x).trans (h.trans (address j x').symm))]
  · have : state c.1 x = state c.1 x' := Prod.ext (funext fun l => congrFun h (some l)) (congrFun h none)
    simp only [of_apply, this]
  · have within := hF _ (place j') ((address j x).trans (h.trans (address j x').symm))
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at within ⊢
    by_cases hb : block j' = block j
    · simpa only [same hb, ite_eq_left hb] using within
    · simp [hb, show j ≠ j' from fun h => hb (h ▸ rfl)]

/-- The characters are orthogonal. -/
theorem sum_sign (w : P → F2) : ∑ ξ : P → F2, sign (ξ ⬝ᵥ w) = if w = 0 then 2 ^ Fintype.card P else 0 := by
  split_ifs with hw
  · simp [hw]
  · obtain ⟨l, hl⟩ : ∃ l, w l ≠ 0 := Function.ne_iff.1 hw
    exact AddChar.sum_eq_zero_of_ne_one (ψ := sign.compAddMonoidHom (.mk' (· ⬝ᵥ w) (add_dotProduct · · w)))
      (AddChar.ne_one_iff.2 ⟨Pi.single l 1, by simp +decide [F2.eq_one_of_ne_zero hl]⟩)

variable {S W : Type}

/-- The matrix of a batch of shift calls at the state `x`. Its columns are the entries of their tables. -/
def shiftMatrix (J : Type) [DecidableEq J] (s : S → P → F2) (γ : S → W → F2) (x : P → F2) :
    Matrix (J × S) (W × J × (P → F2)) F2 := of fun i m => if (i.1, s i.2 + x) = m.2 then γ i.2 m.1 else 0

/-- `2 ^ p` times a batch of shifts is nearly local. The junk is paid for once for each term, whatever the number of
results. -/
theorem nearlyLocal_shiftMatrix [Fintype W] (t : ℕ) (s : S → P → F2) (γ : S → W → F2) :
    NearlyLocal (fun (i : Position P (32 * t) × S) l => (i.1 l).1)
      (Fintype.card ((P → F2) × W) * (4 * Fintype.card (Position P (32 * t)) / 2 ^ t))
      fun x => (shiftMatrix (Position P (32 * t)) s γ x).map fun b => 2 ^ Fintype.card P * (b.val : ℤ) := by
  have := Classical.decEq W
  have terms := NearlyLocal.sum fun b : (P → F2) × W => (nearlyLocal_sign t b.1).scale
    (fun i : Position P (32 * t) × S => i.1) (fun m : W × Position P (32 * t) × (P → F2) => m.2.1)
    (fun i => (γ i.2 b.2).val * sign (b.1 ⬝ᵥ s i.2)) fun m => if m.1 = b.2 then sign (b.1 ⬝ᵥ m.2.2) else 0
  refine (congrArg (NearlyLocal _ _) (funext fun x => ?_)).mp terms
  ext ⟨j, σ⟩ ⟨l, j', w⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, of_apply, Matrix.map_apply, shiftMatrix, Prod.mk.injEq]
  by_cases hj : j = j'
  · have cancels : s σ + x + w = 0 ↔ s σ + x = w := by rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
    simp only [hj, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_ite, mul_zero, sum_ite_eq, mem_univ,
      ite_true, true_and]
    simp only [mul_assoc, ← sign.map_add_eq_mul, ← dotProduct_add, ← Finset.mul_sum, ← add_assoc, sum_sign, cancels]
    split_ifs
    · exact mul_comm _ _
    · simp
  · simp [hj]

end RandomizedEncodings.Fourier
