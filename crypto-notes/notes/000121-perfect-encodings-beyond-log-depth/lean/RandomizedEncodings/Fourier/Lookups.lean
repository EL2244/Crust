import RandomizedEncodings.Fourier.Transform
import RandomizedEncodings.Fourier.TopBit
import RandomizedEncodings.Calls.Masking
import RandomizedEncodings.Calls.Coefficients

/-! # From a nearly local matrix to an encoding by lookups -/

noncomputable section

namespace RandomizedEncodings.Fourier

open Complexity Finset Matrix Junk

variable {Y P : Type} [Fintype P]

/-- The address bits are sums of bits of `τ`. -/
theorem parities_mem_lookupsOf {L : Type} [Finite L] {ℓ p : ℕ} (hL : Nat.card L ≤ ℓ) (hP : Fintype.card P ≤ p)
    (τ : Y → P → F2) (ω : L → P → F2) :
    (lookup fun y => parities ω (τ y)) ∈ lookupsOf ℓ (sumsOf p (Set.range fun l y => τ y l)) := by
  refine ⟨L, inferInstance, fun i y => ω i ⬝ᵥ τ y, hL, fun i => ?_, rfl⟩
  simp only [dotProduct, ← smul_eq_mul, F2.sum_smul_eq]
  exact sum_mem_sumsOf ((card_le_univ _).trans hP) fun l _ => ⟨l, rfl⟩

/-- Let a functionality be given by a matrix `F` of the masked state, and let `2 ^ p F` be local apart from junk of
width `n`. Then it has an encoding by one lookup for each result, `p + 1` for each dimension of the junk, and one for
each bit of the masked state. -/
theorem NearlyLocal.encodedBy {ι M : Type} [Finite ι] [Fintype M] {a n m p p' : ℕ} {ω : ι → Fin a → P → F2}
    {F : (P → F2) → Matrix ι M F2} (h : NearlyLocal ω n fun x => (F x).map fun b => 2 ^ p * (b.val : ℤ))
    {A : Functionality Y ι} {τ : Y → P → F2} (hA : ∀ μ, ∀ f ∈ A, ∃ z, ∀ y, f y = F (τ y + μ) *ᵥ z)
    (hn : n ≤ 2 ^ m) (hM : Fintype.card M ≤ 2 ^ m) (hP : Fintype.card P ≤ p') :
    EncodedBy A (lookupsOf (a + 1) (sumsOf p' (Set.range fun l y => τ y l))) (p' + (Nat.card ι + n * (p + 1)))
      (m + (m + 3) * (p + 2) + 2 * p' + 1) (m + (m + 3) * (p + 2) + 2 * p' + 1) := by
  obtain ⟨κ, _, ω', Z, S, hκ, hZ, hS, hG⟩ := h
  let mod {α β : Type} (H : Matrix α β ℤ) : Matrix α β (Number p) := H.map Int.cast
  let G (x : P → F2) := ((F x).map fun b => 2 ^ p * (b.val : ℤ)) + Z x * S x
  -- For each mask, the encoder first finds an argument `z` for the function that it has been given.
  choose argument argument_depth hargument using fun μ => exists_coefficients (k := m)
    (LinearMap.pi fun w : Y × ι => LinearMap.proj w.2 ∘ₗ (F (τ w.1 + μ)).mulVecLin) (by simpa using hM)
  let C : ι ⊕ κ × Fin (p + 1) → Call Y :=
    Sum.elim (fun i => lookup fun y => parities (ω i) (τ y)) fun j => lookup fun y => parities (ω' j.1) (τ y)
  have row {α β L : Type} [Fintype β] {ω : α → L → P → F2} {H : (P → F2) → Matrix α β ℤ}
      (hH : IsLocal (fun i => parities (ω i)) H) {i x x'} (e : parities (ω i) x = parities (ω i) x') (μ w) :
      (mod (H (x + μ)) *ᵥ w) i = (mod (H (x' + μ)) *ᵥ w) i :=
    sum_congr rfl fun j _ => congrArg (fun c : ℤ => (c : Number p) * w j) <| hH i j <|
      funext fun l => by simpa only [parities, dotProduct_add, add_left_inj] using congrFun e l
  have encodes := Encodes.of_masked (A := A) (C := C) (T := 0 + m + (m + 3) * (p + 2)) τ
    (fun μ f r y => send (mod (G (τ y + μ))) (mod (Z (τ y + μ))) (mod (S (τ y + μ))) (argument μ fun w => f w.1 w.2) r)
    (fun x => receive (mod (Z x)))
    (fun μ => ⟨Nat.card_sum.symm, ?mem, ?correct, fun _ _ _ _ _ e => send_injective _ _ _ _ e⟩)
    (fun μ y j => hasDepth_send _ _ _ (hκ.trans hn) hM
      ((argument_depth μ).apply (e := 0) fun w => HasDepth.argument w.1 w.2) HasDepth.coin j)
    fun x => hasMapDepth_receive _ (hκ.trans hn)
  case mem =>
    rintro f - r (i | ⟨c, b⟩) y y' e
    · simp only [send, row (H := G) hG e, row hZ e]
    · simp only [send, row hS e]
  case correct =>
    intro f hf r y
    obtain ⟨z, hz⟩ := hA μ f hf
    obtain rfl : f = _ := funext hz
    refine (receive_send _ _ _ (F := F (τ y + μ)) ?_ _ r).trans (funext fun i => congrFun (hargument μ z) (y, i))
    ext i j
    simp only [mod, G, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_sum, Int.cast_natCast, Int.cast_ofNat]
  have hP' : Nat.card P ≤ p' := by simpa using hP
  refine ((encodes.encodedBy (.refl (T := 0) (D := 0) Set.mem_range_self)).weaken ?_).mono ?_ (by omega) (by omega)
  · rintro _ ⟨l | i | j, rfl⟩
    · classical
      exact ⟨_, parities_mem_lookupsOf (by simp) hP τ fun _ : Unit => Pi.single l 1,
        fun f hf y y' e => hf (by simpa [parities] using congrFun e ())⟩
    · exact ⟨_, parities_mem_lookupsOf (by simp) hP τ (ω i), subset_rfl⟩
    · exact ⟨_, parities_mem_lookupsOf (by simp) hP τ (ω' j.1), subset_rfl⟩
  · rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := κ)]
    gcongr

end RandomizedEncodings.Fourier
