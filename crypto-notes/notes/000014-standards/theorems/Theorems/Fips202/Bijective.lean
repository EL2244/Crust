import Theorems.Fips202.State

/-! FIPS 202, sections 3 and 4: KECCAK-p is a permutation, because each step mapping is. -/
namespace Standards.Fips202
open Function
variable {b : ℕ}

instance {n : ℕ} {α : Type} [Finite α] : Finite (Vector α n) :=
  .of_injective (fun (X : Vector α n) (i : Fin n) => X[i]) fun _ _ h =>
    Vector.ext fun i hi => congrFun h ⟨i, hi⟩

theorem π_bijective : Bijective (π (b := b)) := by
  refine Finite.injective_iff_bijective.1 fun A A' h => StateArray.ext fun x y z => ?_
  have lane : Lane A x y = Lane A' x y := by rw [← Lane_π A, h, Lane_π]
  simpa [Lane] using congrArg (·[z]) lane

theorem χ_bijective : Bijective (χ (b := b)) := by
  refine Finite.injective_iff_bijective.1 fun A A' h => StateArray.ext fun x y z => ?_
  have row : Injective fun (a : Fin 5 → Bool) (x : Fin 5) =>
    a x ^^ ((a ((x + 1) mod 5) ^^ 1) && a ((x + 2) mod 5)) := by decide +kernel
  refine congrFun (row (a₁ := fun x => A[x, y, z]) (a₂ := fun x => A'[x, y, z]) (funext fun x => ?_)) x
  simpa only [χ, get_array] using congrArg (·[x, y, z]) h

variable [Width b]

theorem ρ_bijective : Bijective (ρ (b := b)) := by
  refine Finite.injective_iff_bijective.1 fun A A' h => StateArray.ext fun x y z => ?_
  rw [← ρ_moves A, h, ρ_moves]

theorem ι_bijective (ir : ℤ) : Bijective fun A : StateArray b => ι A ir :=
  Involutive.bijective fun A => StateArray.ext fun x y z => by
    simp only [get_ι]; split <;> simp

/-! θ acts on the parities of the columns as `T = 1 + X + X⁻¹ Z`, where `X` and `Z` are shifts. Modulo 2,
`T^64 = 1 + X^64 + X^(-64) Z^64`. Since `Z^64 = 1` on lanes, this acts on each row of five parities alone. -/

private def T (c : ℤ → ℤ → Bool) (x z : ℤ) : Bool := c x z ^^ (c (x - 1) z ^^ c (x + 1) (z - 1))

private theorem T_pow (k : ℕ) (c : ℤ → ℤ → Bool) (x z : ℤ) :
    T^[2 ^ k] c x z = (c x z ^^ (c (x - 2 ^ k) z ^^ c (x + 2 ^ k) (z - 2 ^ k))) := by
  induction k generalizing c x z with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_two, iterate_add_apply, ih, ih, ih, ih, pow_succ, mul_two]
    simp only [sub_add_cancel, add_sub_cancel_right, ← sub_sub, ← add_assoc]
    apply (by decide : ∀ a p q u v r : Bool,
      ((a ^^ (p ^^ q)) ^^ ((p ^^ (u ^^ r)) ^^ (q ^^ (r ^^ v)))) = (a ^^ (u ^^ v)))

private def plane (A : StateArray b) (x z : ℤ) : Bool := parity A (x mod 5) (z mod w b)

private theorem mod_mod (m k : ℤ) (n : ℕ) [NeZero n] : ((m mod n : Fin n) - k) mod n = (m - k) mod n :=
  Fin.ext (by rw [val_mod (_ - k), coe_mod]; simp)

private theorem plane_θ (A : StateArray b) : plane (θ A) = T (plane A) := by
  funext x z
  have hx : (x - 1) mod 5 = x mod 5 - 1 ∧ (x + 1) mod 5 = x mod 5 + 1 := by
    simp only [Fin.ext_iff, Fin.val_sub, Fin.val_add, val_mod]; simp; omega
  rw [plane, parity_eq]
  simp only [get_θ, T, plane, hx, mod_mod, parity_eq A (x mod 5)]
  grind

theorem θ_bijective : Bijective (θ (b := b)) := by
  refine Finite.injective_iff_bijective.1 fun A A' h => ?_
  have row : Injective fun (a : Fin 5 → Bool) (x : Fin 5) =>
    a x ^^ (a ((x - 2 ^ 6) mod 5) ^^ a ((x + 2 ^ 6) mod 5)) := by decide +kernel
  have hT : T^[2 ^ 6] (plane A) = T^[2 ^ 6] (plane A') := by
    change T^[63] (T _) = T^[63] (T _); rw [← plane_θ, h, plane_θ]
  have hp (x : Fin 5) (z : Fin (w b)) : parity A x z = parity A' x z := by
    have hw : (w b : ℤ) ∣ 64 := by
      exact (by decide : ∀ b ∈ _, (w b : ℤ) ∣ 64) b Width.mem
    have hz : ((z : ℤ) - 2 ^ 6) mod w b = z ∧ (z : ℤ) mod w b = z := by
      simp only [mod_eq_iff]; exact ⟨by simpa using hw, by simp⟩
    have hx (x : Fin 5) : (x : ℤ) mod 5 = x := by revert x; decide
    refine congrFun (row (a₁ := fun x => parity A x z) (a₂ := fun x => parity A' x z) (funext fun x => ?_)) x
    simpa only [T_pow, plane, hz, hx] using congrFun₂ hT x z
  refine StateArray.ext fun x y z => ?_
  have := congrArg (·[x, y, z]) h
  simpa only [get_θ, hp, Bool.xor_left_inj] using this

theorem Rnd_bijective (ir : ℤ) : Bijective fun A : StateArray b => Rnd A ir :=
  (ι_bijective ir).comp <| χ_bijective.comp <| π_bijective.comp <| ρ_bijective.comp θ_bijective

/-- 3 and 4: KECCAK-p[b, nr] is a permutation of the strings of length `b`. -/
theorem KECCAK_p_bijective (nr : ℕ) : Bijective (KECCAK_p b nr) := by
  have fold (L : List ℤ) : Injective fun A : StateArray b => L.foldl Rnd A := by
    induction L with
    | nil => exact injective_id
    | cons i L ih => exact ih.comp (Rnd_bijective i).1
  refine Finite.injective_iff_bijective.1 fun S S' h => ?_
  rw [KECCAK_p_eq, KECCAK_p_eq] at h
  exact LeftInverse.injective toBitString_toStateArray
    (fold _ (LeftInverse.injective toStateArray_toBitString h))

end Standards.Fips202
