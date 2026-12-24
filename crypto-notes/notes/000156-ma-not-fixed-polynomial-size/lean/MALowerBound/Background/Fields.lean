import MALowerBound.Definitions.Oracles
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Search.Field
import Shared.Complexity.Machines.Time
import Shared.Complexity.Classes.Recognized

/-!
# Fields of characteristic two

They exist, and a field with polynomially many elements can be listed and computed with in polynomial time.
-/

noncomputable section

namespace MALowerBound.BinaryFields

open Complexity

variable (𝔽 : BinaryFields)

instance (κ : ℕ) : Fintype (𝔽 κ) := .ofEquiv _ 𝔽.bits.symm
instance (κ : ℕ) : DecidableEq (𝔽 κ) := Classical.decEq _

@[simp] theorem card_eq (κ : ℕ) : Fintype.card (𝔽 κ) = 2 ^ (κ + 1) := by
  simp [Fintype.card_congr (𝔽.bits (κ := κ))]

instance (κ : ℕ) : CharP (𝔽 κ) 2 := charP_of_card_eq_prime_pow (𝔽.card_eq κ)

@[simp] theorem bits_zero {κ : ℕ} (i : Fin (κ + 1)) : 𝔽.bits (0 : 𝔽 κ) i = false := by
  simpa using 𝔽.bits_add (0 : 𝔽 κ) 0 i

variable {𝔽} {α : Type} {e : α → Tree} {κ : α → ℕ}

@[ptime] theorem ptime_bits {x : ∀ a, 𝔽 (κ a)} (hx : PTime e x) : PTime e fun a => 𝔽.bits (x a) := hx

theorem ptime_of_bits {x : ∀ a, 𝔽 (κ a)} (hx : PTime e fun a => 𝔽.bits (x a)) : PTime e x := hx

@[ptime] theorem ptime_bit {x : ∀ a, 𝔽 (κ a)} {i : ∀ a, Fin (κ a + 1)} (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => 𝔽.bits (x a) (i a) := PTime.app _ i (ptime_bits hx) hi

@[ptime] theorem ptime_ofBits {b : ∀ a, Fin (κ a + 1) → Bool} (hb : PTime e b) : PTime e fun a => 𝔽.bits.symm (b a) :=
  ptime_of_bits (hb.congr fun _ => 𝔽.bits.apply_symm_apply _)

@[ptime] theorem bounded (hκ : PTime e κ) : Bounded e fun a => 𝔽 (κ a) :=
  .of_codes (β := fun a => Fin (κ a + 1) → Bool) (by ptime) (fun _ => 𝔽.bits) fun _ _ => rfl

@[ptime] theorem recognized (hκ : PTime e κ) : Recognized e fun a => 𝔽 (κ a) :=
  .of_codes (β := fun a => Fin (κ a + 1) → Bool) (by ptime) (fun _ => 𝔽.bits) (fun _ _ => rfl)
    fun _ => 𝔽.bits.surjective

@[ptime] theorem listed (hκ : PTime e κ) (small : PBound e fun a => 2 ^ κ a) : Listed e fun a => 𝔽 (κ a) :=
  .of_surjective (f := fun _ b => 𝔽.bits.symm b) (.words (l := fun a => κ a + 1) (by ptime) (small.mul (.const 2)))
    (by ptime) fun _ => 𝔽.bits.symm.surjective

@[ptime] theorem padd (hκ : PTime e κ) : PAdd e fun a => 𝔽 (κ a) where
  bounded := bounded hκ
  zero := ptime_of_bits (PTime.congr (f := fun _ _ => false) (by ptime) fun _ => funext 𝔽.bits_zero)
  add := ptime_of_bits <| by
    simp only [fun κ (x y : 𝔽 κ) => funext (𝔽.bits_add x y)]
    ptime

@[ptime] theorem pmul (hκ : PTime e κ) (small : PBound e fun a => 2 ^ κ a) : PMul e fun a => 𝔽 (κ a) := by
  have mul {α' : Type} {e' : α' → Tree} {κ : α' → ℕ} {x y : ∀ a, 𝔽 (κ a)} (hκ : PTime e' κ)
      (small : PBound e' fun a => 2 ^ κ a) (hx : PTime e' x) (hy : PTime e' y) : PTime e' fun a => x a * y a :=
    ptime_of_bits <| (𝔽.fast_mul.ptime (x := fun a => ⟨κ a, 𝔽.bits (x a), 𝔽.bits (y a)⟩) (by ptime) small).congr
      fun _ => by simp
  -- The unit is found by search, as the nonzero element that is its own square.
  refine ⟨bounded hκ, .of_unique (p := fun _ x => x ≠ 0 ∧ x * x = x) (listed hκ small) ?_ fun a x => ?_, ?_⟩
  · exact .and (by ptime) (.eq (mul (by ptime) (by ptime) .var .var) .var)
  · exact ⟨fun h => mul_left_cancel₀ h.1 (by simp [h.2]), fun h => by simp [h]⟩
  · exact mul (by ptime) (by ptime) (by ptime) (by ptime)

/-- Exhaustive search finds a polynomial basis of each field. -/
theorem nonempty : Nonempty BinaryFields := by
  have size := PTime.paddedBy_bound fun κ : ℕ => 2 ^ κ
  obtain ⟨K⟩ := ComputedExtension.of_small (e := paddedBy fun κ : ℕ => 2 ^ κ) (K := fun _ => ZMod 2) (n := (· + 1))
    (.const _) (.const _) (by ptime) Nat.succ_pos (size.pbound.mul (.const 2))
  let bit : ZMod 2 ≃ Bool := finTwoEquiv
  let bits (κ : ℕ) : K.L κ ≃ (Fin (κ + 1) → Bool) := (K.coordinates κ).toEquiv.trans (.piCongrRight fun _ => bit)
  have bit_add : ∀ b c, bit (b + c) = (bit b ^^ bit c) := by decide
  refine ⟨K.L, bits _,
    fun {κ} a b i => (congrArg (fun v => bit (v i)) (map_add (K.coordinates κ) a b)).trans (bit_add ..),
    (polyTimeIn_pow_iff (.const 2) (by ptime)).2 ?_⟩
  -- Passing between bits and coordinates is easy.
  have fast {α : Type} {e : α → Tree} {κ : α → ℕ} {x : ∀ a, K.L (κ a)} (hκ : PTime e κ) :
      PTime e x ↔ PTime e fun a => bits _ (x a) := by
    refine K.ptime_iff.trans ⟨fun h => ?_, fun h => ?_⟩
    · exact .lam (by ptime) (PTime.constCases (fun b => .const (bit b)) h.unlam)
    · exact .lam (by ptime) ((PTime.constCases (fun b => .const (bit.symm b)) h.unlam).congr
        fun _ => (bit.symm_apply_apply _).symm)
  have factors :=
    (PTime.paddedBy_self (T := fun p : Σ κ, (Fin (κ + 1) → Bool) × (Fin (κ + 1) → Bool) => 2 ^ p.1)).sigmaSnd
  refine (fast (by ptime)).1 (.mul (K.pfield.mul.pull Sigma.fst (PTime.pair (by ptime) (.paddedBy_bound _))) ?_ ?_)
  · exact (fast (by ptime)).2 (factors.fst.congr fun _ => Equiv.apply_symm_apply ..)
  · exact (fast (by ptime)).2 (factors.snd.congr fun _ => Equiv.apply_symm_apply ..)

end MALowerBound.BinaryFields
