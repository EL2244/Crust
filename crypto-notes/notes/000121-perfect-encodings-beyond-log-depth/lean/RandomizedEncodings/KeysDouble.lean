import RandomizedEncodings.Statements
import Shared.Probability.Uniform

/-! # Why keys on wires double (Section 2)

At `x = y = 0` the evaluator learns nothing about the keys for 1, so each choice of them is consistent with the same
view. Flipping `x` changes only the key for `x`, and reveals them all. So that key determines them. -/

noncomputable section

namespace RandomizedEncodings

theorem keys_double : KeysDouble := by
  intro t L length Coins Rest _ _ keyForX rest evaluate view wanted correct hides
  obtain ⟨r₀⟩ := ‹Nonempty Coins›
  let y : Str t := fun _ => false
  let keys (ones : Fin t → Str L) (g : Fin t) (b : Bool) : Str L := bif b then ones g else fun _ => false
  have consistent (ones) : ∃ r, rest (keys ones) r y = rest (keys fun _ _ => false) r₀ y := by
    obtain ⟨σ, h⟩ := exists_perm_of_law_eq (hides (keys fun _ _ => false) (keys ones) false y rfl)
    exact ⟨σ r₀, congrArg Prod.snd (h r₀)⟩
  choose r same using consistent
  have reveals : Function.LeftInverse (fun key => evaluate true y (key, rest (keys fun _ _ => false) r₀ y))
      fun ones => keyForX (keys ones) (r ones) true := fun ones => by
    rw [← same ones]
    exact correct (keys ones) true y (r ones)
  have count : 2 ^ (L * t) ≤ 2 ^ length := by simpa [pow_mul] using Fintype.card_le_of_injective _ reveals.injective
  exact mul_comm L t ▸ (Nat.pow_le_pow_iff_right one_lt_two).1 count

/-- The table on the front page meets the hypotheses, with a key for `x` of exactly `t · L` bits: the evaluator adds
the key for `y g` to the `g`th part of the key for `x`. -/
theorem xor_table (t L : ℕ) :
    let part (w : Str (t * L)) (g : Fin t) : Str L := fun i => w (finProdFinEquiv (g, i))
    let keyForX (K : Fin t → Bool → Str L) (r : Str (t * L)) (x : Bool) : Str (t * L) :=
      fun i => r i ^^ (x && (K i.divNat false i.modNat ^^ K i.divNat true i.modNat))
    let keysForY (K : Fin t → Bool → Str L) (r : Str (t * L)) (y : Str t) (g : Fin t) : Str L :=
      fun i => part r g i ^^ K g (y g) i
    (∀ K x y r g i, (part (keyForX K r x) g i ^^ keysForY K r y g i) = K g (x ^^ y g) i) ∧
      ∀ (K K' : Fin t → Bool → Str L) (x : Bool) (y : Str t), (fun g => K g (x ^^ y g)) = (fun g => K' g (x ^^ y g)) →
        (law fun r => (keyForX K r x, keysForY K r y)) = law fun r => (keyForX K' r x, keysForY K' r y) := by
  intro part keyForX keysForY
  have sum (K x y r) : keysForY K r y = fun g i => part (keyForX K r x) g i ^^ K g (x ^^ y g) i := by
    funext g i
    have e : ((finProdFinEquiv (g, i)).divNat, (finProdFinEquiv (g, i)).modNat) = (g, i) :=
      finProdFinEquiv.symm_apply_apply (g, i)
    simp only [keysForY, keyForX, part, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
    exact (by decide : ∀ (K : Bool → Bool) (r x y : Bool), (r ^^ K y) = (r ^^ (x && (K false ^^ K true)) ^^ K (x ^^ y)))
      (K g · i) _ _ _
  have uniform (K x) : law (keyForX K · x) = unif _ :=
    law_bijective (Function.Involutive.bijective fun r => by simp [keyForX])
  have simulated (K x y) : (law fun r => (keyForX K r x, keysForY K r y)) =
      law fun r : Str (t * L) => (r, fun g i => part r g i ^^ K g (x ^^ y g) i) := by
    simp only [sum K x]
    exact law_comp (uniform K x) fun r => (r, fun g i => part r g i ^^ K g (x ^^ y g) i)
  refine ⟨fun K x y r g i => ?_, fun K K' x y h => ?_⟩
  · simp [sum K x]
  · rw [simulated, simulated]
    simp only [show ∀ g, K g (x ^^ y g) = K' g (x ^^ y g) from congrFun h]

end RandomizedEncodings
