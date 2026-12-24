import MerklePuzzles.Definitions.Construction
import MerklePuzzles.Models.Writing

/-!
# Writing loses nothing

Different values are written as different strings, for every type that the statements use. So a solver has to give its
whole answer, and Eve sees the whole of both messages.
-/

namespace MerklePuzzles

/-- A value is determined by the bits that are written for it. -/
abbrev WrittenFaithfully (X : Type) [Written X] : Prop := Function.Injective (wires (X := X))

variable {X Y : Type} [Written X] [Written Y]

theorem faithful_bool : WrittenFaithfully Bool := fun _ _ same => congrArg (bitAt · 0) same

theorem faithful_prod (hX : WrittenFaithfully X) (hY : WrittenFaithfully Y) : WrittenFaithfully (X × Y) :=
  fun p q same => Prod.ext
    (hX (funext fun i => by simpa [bitAt_prod] using congrArg (bitAt · i) same))
    (hY (funext fun i => by simpa [bitAt_prod] using congrArg (bitAt · (Written.length X + i)) same))

theorem faithful_array (h : WrittenFaithfully X) (m : ℕ) : WrittenFaithfully (Fin m → X) := fun x y same =>
  funext fun j => h (funext fun i => by rw [← bitAt_entry x, ← bitAt_entry y, same])

theorem faithful_option (h : WrittenFaithfully X) : WrittenFaithfully (Option X) := fun x y same => by
  have flag := congrArg (bitAt · 0) same
  cases x <;> cases y <;> simp [bitAt_none, bitAt_some] at flag ⊢
  exact h (funext fun i => by simpa [bitAt_some] using congrArg (bitAt · (i + 1)) same)

/-- A number up to `m` is determined by as many bits as `m` has. -/
private theorem eq_of_bits {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (same : ∀ i : Fin m.size, a.testBit i = b.testBit i) : a = b := by
  have := m.lt_size_self
  have low := congrArg Nat.ofBits (funext same)
  rwa [Nat.ofBits_testBit, Nat.ofBits_testBit, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at low

theorem faithful_bounded (W : ℕ) : WrittenFaithfully (Bounded W) := fun y z same => by
  have := abs_le.1 y.2
  have := abs_le.1 z.2
  have : (y.val + W).toNat = (z.val + W).toNat := eq_of_bits (m := 2 * W) (by omega) (by omega)
    fun i => (wires_bounded y i).symm.trans ((congrFun same i).trans (wires_bounded z i))
  exact Subtype.ext (by omega)

theorem faithful_fin (m : ℕ) : WrittenFaithfully (Fin m) := fun u v same =>
  have digit (v : Fin m) (i : Fin m.size) : wires v i = v.val.testBit i := Vector.getElem_ofFn ..
  Fin.ext (eq_of_bits u.2.le v.2.le fun i => (digit u i).symm.trans ((congrFun same i).trans (digit v i)))

theorem faithful_residue (q : ℕ) [NeZero q] : WrittenFaithfully (ZMod q) := (faithful_fin _).comp number.injective

theorem faithful_table (J : Type) [Numbered J] (h : WrittenFaithfully X) : WrittenFaithfully (J → X) :=
  (faithful_array h _).comp (number (J := J)).symm.surjective.injective_comp_right

/-- What Eve is given in Merkle's protocol determines both messages. -/
theorem faithful_messages (C P J : Type) [Numbered C] [Numbered P] [Numbered J] (q D κ T m : ℕ) [NeZero q] :
    WrittenFaithfully (Merkle.AliceMessage (Table C P (Entry (ZMod q) D κ)) (Fin κ → ZMod q) T m ×
      Merkle.BobMessage J T m) :=
  have vector (d : ℕ) := faithful_array (faithful_residue q) d
  have index := faithful_table (C × P) (faithful_prod (vector (D + κ)) (faithful_array (vector (D + κ)) D))
  faithful_prod
    (faithful_array (faithful_array (faithful_prod index (faithful_array (faithful_option (vector _)) _)) _) _)
    (faithful_array (faithful_prod (faithful_array (faithful_option (faithful_fin _)) _)
      (faithful_prod (faithful_table _ (faithful_residue 2)) (faithful_residue 2))) _)

end MerklePuzzles
