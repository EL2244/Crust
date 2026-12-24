import Standards.Fips203.Lemmas
import Standards.Fips204Second

/-! The conversions and the XOFs of the second text of FIPS 204 in closed form. -/
namespace Standards.Fips204Second
open Fips203 (𝔹 getElem_bytesOfBitsLsb)

private theorem add_bit : ∀ (x : Byte) (e : Fin 8) (c : Bool), (∀ j : Fin 8, e ≤ j → x[j] = false) →
    ∀ j : Fin 8, (x + (c.toNat * 2 ^ e.val : Nat))[j] = if j = e then c else x[j] := by decide +kernel

theorem getElem_BitsToBytes {α} (y : Vector Bool α) (i j : Nat) (hi : i < ceilDiv α 8) (hj : j < 8) :
    (BitsToBytes y)[i][j] = y[8 * i + j]?.getD false := by
  simp only [BitsToBytes, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine foldl_finRange (fun t (B : 𝔹 (ceilDiv α 8)) => ∀ i j (hi : i < ceilDiv α 8) (hj : j < 8),
    B[i][j] = if 8 * i + j < t then y[8 * i + j]?.getD false else false) (by simp) (fun t B ih i j hi hj => ?_) i j hi hj
    |>.trans (by grind)
  rw [Vector.getElem_set]
  split
  next e =>
    subst e
    refine (add_bit _ ⟨t % 8, by omega⟩ _ (fun j (h : t.val % 8 ≤ j.val) =>
      (ih _ j _ j.isLt).trans (by simp; omega)) ⟨j, hj⟩).trans ?_
    simp only [Fin.mk.injEq, Fin.getElem_fin, ih]
    grind
  next e => rw [ih]; grind

theorem BytesToBits_eq : @BytesToBits = @Fips203.BytesToBits := rfl

theorem toList_BytesToBits {α} (z : 𝔹 α) : (BytesToBits z).toList = bitsOfBytesLsb z := Fips203.BytesToBits_eq z

theorem BytesToBits.list_eq : BytesToBits.list = bitsOfBytesLsb := by
  funext z; simp [BytesToBits.list, toList_BytesToBits]

theorem wrapBits_eq (XOF str ℓ) : wrapBits XOF str ℓ = bytesOfBitsLsb (XOF str (8 * ℓ)) := by
  ext i hi j hj
  simp [wrapBits, getElem_BitsToBytes, getElem_bytesOfBitsLsb, show 8 * i + j < 8 * ℓ by omega]

/-- A longer output of the XOF begins with the shorter one. -/
def Extends (XOF : Bits → (n : Nat) → Vector Bool n) : Prop :=
  ∀ M m n i (hm : i < m) (hn : i < n), (XOF M m)[i] = (XOF M n)[i]

theorem extends_SHAKE128 : Extends Fips202.SHAKE128 := fun _ _ _ _ _ _ => by
  simp only [Fips202.SHAKE128, Fips202.KECCAK, Fips202.getElem_SPONGE]

theorem extends_SHAKE256 : Extends Fips202.SHAKE256 := fun _ _ _ _ _ _ => by
  simp only [Fips202.SHAKE256, Fips202.KECCAK, Fips202.getElem_SPONGE]

theorem getElem_Squeeze {XOF} (h : Extends XOF) (str e ℓ n i) (hi : i < ℓ) (hn : e + i < n) :
    (Squeeze XOF ⟨⟨str⟩, e⟩ ℓ).2[i] = (wrap XOF str n)[e + i] := by
  ext j hj
  simp only [Squeeze, getElem_slice, wrap, wrapBits_eq, getElem_bytesOfBitsLsb _ _ _ _ hj]
  exact h ..

end Standards.Fips204Second
