import Vrf.Lattice.Exec.Statement
import Fips204.Proof.Keccak
/-! # SHAKE on byte arrays begins the streams of note 000001 -/
namespace Vrf.Lattice.Exec
open Standards
theorem Shake.size (F M n) : (Shake.onBytes F M n).size = n := by simp [Shake.onBytes, ByteArray.size]
theorem Shake.get {F : Bits → (d : ℕ) → Vector Bool d} {f : Common.Bytes → ℕ → Fin 256} (e : ∀ M n, ((List.range n).map (f M)).map (BitVec.ofFin (w := 8)) =
    (bytesOfBitsLsb (F (bitsOfBytesLsb (M.map .ofFin)) (8 * n))).toList) (M n i) (h : i < (Shake.onBytes F M n).size) :
    (Shake.onBytes F M n)[i].toFin = f M i := by
  have hn : i < n := Shake.size F M n ▸ h
  have := congrArg (·[i]?) (e M n)
  simp only [List.getElem?_map, List.getElem?_range hn, Option.map_some, Vector.getElem?_toList, Vector.getElem?_eq_getElem hn,
    Option.some.injEq] at this
  show UInt8.toFin ((Shake.onBytes F M n).data[i]) = _
  simp only [Shake.onBytes, Array.getElem_map, Vector.getElem_toArray, ← this]; rfl
open Fips204.Keccak Fips204.Adapt in
theorem shake_serves : ShakeServes := fun _ => by
  have s : suffix 0x1F = [true, true, true, true] := by decide
  have a := sponge_take (r := 168) (d := 0x1F) (by decide)
  have b := sponge_take (r := 136) (d := 0x1F) (by decide)
  rw [s] at a b
  rw [shake128_form, shake256_form]
  exact ⟨⟨fun x n i => Shake.get (F := Fips202.SHAKE128) a x n i, Shake.size _⟩,
    fun x n i => Shake.get (F := Fips202.SHAKE256) b x n i, Shake.size _⟩
end Vrf.Lattice.Exec
