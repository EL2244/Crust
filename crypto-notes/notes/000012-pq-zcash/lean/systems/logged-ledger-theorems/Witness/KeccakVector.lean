import Join.KeccakGates
/-! The twelve rounds of the gates of `keccak`, run on RFC 9861's first vector: TurboSHAKE128 of the empty string. -/
namespace LoggedLedger.Witness
open FlatLedger.Gate FlatLedger
/-- The state as a table, so that rounds are not recomputed. -/
def tab (s : KS) : Array (ZMod 2) := ((List.range 1600).map (store s)).toArray
def rounds (a : Array (ZMod 2)) : ℕ → Array (ZMod 2)
  | 0 => a
  | t + 1 => let b := rounds a t; tab (chiS (lin kOff (load fun n => b.getD n 0)) + rcs 3 t)
def first8 : List ℕ := let o := rounds (tab (load (bits (0x1f + 0x80 * 256 ^ 167)))) 12
  (List.range 8).map fun i => ((List.range 8).map fun j => (o.getD (8 * i + j) 0).val * 2 ^ j).sum
#guard first8 = [0x1e, 0x41, 0x5f, 0x1c, 0x59, 0x83, 0xaf, 0xf2]
example (t s) : round kL (rcs 3) t s = chiS (lin kOff s) + rcs 3 t := rfl
end LoggedLedger.Witness
