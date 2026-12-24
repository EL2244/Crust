import Vrf.Ring.Statement.Circuit
import Vrf.Math.Ascon.Degree
/-! The public key of member 0 in rust/tests/vectors.txt, at the point SHAKE128(5). -/
namespace Vrf.Ring.Witness
open Vrf.Ascon
def key0 : Ring.Key (ZMod 2) := ⟨lane 0x5b148f62669a1a14, lane 0x32e9180c5da2727b, fun j => lane 0x6936f983 j.val⟩
theorem vectorF : asconF key0 (words ![0x6a90c1c035a62b4c, 0xd0d8ab0010d600e0, 0xd62a8a106c8b49b, 0xfcd36b93c5c80e20, 0x80fbc8776c6ed7f1]) =
    words ![0x93d3fd3ca00c85dc, 0x5e07c596ce0af37e, 0x49ee7285a9d6d6d9, 0x6ef436fa5807d3b7, 0xd45d45fb54327367] := by
  have a : words ![0x6a90c1c035a62b4c, 0xd0d8ab0010d600e0, 0xd62a8a106c8b49b, 0xfcd36b93c5c80e20, 0x80fbc8776c6ed7f1] + key0.in =
      words ![0x31844ea2533c3158, 0xd0d8ab0010d600e0, 0xd62a8a16ffe4d18, 0xfcd36b93c5c80e20, 0xb212d07b31cca58a] := by
    ext i j; revert i j; decide +kernel
  have := words_fwd 12 ![0x31844ea2533c3158, 0xd0d8ab0010d600e0, 0xd62a8a16ffe4d18, 0xfcd36b93c5c80e20, 0xb212d07b31cca58a]
  rw [asconF, a, perm_eq, ← this]
  generalize h : fwdW 12 ![0x31844ea2533c3158, 0xd0d8ab0010d600e0, 0xd62a8a16ffe4d18, 0xfcd36b93c5c80e20, 0xb212d07b31cca58a] = l
  have e : l = [0x93d3fd3ca00c85dc, 0x5e07c596ce0af37e, 0x49ee7285a9d6d6d9, 0xbdfc5131a1b55c68, 0x16ff5efe2cb23174] := by rw [← h]; decide +kernel
  subst e
  ext i j; revert i j; decide +kernel
end Vrf.Ring.Witness
