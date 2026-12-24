import Vrf.Ring.Proof.Circuit
/-! Five rounds from the zero state do not end in it, so no witness is the zero string. -/
namespace Vrf.Ring
open Vrf.Ascon
private theorem step0 : round 6 (0 : State (ZMod 2)) = ![lane 0x0012c96000000096, lane 0x000000012c000426, lane 0xa7ffffffffffff20, lane 0x25cb000000000096, lane 0x0000000000000000] := by
  funext i j; revert i j; decide +kernel
private theorem step1 : round 7 ![lane 0x0012c96000000096, lane 0x000000012c000426, lane 0xa7ffffffffffff20, lane 0x25cb000000000096, lane 0x0000000000000000] = ![lane 0x822dfcc31b4f69a1, lane 0xa77b7d9e4f4fdc77, lane 0x8d600001beb00650, lane 0xba4f7e816f046d16, lane 0x49169603754ae13f] := by
  funext i j; revert i j; decide +kernel
private theorem step2 : round 8 ![lane 0x822dfcc31b4f69a1, lane 0xa77b7d9e4f4fdc77, lane 0x8d600001beb00650, lane 0xba4f7e816f046d16, lane 0x49169603754ae13f] = ![lane 0x656c7838d5739fb4, lane 0xeb1b4b44a3c1e4c4, lane 0x78ddd35a9916dddb, lane 0x3f2bb44ffd24eea3, lane 0x88ba4c0b07595d06] := by
  funext i j; revert i j; decide +kernel
private theorem step3 : round 9 ![lane 0x656c7838d5739fb4, lane 0xeb1b4b44a3c1e4c4, lane 0x78ddd35a9916dddb, lane 0x3f2bb44ffd24eea3, lane 0x88ba4c0b07595d06] = ![lane 0x5902f82cdbc41cc0, lane 0xb27f29ba4046767a, lane 0x2d4f1caea3d4fb15, lane 0x9783dca76d288e36, lane 0xf69e5c2d2ad12297] := by
  funext i j; revert i j; decide +kernel
private theorem step4 : round 10 ![lane 0x5902f82cdbc41cc0, lane 0xb27f29ba4046767a, lane 0x2d4f1caea3d4fb15, lane 0x9783dca76d288e36, lane 0xf69e5c2d2ad12297] = ![lane 0x4b7cfef46c3b6a2d, lane 0xab5f0e7abd951ad8, lane 0xacb960b91d988a27, lane 0x0bfc355eb43d342f, lane 0xfbbfa9d4638c2414] := by
  funext i j; revert i j; decide +kernel
theorem five_rounds_zero : fwd 6 5 (0 : State (ZMod 2)) ≠ 0 := by
  show round 10 (round 9 (round 8 (round 7 (round 6 0)))) ≠ 0
  rw [step0, step1, step2, step3, step4]
  intro h; have := congrFun (congrFun h 0) 0; revert this; decide +kernel
theorem honest_ne_zero {c : Fin 9 → ℕ} (h h' : State (ZMod 2)) (k i) : (Wires.honest h h' k i : Wires c (ZMod 2)).write ≠ 0 := fun e => by
  have a : fwd 0 6 (h + k.in) = 0 := funext₂ fun a b => congrFun e (.state 1 a b)
  have b : fwd 6 5 (fwd 0 6 (h + k.in)) = 0 := funext₂ fun a b => congrFun e (.state 2 a b)
  exact five_rounds_zero (a ▸ b)
end Vrf.Ring
