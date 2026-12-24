import Concrete.TurboShake
/-! TurboSHAKE256 around the edges of its 136-byte blocks: the first 8 bytes of output, as a little-endian number, on n
bytes of the pattern 00 01 .. FA. The values are those of code/systems/ledger-theorem-no-oracle/shake_edges.out. -/
namespace TapeTheorems.Witness
theorem shake_edges : ∀ e ∈ [
    (0, 2055869794895428150),
    (1, 17432018162552018750),
    (17, 2240938898772507315),
    (134, 1983318639135990661),
    (135, 13676374174775011414),
    (136, 13768324693444745391),
    (137, 1488293262910271600),
    (271, 11325279001376532774),
    (272, 12988223303501751366),
    (273, 2829303444781946089),
    (407, 244257157708171493),
    (408, 14340164937522875570)],
    (TurboShake.hash ((List.range e.1).map fun i => Fin.ofNat 256 (i % 251))).val % 2 ^ 64 = e.2 := by
  rw [TurboShake.hash_eq_fast]; decide +kernel
end TapeTheorems.Witness
