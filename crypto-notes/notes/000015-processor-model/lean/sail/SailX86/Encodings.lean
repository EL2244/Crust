import SailX86.Reads
/-! # Encodings that the notes' code has, a sample of each form -/
namespace SailX86
open Isa.X86 Isa.X86.Dec
set_option maxRecDepth 100000
encodings sample "encodings.txt"
theorem sample_read : sample.all reads = true ∧ 1500 ≤ sample.length := by decide +kernel
/-- No row is empty. -/
theorem rows_hit : hits hd HRow.is HRow.ins legacyRows sample.legacy = true ∧ hits vhd VRow.is VRow.ins vexRows sample.vex = true ∧ hits ehd ERow.is ERow.ins evexRows sample.evex = true := by
  decide +kernel
end SailX86
