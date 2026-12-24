import SailX86.Rows
import SailX86.ShufflesVex
import SailX86.ShufflesUnpack
import SailX86.ShufflesPerm
import SailX86.ShufflesPerm2
import SailX86.ShufflesEvex
import Isa.X86.Decode.Shuffles
/-! # The rows of Decode/Shuffles -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem vexShuffles_ok : ∀ r ∈ vexShuffles, r.Sound := by
  rows [vexShuffles]
  · vrow vShufps []
  · vrow vUnpcklbw []
  · vrow vUnpckldq []
  · vrow vUnpckhbw []
  · vrow vUnpckhwd []
  · vrow vUnpckhdq []
  · vrow vPerm2i128 []
theorem evexShuffles_ok : ∀ r ∈ evexShuffles, r.Sound := by
  rows [evexShuffles]
  · erow eShufps [.avx512]
  · erow eUnpcklbw [.avx512]
  · erow eUnpcklwd [.avx512]
  · erow eUnpckldq [.avx512]
  · erow eUnpckhbw [.avx512]
  · erow eUnpckhwd [.avx512]
  · erow eUnpckhdq [.avx512]
  · erow eShufpd [.avx512]
  · erow ePermd [.avx512]
  · erow ePermq [.avx512]
  · erow ePermi2b [.avx512, .vbmi]
  · erow ePermi2w [.avx512]
  · erow ePermi2d [.avx512]
  · erow ePermt2w [.avx512]
  · erow ePermt2d [.avx512]
  · erow eMultishift [.avx512, .vbmi]
  · erow ePermb [.avx512, .vbmi]
  · erow ePermw [.avx512]
  · erow eAlignq [.avx512]
  · erow ePermilpd [.avx512]
  · erow eShufi64x2 [.avx512]

end SailX86
