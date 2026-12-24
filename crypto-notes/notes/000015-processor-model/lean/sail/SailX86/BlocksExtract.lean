import SailX86.BlocksBase
/-! # Extraction by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem evexExtract_ok : ∀ r ∈ evexExtract, r.Sound := by
  rows [evexExtract]
  · e_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals
      e_run [Vec.extractElem, List.range, List.range.loop, List.map, mv_imm2, i0] [i0]
      post_store
      · exact bytes_one (by omega) (by simp only [Vec.pack, if_true]; elems [hr]; all_goals slices)
      · sail_inv
  · e_open
    all_goals two_bits
    all_goals (e_run [Vec.extractBlock, mv_imm2, mv_imm4, i0, i1] [i0, i1]; first | (have := kf; store_words) | (post_plain; unmasked 32; each_j))
  · e_open
    all_goals two_bits
    all_goals (e_run [Vec.extractBlock, mv_imm2, mv_imm4, i0, i1] [i0, i1]; first | (have := kf; store_words) | (post_plain; unmasked 64; each_j))
  · e_open
    all_goals rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (e_run [Vec.extractBlock, mv_imm2, i0] [i0]; first | (have := kf; store_words) | (post_plain; unmasked 64; each_j))

end SailX86
