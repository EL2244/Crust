import SailArm.Chain
/-! # The decoders -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxRecDepth 100000
set_option maxHeartbeats 0
decoder_table __DecodeA64_DataProcImm
decoder_table __DecodeA64_DataProcReg
decoder_table __DecodeA64_BranchExcSys
decoder_table __DecodeA64_LoadStore
decoder_table __DecodeA64_DataProcFPSIMD

end SailArm
