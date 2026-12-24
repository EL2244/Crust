import SailX86.Rows
import SailX86.ProductsVex
import SailX86.ProductsEvex
import SailX86.ProductsEvex2
import SailX86.ProductsPackV
import SailX86.ProductsPackE
import SailX86.ProductsAes
import SailX86.ProductsAesAffine
import Isa.X86.Decode.Products
/-! # The rows of Decode/Products -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option hygiene false in
local macro_rules | `(tactic| needs_ok) => `(tactic| first | exact List.forall_mem_nil _ | (simp [needs, vI, vexOps, evexOps, VH.vl, hh, ok]; done))
theorem vexProducts_ok : ∀ r ∈ vexProducts, r.Sound := by
  rows [vexProducts]
  · vrow vPacksswb []
  · vrow vPackuswb []
  · vrow vPackssdw []
  · vrow vMullw []
  · vrow vSubusb []
  · vrow vMinub []
  · vrow vMaxub []
  · vrow vMulhuw []
  · vrow vMulhw []
  · vrow vMaddwd []
  · vrow vMaddubsw []
  · vrow vMulhrsw []
  · vrow vPackusdw []
  · vrow vMinuw []
  · vrow vMinud []
  · vrow vMaxuw []
  · vrow vMulld []
  · vrow vAesenc128 [.aesni]
  · vrow vAesenc256 [.vaes]
  · vrow vAesenclast128 [.aesni]
  · vrow vAesenclast256 [.vaes]
  · vrow vAffine [.gfni]
theorem evexProducts_ok : ∀ r ∈ evexProducts, r.Sound := by
  rows [evexProducts]
  · erow ePacksswb [.avx512]
  · erow ePackuswb [.avx512]
  · erow eMullw [.avx512]
  · erow eSubusb [.avx512]
  · erow eMinub [.avx512]
  · erow eMaxub [.avx512]
  · erow eMulhuw [.avx512]
  · erow eMulhw [.avx512]
  · erow eMaddwd [.avx512]
  · erow eMaddubsw [.avx512]
  · erow eMulhrsw [.avx512]
  · erow ePackusdw [.avx512]
  · erow eMinuw [.avx512]
  · erow eMinud [.avx512]
  · erow eMaxuw [.avx512]
  · erow eMulld [.avx512]
  · erow eDpwssd [.avx512, .vnni]
  · erow eAesenc [.avx512, .vaes]
  · erow eAesenclast [.avx512, .vaes]
end SailX86
