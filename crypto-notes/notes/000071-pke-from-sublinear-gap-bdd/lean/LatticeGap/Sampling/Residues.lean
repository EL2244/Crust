import LatticeGap.Sampling.Modulus
import LatticeGap.Sampling.FloorGaussian
/-! # Rules that let `polytime` compute and sample modulo the chosen prime -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {n : α → ℕ} {q : ∀ a, Modulus (n a)} {c : α → ℚ} {w : α → ℝ}

@[ptime] theorem btime_modulus (hq : PTime e q) : BTime e fun a => (q a).val := hq

@[ptime] theorem padd_residue (hq : PTime e q) : PAdd e fun a => ZMod (q a).val := .binaryCode (btime_modulus hq)
@[ptime] theorem pmul_residue (hq : PTime e q) : PMul e fun a => ZMod (q a).val := .binaryCode (btime_modulus hq)
@[ptime] theorem pneg_residue (hq : PTime e q) : PNeg e fun a => ZMod (q a).val := .binaryCode (btime_modulus hq)

private theorem papprox_residue {μ : ∀ a, Law (ZMod (q a).val)} (h : PApprox e fun a => (μ a).map Binary.mk) :
    PApprox e μ :=
  h.map (f := fun a (x : Binary (ZMod (q a).val)) => x.val) PTree.self.snd

@[ptime] theorem puniform_residue (hq : PTime e q) : PUniform e fun a => ZMod (q a).val :=
  ⟨inferInstance, inferInstance, papprox_residue (papprox_unif_zmod (btime_modulus hq))⟩

theorem papprox_floorGaussian_residue (hq : PTime e q) (hc : BTime e c) (hw : PWidth e w) :
    PApprox e fun a => floorGaussian (q a).val (c a) (w a) :=
  papprox_residue (papprox_floorGaussian (btime_modulus hq) hc hw)

theorem papprox_floorGaussian_byte (hc : BTime e c) (hw : PWidth e w) :
    PApprox e fun a => floorGaussian 256 (c a) (w a) :=
  have unary : PTime (ext e fun _ => Binary (ZMod 256)) fun p => p.2.val :=
    BTime.ptimeZMod (q := fun _ => 256) (by polytime) (.const 256)
  ((papprox_floorGaussian (N := fun _ => 256) (.const 256) hc hw).map (f := fun _ (x : Binary (ZMod 256)) => x.val)
    unary).congr fun _ => by rw [Law.map_map, Law.map_id]

@[ptime] theorem ptime_write {v : ∀ a, Vec (n a) (q a).val} (hn : PTime e n) (hv : PTime e v) :
    PTime e fun a => write (v a) :=
  .lam (.fin (ptime_side hn)) hv.unlam

end LatticeGap
