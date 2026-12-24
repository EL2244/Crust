import SailX86.Relation
/-! # The statements for one instruction (trusted) -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

/-- One step of the model's main loop; it fails if the step ends in a fault. -/
def sailStep : SailM Unit := do
  Functions.step ()
  if ← readReg fault_pending then throw .Exit
def sailSteps : Nat → SailM Unit
  | 0 => pure ()
  | k + 1 => sailStep >>= fun _ => sailSteps k

def needs (bs : List Byte) (i : Instr) : List Need :=
  (if bs.head? = some 0x62 ∨ i.ops.any (· matches .k _) then [.avx512] else []) ++
  match i.mn with
  | .s .adcx | .s .adox => [.adx]
  | .s .andn | .s .bzhi | .s .mulx | .s .rorx | .s .sarx | .s .shlx | .s .shrx | .s .pdep | .s .pext => [.bmi]
  | .s .popcnt => [.popcnt]
  | .v .vpmadd52luq | .v .vpmadd52huq => [.ifma]
  | .v .vpshldq | .v .vpshrdq | .v .vpcompressb | .v .vpcompressw => [.vbmi2]
  | .v .vpermb | .v .vpermi2b | .v .vpermt2b | .v .vpmultishiftqb => [.vbmi]
  | .v .vpdpwssd => [.vnni]
  | .v .vgf2p8affineqb => [.gfni]
  | .v .vfmadd132pd | .v .vfmadd213pd | .v .vfmadd231pd | .v .vfmsub132pd | .v .vfmsub213pd | .v .vfmsub231pd
  | .v .vfnmadd132pd | .v .vfnmadd213pd | .v .vfnmadd231pd | .v .vfnmsub132pd | .v .vfnmsub213pd | .v .vfnmsub231pd => [.fma]
  | .v .aesenc | .v .aesenclast | .v .aesdec | .v .aesdeclast | .v .aesimc | .v .vaesimc => [.aesni]
  | .v .vaesenc | .v .vaesenclast | .v .vaesdec | .v .vaesdeclast => if bs.head? ≠ some 0x62 ∧ i.ops.head? matches some (.v _ 128) then [.aesni] else [.vaes]
  | _ => []

/-- The bytes of an element that a bit of the mask governs in a store. -/
def maskBytes : Mn → Nat
  | .v .vmovdqu8 => 1
  | .v .vmovdqu16 | .v .vpmovdw => 2
  | .v .vmovdqu32 | .v .vmovdqa32 | .v .vmovups | .v .vmovaps | .v .vextracti32x4 | .v .vextractf32x4 => 4
  | _ => 8
/-- The bytes of its access that a step touches: all, or in a store under a mask, which the rule accessMask shows, those of the chosen elements. -/
def due (i : Instr) (s : State) (e : Event) (j : Nat) : Prop :=
  j < e.size ∧ (Shows.accessMask i ≠ [] → e.isStore → (s.reg (Loc.k i.mask)).getLsbD (j / maskBytes i.mn))

/-- Where our model takes a step by the instruction i, Sail's step on the bytes bs ends without a fault in a state related to ours, for some choice of the values that
ours leaves unspecified; memory changes only at the bytes that our step stores, and Sail's data accesses are those of our event.  i may have any observer. -/
def Refines (bs : List Byte) (i : Instr) : Prop :=
  ∀ (T : Setup) (σ : St) (s s' : State) (e : Event) (μ : Micro) sym u,
    Rel T s σ → CodeAt T s.rip bs σ → (∀ f ∈ needs bs i, f.holds σ) → sem i = some μ →
    μ.step sym (s.rip + BitVec.ofNat 64 bs.length) u s = some (s', e) → Allowed T e →
    ∃ u' s'' τ, μ.step sym (s.rip + BitVec.ofNat 64 bs.length) u' s = some (s'', e) ∧ sailStep σ = .ok () τ ∧ Rel T s'' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧
      Logs (due i s e) e σ τ

/-- without the marks that have no part in the meaning -/
def strip (i : Instr) : Instr := { i with forPublic := false, evex := false, vex := false, sees := .standard }

end SailX86
