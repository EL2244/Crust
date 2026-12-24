import SlhCircuit.GlueText
import LedgerRules.LoadedCircuitFile
import Region.MatrixRows
/-! The region file (what its digest hashes) and the circuit file of id 14 as an Env. -/
namespace SlhRows
open TowerField CompiledCircuits
variable (r : ByteArray)
def leaves (n : Nat) : Lf := RegionReader.nd r [] (· ++ ·) (fun y m o => [(y, m, o)]) n
def rowsOf (o : Nat → Nat) : List Row := (List.range (RegionReader.nr r)).map fun i => ⟨leaves r (RegionReader.side r i 0), leaves r (RegionReader.side r i 1), leaves r (RegionReader.side r i 2), o i⟩
/-- every copy of 512 blocks meets the rows -/
def RegH (nc : Nat) (w : Nat → K) : Prop := ∀ q < nc, RegionReader.Holds r fun c => w (131072 * q + c)
/-- blocks 1..510, committed words only -/
def wf : Bool := RegionReader.wf r && [RegionReader.b0 r, RegionReader.b1 r] = [1, 511] && (RegionReader.nn r).all fun i _ => (RegionReader.lfs r i).all (·.1 % 256 < 208)
def env (a : Env) (y : ByteArray) (o : Nat → Nat) (nc : Nat) : Env := let g := glueC y; { a with rows := rowsOf r o, mul := g.mul.toArray, lin := g.lin.toArray, one := 168, nc, blk := 1023 }
theorem evL_app (ρ) : ∀ a b, evL ρ (a ++ b) = evL ρ a ^^^ evL ρ b
  | [], _ => by simp [evL]
  | _ :: a, b => by rw [List.cons_append, evL, evL, evL_app ρ a, BitVec.xor_assoc]
theorem ev_leaves (ρ n) : evL ρ (leaves r n) = RegionReader.nv r ρ n := RegionReader.nd_rel (fun a b => evL ρ a = b) rfl (by rintro a _ c _ rfl rfl; exact evL_app ..) n fun _ _ _ _ => by simp [evL]
theorem env_sat {a y o nc w} (h : w 168 = 1#64) (g : (glueC y).Sat w) (x : RegH r nc w) : Sat (env r a y o nc) w :=
  ⟨fun q l => List.forall_mem_map.2 fun i m => by simp only [Row.Holds, ev_leaves]; exact x q l i (List.mem_range.1 m), fun e m => g.1 e (List.mem_toArray.1 m), fun e m => g.2.1 e (List.mem_toArray.1 m), h⟩
/-- the context string -/
def ctx0 : B := [0x70, 0x71, 0x2d, 0x73, 0x6c, 0x68].flatMap (nb 8)
end SlhRows
