import FeeChannel.LightIndex
/-! LIST MODE: watched batons are tried on a clear list of 8 B of the word filed at place 0. -/
namespace LedgerRules.ChainCircuits
abbrev Lst := List (Nat × Nat) × List Nat
structure SrvL (W : Type) extends Srv W where
  pl : Nat → Option (List Nat)
  at0 : Nat → Nat → Option (Rwf W)
def It.rx : It W → Bool | .rcv .. => true | _ => false
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : Lst → W)
namespace FeePay
def listed (_ : FeePay W) (G w : Nat) (b : Rwf W) : Bool := b.1 / G == w && 3 ≤ b.2.n
def prn (b : Rwf W) : Nat := X.cut 8 ((filed P b).headD (zero o))
def sysL : LightReaderBox.Sys (It W) (Rwf W) (It W) := let Y := X.sys o P Hs au vr
  { Y with key := id, files := fun x b => if x.rx then leads o P Hs (Y.key x) b else Y.files (Y.key x) b }
/-- the tested rows at the places of window y.1 that show print p; none = owed -/
def tryL (s : SrvL W) (p : Nat) (y : Nat × List Nat) : Option (List (Rwf W)) := ((y.2.zipIdx.filter (·.1 == p)).mapM (s.at0 y.1 ·.2)).filter fun ys =>
  cks P [(129, ys.all (X.prn o P · == p)), (130, ys.Nodup), (131, ys.all (X.listed G y.1))]
def lists (bs : List (Rwf W)) (w : Nat) : Lst := ((X.win o G bs w).map X.row, (bs.filter (X.listed G w)).map (X.prn o P))
def indexL (tip : Nat) (bs : List (Rwf W)) (ms : List (Nat × Nat × Nat × W × U)) : SrvL W :=
  { X.index o P G (fun _ => zero o) tip bs ms with
    dig := fun w => dg (X.lists o P G bs w), pl := fun w => some (X.lists o P G bs w).2, at0 := fun w => ((bs.filter (X.listed G w))[·]?) }
end FeePay
end LedgerRules.ChainCircuits
