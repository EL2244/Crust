import NextBlock.Code.CloserLevels
import NextBlock.Code.CloserFrame
import NextBlock.Code.CloserFrontWords
/-! One seal over the items ix, whose calls lay gives. -/
namespace ByteValidator
open SealFront SealLevels
deriving instance DecidableEq for Item
def Tm.k : Tm → (Str → PS) → PS
  | raw s, e => e (fit 32 s)
  | call n h j i a b c, e => a.k fun x => b.k fun y => c.k fun z => digK (gp n h j 0 i x (y ++ z)) e
def shutP (fl : Files Lib) (its : Array Item) (lay : Item → List St) (ix : List Nat) : PS := let l := sortL (ix.map (its[·]!)); let gs := fl.groups l
  let wd := fl.words fl.tb.pre fl.tb1.pre; let L := layAll lay gs; let s := sites gs
  (Tm.sid fl.fd fl.aty (entry s) l).k fun sid => closeP sid (back s (front wd gs)) (PP.backP s (front wd gs) (frontP wd gs (inAt L)) (inAt L))
end ByteValidator
