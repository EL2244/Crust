import TowerProofs.ReferenceTerms
/-! Hypotheses for the skip layers. -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IP Fmt
namespace Fmt
variable (f : Fmt)
def sT (z : Tm) : Tm := (R 7).foldl (fun s _ => s + fr s 1) z
def LT (z : Tm) : LV := (R 256).map fun d => Tm.div (sT z) (z + .con (f.om d))
def reT (rho : LV) : LV := sl rho (f.NE - 4) 4 ++ rho.take (f.NE - 4)
def euS (rho : LV) : LV := eqt ((f.reT rho).take (f.NE - f.gg)) f.neu
end Fmt
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) (f : Fmt)
def NZ (z : Tm) : Prop := C.D (fr (sT z) 1 + sT z) ≠ 0
structure HS (Y : LC Q) (e : SysE Q) : Prop where
  con : ∀ i < 4, Y.TH i = f.th i ∧ Y.RV i = f.v i
  lag : ∀ z, C.NZ z → (∀ d < 256, Y.lag 8 (C.D z) d = (C.D (sT z) + 1) * C.D (g (f.LT z) d)) ∧ ∀ d < 128, Y.lag 7 (C.D z) d = C.D (g (f.LT z) d)
  c : ∀ l < 4, ∀ al z (rho : LV), C.NZ z → rho.length = f.NE + 13 → e.C l (C.D al) ((C.dl rho).drop f.NE) (C.D z) ((C.dl rho).take f.NE) =
    C.D (tabT (7 + l) (FP f.NE rho al [1] (f.cfv l (f.euS rho) ((R 64).map fun k => g ((f.LT z).take 128) (2 * k) + g ((f.LT z).take 128) (2 * k + 1)))))
  W : ∀ l < 4, 0 < l → ∀ al (rho q b : LV), rho.length = f.NE + 13 → q.length = 7 → b.length = 64 →
    e.W l (C.D al) ((C.dl rho).drop f.NE) (C.dl q) (fun i => C.D (g b i)) = C.D (tabT (3 + l) (FP f.NE rho al b (eqt q)))
  fin : ∀ l < 4, ∀ al z (rho s : LV) v, C.NZ z → rho.length = f.NE + 13 → s.length = IndexMaps.ns l →
    C.RL f l ⟨v, FP f.NE rho al [] [], (f.reT rho).drop (f.NE - f.gg), [g s 0, g s 1], f.euS rho, (f.LT z).take 128⟩
      ⟨C.D v, fun r => e.U l (C.D al) ((C.dl rho).drop f.NE) (C.dl s ++ r), e.w l (C.D z) ((C.dl rho).take f.NE) (C.dl s), fun _ => 0⟩
end Cx
end TowerProofs.ReferenceVerifier
