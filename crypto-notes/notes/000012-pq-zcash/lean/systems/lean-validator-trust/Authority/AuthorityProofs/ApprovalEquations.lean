import Validator.ValidatorProofs.EqIface
import Authority.AuthorityProofs.ApprovalAlgebra
import Authority.ApprovalTables.ApprovalReference
/-! The equations for the approval's rows: the statements (proved as eqATest, eqB2). -/
open Finset
set_option autoImplicit false
namespace ByteValidator
/-- The strings of one approval: c_1 (key, m, rt), rt (pc, tops), m_2 and m_3 (each after m), the column of opening q (after its salt). -/
structure ABody where
  (c1 rt m2 m3 : Str)
  col : ℕ → Str
/-- Among strings S, below digest i (from 0) of the stub as. -/
def AUnder (S : Str → Prop) (as : Str) (i : ℕ) (os : List ℕ) : Str → Prop :=
  Path (fun d s => S s ∧ 60 ≤ d.length ∧ d <+: H s) 64 os (sl as (60 * i) 60)
def ABody.Sp (b : ABody) (S : Str → Prop) (as : Str) (pl : ℕ → ℕ) : Prop := AUnder S as 0 [] b.c1 ∧ AUnder S as 0 [64] b.rt ∧
  AUnder S as 1 [64] b.m2 ∧ AUnder S as 2 [64] b.m3 ∧ ∀ q < 37, AUnder S as 0 (64 :: (112 + 64 * (pl q / 16)) :: (down 4 (pl q)).map (64 * ·)) (b.col q)
def PFile.AgreeA (P : PFile) (fw fa : ℕ) (T : Tables) : Prop := ∀ x w, P.agreeA fw fa T x (cut1 w) = true
def EqATest : Prop := ∀ (P : PFile) fw fa T, Pr (fun r : Coin => P.selfTestA fw fa T r = true ∧ ¬ P.AgreeA fw fa T) ≤ 1 / 2 ^ 125
/-- EqB, and for the SAME group body b an approval body whose port is b's pc. -/
def EqB2 : Prop := ∀ (P : PFile) (fw fa : ℕ) (T : Tables) (a : ℕ → St) (Kn : St → Prop) (W : ℕ → ℕ → F) (w : ℕ → F) (x : Stmt) (o : Octet)
  (u : ℕ → F) (pl : ℕ → ℕ),
  P.fixedOk fw fa T = true → P.Agree fw T → (∀ m < P.ncall, Kn (mid (a m) 3)) → (∀ j < P.nr, P.row fw (xOf a) (W j) j = 0) →
  (∀ j k, W j (4 * k) = w k) → (∀ j k, 40 ≤ j → W j (4 * k + 1) = 0) → (∀ j k, j < fa ∨ fa + 185 ≤ j → W j (4 * k + 3) = 0) →
  x.Fits → Low w x (o.places.getD · 0) → o.places.length = 40 → (∀ i < 7, ((o.pts.getD i []).drop 64).take 60 = sl x.stub (60 * i) 60) →
  P.fixedA fw fa T = true → P.AgreeA fw fa T → (∀ j k, W j (4 * k + 2) = u k) → x.as.length = 180 → ApLow u x.as x.m x.g pl →
  T.NPW = 113 ∧ ∃ b : Body, (o.Sp (Spelled 3 Kn) (x.g % 8) b ∧ Alg T w b.c1 b.rt b.m ∧ b.c1.length = 1903 ∧ Tie (Spelled 3 Kn) x (portsAt b.c1) ∧
    ∀ p ∈ o.places, ∃ q < 40, o.places.getD q 0 = p ∧
      ColOk T (fun j => w (T.PC + 64 * T.NB * q + j)) (fun k => W q (4 * k + 1)) (b.m 1) (b.m 6) (b.col p)) ∧
    ∃ d : ABody, d.Sp (Spelled 3 Kn) x.as pl ∧ ApAlg u (fun j k => W (fa + j) (4 * k + 3)) d.rt d.m2 d.m3 d.col ∧
      (sl d.rt 0 112 = sl b.rt 0 112 ∧ d.rt.length = 4215 ∧ b.rt.length = 4215) ∧
      d.c1 = frame 30 (x.g * 2 ^ 36 + 2 ^ 32) (sl d.c1 0 32 ++ x.m ++ H d.rt)
end ByteValidator
