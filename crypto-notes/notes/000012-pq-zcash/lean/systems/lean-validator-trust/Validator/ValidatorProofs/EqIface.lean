import Validator.ValidatorProofs.Alg
import Validator.ValidatorProofs.CoreIface
import Validator.ValidatorParts.Ref
/-! The equation statements (ByteValidator.eqA and ByteValidator.eqB prove them). -/
set_option autoImplicit false
namespace ByteValidator
/-- The rows are the reference rows, as functions. -/
def PFile.Agree (P : PFile) (fw : ℕ) (T : Tables) : Prop := ∀ x w, P.agree fw T x (cut3 w) = true
def EqA : Prop := ∀ (P : PFile) fw fa T, Pr (fun r : Coin => P.selfTest fw fa T r = true ∧ ¬ P.Agree fw T) ≤ 1 / 2 ^ 125
/-- W j: the words by key for row j; w: the group's words; the calls are a 0, a 1, ..; o is any octet with these digests and places. -/
def EqB : Prop := ∀ (P : PFile) (fw fa : ℕ) (T : Tables) (a : ℕ → St) (Kn : St → Prop) (W : ℕ → ℕ → F) (w : ℕ → F) (x : Stmt) (o : Octet),
  P.fixedOk fw fa T = true → P.Agree fw T → (∀ m < P.ncall, Kn (mid (a m) 3)) → (∀ j < P.nr, P.row fw (xOf a) (W j) j = 0) →
  (∀ j k, W j (4 * k) = w k) → (∀ j k, 40 ≤ j → W j (4 * k + 1) = 0) → (∀ j k, j < fa ∨ P.az.size ≤ j → W j (4 * k + 3) = 0) →
  x.Fits → Low w x (o.places.getD · 0) → o.places.length = 40 → (∀ i < 7, ((o.pts.getD i []).drop 64).take 60 = sl x.stub (60 * i) 60) →
  T.NPW = 113 ∧ ∃ b : Body, o.Sp (Spelled 3 Kn) (x.g % 8) b ∧ Alg T w b.c1 b.rt b.m ∧ b.c1.length = 1903 ∧ Tie (Spelled 3 Kn) x (portsAt b.c1) ∧
    ∀ p ∈ o.places, ∃ q < 40, o.places.getD q 0 = p ∧
      ColOk T (fun j => w (T.PC + 64 * T.NB * q + j)) (fun k => W q (4 * k + 1)) (b.m 1) (b.m 6) (b.col p)
end ByteValidator
