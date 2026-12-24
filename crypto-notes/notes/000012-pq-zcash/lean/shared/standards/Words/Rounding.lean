import Standards.Basic.Lemmas
import Standards.Fips204

/-! The rounding functions of FIPS 204 on integers, which stand for their residues modulo q. ML-DSA-65 and
ML-DSA-87 have the same γ₂ = (q - 1) / 32, so these serve both. -/
namespace Words.Rounding
open Standards Standards.Fips204
attribute [local instance] ML_DSA_87

def modpm (m : Int) (a : Nat) [NeZero a] : Int := m mod± a
def power2Round (r : Int) : Int × Int := Power2Round (r mod q)
def decompose (r : Int) : Int × Int := Decompose (r mod q)
def makeHint (z r : Int) : Bool := MakeHint (z mod q) (r mod q)
def useHint (h : Bool) (r : Int) : Int := UseHint h (r mod q)

/-! Forms for proofs and programs. -/

def Fast.modpm (m a : Int) : Int := if m % a ≤ a / 2 then m % a else m % a - a

theorem modpm_eq (m : Int) (a : Nat) [NeZero a] : modpm m a = Fast.modpm m a := by
  have := Int.emod_nonneg m (b := a) (by simpa using NeZero.ne a)
  have := val_mod m a
  simp only [modpm, Fast.modpm, modPM]; split <;> split <;> omega

theorem val_val (r : Int) : ((((r mod q).val : Int) mod q).val : Int) = r % 8380417 := by
  simp only [val_mod, q]; omega

def Fast.power2Round (r : Int) : Int × Int :=
  ((r % 8380417 - modpm (r % 8380417) 8192) / 8192, modpm (r % 8380417) 8192)

@[csimp] theorem power2Round_eq_fast : @power2Round = @Fast.power2Round := funext fun r => by
  simp only [power2Round, Power2Round, val_val]
  rw [show (r % 8380417) mod± 2 ^ d = _ from modpm_eq _ 8192]; rfl

def Fast.decompose (r : Int) : Int × Int :=
  if r % 8380417 - modpm (r % 8380417) 523776 = 8380416 then (0, modpm (r % 8380417) 523776 - 1)
  else ((r % 8380417 - modpm (r % 8380417) 523776) / 523776, modpm (r % 8380417) 523776)

@[csimp] theorem decompose_eq_fast : @decompose = @Fast.decompose := funext fun r => by
  simp only [decompose, Decompose, val_val]
  rw [show (r % 8380417) mod± (2 * γ₂) = _ from modpm_eq _ 523776]; rfl

def Fast.makeHint (z r : Int) : Bool := decide ((Rounding.decompose r).1 ≠ (Rounding.decompose (r + z)).1)

@[csimp] theorem makeHint_eq_fast : @makeHint = @Fast.makeHint := by
  funext z r
  have e : r mod q + z mod q = (r + z) mod q := Fin.ext (by simp only [Fin.val_add, val_mod, q]; omega)
  simp only [makeHint, MakeHint, HighBits, e]; rfl

def Fast.useHint (h : Bool) (r : Int) : Int :=
  if h then
    if (Rounding.decompose r).2 > 0 then ((Rounding.decompose r).1 + 1) % 16 else ((Rounding.decompose r).1 - 1) % 16
  else (Rounding.decompose r).1

@[csimp] theorem useHint_eq_fast : @useHint = @Fast.useHint := by
  funext h r
  simp only [useHint, Fast.useHint, UseHint, decompose, val_mod, show (q - 1) / (2 * γ₂) = 16 from rfl]
  cases h <;> simp <;> split <;> omega

/-- Every parameter set with this γ₂ has this UseHint. -/
theorem UseHint_eq [P : ParameterSet] (h : P.γ₂ = (q - 1) / 32) (b : Bool) (r : Z q) :
    UseHint (P := P) b r = useHint b r.val := by
  have e : (r.val : Int) mod q = r := Fin.ext (by have := r.isLt; simp only [val_mod, q] at *; omega)
  obtain ⟨_, _, _, g, _, _, _, _, _⟩ := P
  obtain rfl : g = _ := h
  rw [useHint, e]; rfl

end Words.Rounding
