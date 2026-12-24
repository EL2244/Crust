import Standards.Basic.Recompile
import Standards.Fips204Second.Lemmas

/-! Algorithms 30 and 31 read their first bytes from one call of the XOF. -/
namespace Standards.Fips204Second
open Fips203 (𝔹)

def RejNTTPoly.buffered {n : Nat} (str : Bytes) (B : 𝔹 n) (e : Nat) (â : Tq) (j : Nat) : IfEnds Tq :=
  if h : j < 256 ∧ e + 2 < n then
    let s := if let some x := CoeffFromThreeBytes B[e] B[e + 1] B[e + 2] then (â.set j x, j + 1) else (â, j)
    RejNTTPoly.buffered str B (e + 3) s.1 s.2
  else RejNTTPoly.while ⟨⟨str⟩, e⟩ â j
termination_by n - e

theorem RejNTTPoly.buffered_eq (n str e â j) : buffered str (G str n) e â j = RejNTTPoly.while ⟨⟨str⟩, e⟩ â j := by
  fun_induction buffered str (G str n) e â j with
  | case2 => rfl
  | case1 e â j h s ih =>
    have get (i hi hn) := getElem_Squeeze extends_SHAKE128 str e 3 n i hi hn
    rw [ih, RejNTTPoly.while.eq_1 ⟨⟨str⟩, e⟩]
    simp only [h.1, ↓reduceDIte, G.Squeeze, get 0 (by omega) (by omega), get 1 (by omega) (by omega),
      get 2 (by omega) (by omega)]
    rfl

def RejNTTPoly.fast (ρ : 𝔹 34) := buffered ρ (G ρ 840) 0 0 0

@[csimp] theorem RejNTTPoly.eq_fast : @RejNTTPoly = @RejNTTPoly.fast := by
  funext ρ; exact (buffered_eq ..).symm

def RejBoundedPoly.buffered [ParameterSet] {n : Nat} (str : Bytes) (B : 𝔹 n) (e : Nat) (a : RIn η η) (j : Nat) :
    IfEnds (RIn η η) :=
  if h : j < 256 ∧ e < n then
    let z₀ := CoeffFromHalfByte (B[e].toNat mod 16)
    let z₁ := CoeffFromHalfByte ⟨B[e].toNat / 16, by omega⟩
    let s := if let some z₀ := z₀ then (a.set j z₀, j + 1) else (a, j)
    let s := if h : z₁.isSome ∧ s.2 < 256 then (s.1.set s.2 (z₁.get h.1) h.2, s.2 + 1) else s
    RejBoundedPoly.buffered str B (e + 1) s.1 s.2
  else RejBoundedPoly.while ⟨⟨str⟩, e⟩ a j
termination_by n - e

theorem RejBoundedPoly.buffered_eq [ParameterSet] (n str e a j) :
    buffered str (H str n) e a j = RejBoundedPoly.while ⟨⟨str⟩, e⟩ a j := by
  fun_induction buffered str (H str n) e a j with
  | case2 => rfl
  | case1 e a j h z₀ z₁ s s' ih =>
    rw [ih, RejBoundedPoly.while.eq_1 ⟨⟨str⟩, e⟩]
    simp only [h.1, ↓reduceDIte, H.Squeeze, getElem_Squeeze extends_SHAKE256 str e 1 n 0 (by omega) (by omega)]
    rfl

def RejBoundedPoly.fast [ParameterSet] (ρ : 𝔹 66) := buffered ρ (H ρ 272) 0 0 0

@[csimp] theorem RejBoundedPoly.eq_fast : @RejBoundedPoly = @RejBoundedPoly.fast := by
  funext _ ρ; exact (buffered_eq ..).symm

recompile ExpandA ExpandS ML_DSA.KeyGen_internal ML_DSA.Sign_internal ML_DSA.Verify_internal ML_DSA.KeyGen
  ML_DSA.Sign ML_DSA.Verify HashML_DSA.Sign HashML_DSA.Verify

end Standards.Fips204Second
