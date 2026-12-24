import Vrf.Math.Keccak.Statement
import Forms.Keccak
/-! The rounds on bits are those of FIPS 202. -/
namespace Vrf.Keccak
open Standards Fips202
open Agree.Keccak (Cube arr arr_congr)

def one (a : ZMod 2) : Bool := a = 1
def view (A : State (ZMod 2)) : Cube := fun x y z => one (A (.ofNat 5 x) (.ofNat 5 y) (.ofNat 64 z))
theorem string_view (A) : string A = Agree.Keccak.string (view A) := by
  ext i hi
  rw [string, Vector.getElem_ofFn, Agree.Keccak.getElem_string]
  show one _ = _
  simp only [view, bit, Fin.ofNat, Nat.mod_mod]
theorem arr_view {A} {B : Cube} (h : ∀ (x y : Fin 5) (z : Fin 64), one (A x y z) = B x y z) : arr (view A) = arr B :=
  arr_congr fun x hx y hy z hz => by simp [view, h, Nat.mod_eq_of_lt, *]
theorem view_round (A) {r : ℕ} (hr : r < 24) : arr (view (round r A)) = Rnd (arr (view A)) r := by
  have add : ∀ a b : ZMod 2, one (a + b) = (one a ^^ one b) := by decide
  have nand : ∀ a b : ZMod 2, one ((a + 1) * b) = (!one a && one b) := by decide
  have f : ∀ x y : Fin 5, .ofNat 5 x = x ∧ .ofNat 5 ((x + 4) % 5) = x - 1 ∧ .ofNat 5 ((x + 1) % 5) = x + 1 ∧
    .ofNat 5 ((x + 2) % 5) = x + 2 ∧ .ofNat 5 ((x + 3 * y) % 5) = x + 3 * y := by decide
  have g (z r : Fin 64) : .ofNat 64 z = z ∧ Fin.ofNat 64 ((z + 64 - r) % 64) = z - r :=
    ⟨by simp, Fin.ext (by simp [Fin.val_sub]; congr 1; omega)⟩
  have o : ∀ x y : Fin 5, Agree.Keccak.offsets.getD (x + 5 * y) 0 = RHO x y := by decide +kernel
  have c : ∀ r < 24, RC.getD r 0 = Agree.Keccak.constants.getD r 0 := by decide +kernel
  have θ' (A) : arr (view (theta A)) = θ (arr (view A)) := Agree.Keccak.theta_eq _ ▸ arr_view fun x y z => by
    have : Fin.ofNat 64 ((z + 64 - 1) % 64) = z - 1 := (g z 1).2
    simp only [theta, Fin.sum_univ_five, add, Agree.Keccak.theta, Agree.Keccak.parity, view, f x y, f y x, (g z z).1, this,
      Bool.xor_assoc]
    rfl
  have ρ' (A) : arr (view (rhoStep A)) = ρ (arr (view A)) := Agree.Keccak.rho_eq _ ▸ arr_view fun x y z => by
    simp only [rhoStep, Agree.Keccak.rho, view, f x y, f y x, o, g]
  have π' (A) : arr (view (piStep A)) = π (arr (view A)) := Agree.Keccak.pi_eq _ ▸ arr_view fun x y z => by
    simp only [piStep, Agree.Keccak.pi, view, f x y, (g z z).1]
  have χ' (A) : arr (view (chi A)) = χ (arr (view A)) := Agree.Keccak.chi_eq _ ▸ arr_view fun x y z => by
    simp only [chi, add, nand, Agree.Keccak.chi, view, f x y, f y x, (g z z).1]
  rw [Rnd, ← θ', ← ρ', ← π', ← χ', ← Agree.Keccak.iota_eq _ hr, round, c r hr]
  refine arr_view fun x y z => ?_
  simp only [iota, add, Agree.Keccak.iota, view, f x y, f y x, (g z z).1, Fin.val_eq_zero_iff, bitOf]
  split <;> simp [one]
theorem fwd_foldl {K : Type} [CommRing K] (a n) (A : State K) : fwd a n A = (List.range n).foldl (fun A i => round (a + i) A) A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fwd, ih, List.range_succ, List.foldl_append]; rfl
theorem string_bijective : string.Bijective := by
  have at' (A : State (ZMod 2)) (x y : Fin 5) (z : Fin 64) : bit A (64 * lane x y + z) = A x y z := by
    have := x.2; have := y.2; have := z.2
    rw [bit]; congr 1 <;> exact Fin.ext (by simp only [Fin.val_ofNat, lane]; omega)
  have lt (x y : Fin 5) (z : Fin 64) : 64 * lane x y + z < 1600 := by have := x.2; have := y.2; have := z.2; rw [lane]; omega
  refine ⟨fun A B h => funext₃ fun x y z => ?_, fun S => ⟨fun x y z => if S[64 * lane x y + z.val]'(lt ..) then 1 else 0, ?_⟩⟩
  · have := congrArg (·[64 * lane x y + z.val]'(lt ..)) h
    simp only [string, Vector.getElem_ofFn, at'] at this
    revert this; generalize A x y z = a, B x y z = b; revert a b; decide
  · ext i hi
    have : 64 * lane (.ofNat 5 (i / 64)) (.ofNat 5 (i / 320)) + (Fin.ofNat 64 i).val = i := by simp only [Fin.val_ofNat, lane]; omega
    simp only [string, Vector.getElem_ofFn, bit, this]
    cases S[i] <;> decide
theorem standard : Standard := ⟨string_bijective, fun A => ⟨fun r hr => by
  simp only [string_view, Agree.Keccak.string_eq, toStateArray_toBitString, view_round A hr], fun n hn => by
  rw [string_view, string_view, fwd_foldl]
  exact (Agree.Keccak.rounds_eq view (fun _ => True) (fun A i => round i A) (fun A _ _ hi => ⟨trivial, view_round A hi⟩) hn A trivial).2⟩⟩
end Vrf.Keccak
