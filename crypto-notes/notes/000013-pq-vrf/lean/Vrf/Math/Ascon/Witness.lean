import Vrf.Math.Ascon.Degree
/-! Curves that meet the premises on degrees, and what the constraints need. -/
namespace Vrf.Ascon.Witness
open Polynomial
variable {K : Type}

/-- A line of lanes has degree 1, and the product of two lines degree 2. -/
theorem line [CommRing K] (a b c d : Lane K) : DegLane 1 (fun t : K => a + t • b) ∧ DegLane 2 fun t : K => (a + t • b) * (c + t • d) := by
  have h (a b : Lane K) : DegLane 1 fun t : K => a + t • b := fun j => ⟨C (b j) * X + C (a j), natDegree_linear_le, fun t => by simp; ring⟩
  exact ⟨h a b, fun j => (h a b j).mul (h c d j)⟩
/-- Over a field with an element other than 0 and 1, the line with `t` in lanes 0 and 1 has degree 1 and not 0, and the boxes on it do
not have degree 1. -/
theorem boxes [Field K] {a : K} (h0 : a ≠ 0) (h1 : a ≠ 1) : let s : K → State K := fun t => put 0 (fun _ => t, fun _ => t)
    Deg 1 s ∧ ¬ Deg 0 s ∧ ¬ Deg 1 fun t => layer sbox (s t) := by
  have x : Math.Sumcheck.IsPoly 1 fun t : K => t := ⟨X, natDegree_X_le, by simp⟩
  refine ⟨Deg.put 0 (fun _ => x) fun _ => x, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, d, e⟩ := h 0 0
    rw [eq_C_of_natDegree_le_zero d] at e
    have := e 0; have := e 1
    simp_all [put]
  · obtain ⟨p, d, e⟩ := h 0 0
    rw [eq_X_add_C_of_natDegree_le_one d] at e
    have e0 := e 0; have e1 := e 1; have ea := e a
    simp [put, layer, column, sbox] at e0 e1 ea
    exact mul_ne_zero h0 (sub_ne_zero.2 h1) (by linear_combination ea - a * e1 + (a - 1) * e0)
/-- The lane z must be the product of the key's lanes: for the key 0, another z gives another first state. -/
theorem needs_product (h : State (ZMod 2)) : first h 0 1 ≠ first h 0 0 := fun e => by
  have := congrFun (congrFun ((unlin_lin _).symm.trans ((congrArg unlin e).trans (unlin_lin _))) 0) 0
  simp only [keyed, layer, column, sbox, put, Pi.add_apply, Matrix.cons_val_zero, Fin.reduceEq, Fin.reduceAdd, if_true, if_false] at this
  revert this
  generalize h 0 0 + const 0 0 0 = a, h 1 0 + const 0 1 0 = b, h 2 0 + const 0 2 0 = c, h 3 0 + const 0 3 0 = d, h 4 0 + const 0 4 0 = e
  revert a b c d e; decide
/-- The state of `Vector` is the string that Ascon-Hash256 starts from, and the first of the twelve rounds is not Ascon-p[1]. -/
theorem strings : string ![lane 0x0000080100cc0002, lane 0, lane 0, lane 0, lane 0] =
      Standards.Sp800232.Ascon_Hash256.IV ++ Standards.zeros 256 ∧
    fwd 0 1 0 ≠ ofString (Standards.Sp800232.Ascon_p 1 (string 0)) :=
  ⟨by decide +kernel, by rw [← fwd_last 1 (by omega)]; decide +kernel⟩
/-- F on one key and input, as designs/d-symmetric/ref.py computes it. -/
theorem vector_F : F (lane 0x0706050403020100, lane 0x0f0e0d0c0b0a0908) (Ascon.words ![0x1111111111111111, 0x2222222222222222,
    0x3333333333333333, 0x4444444444444444, 0x5555555555555555]) =
    Ascon.words ![0xdb6754e2ac44953e, 0x01d7256c60e63a6c, 0xa8e555d5b22a0cf3, 0x50f766fa061782b3, 0x9fdfd4c00e2c0fa6] := by
  have a : Ascon.words ![0x1111111111111111, 0x2222222222222222, 0x3333333333333333, 0x4444444444444444, 0x5555555555555555] +
      put 1 (lane 0x0706050403020100, lane 0x0f0e0d0c0b0a0908) = Ascon.words ![0x1111111111111111, 0x2524272621202322,
      0x3c3d3e3f38393a3b, 0x4444444444444444, 0x5555555555555555] := by decide +kernel
  rw [F, a, perm_eq, ← words_fwd]
  generalize e : fwdW 12 _ = l
  obtain rfl : l = [0xdb6754e2ac44953e, 0x01d7256c60e63a6c, 0xa8e555d5b22a0cf3, 0x1770a1fc469742b2, 0x6ca40d2993795ba] := by
    rw [← e]; decide +kernel
  decide +kernel
end Vrf.Ascon.Witness
