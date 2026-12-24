import Vrf.Symmetric.Ascon.Witness.Constraints
import Vrf.Symmetric.Ideal.Proof.Ascon
/-! # Without the constraints on products, a false statement passes -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Vole Vrf.Ascon
open Keys (Key place half)

/-- Two lanes of zeros, a third lane of ones, and two middle states. -/
def strand (m m' : Block) : Bits Wit := fun i => let n := i.num
  if n < 128 then 0 else if n < 192 then 1 else if n < 512 then flat m (n - 192) else if n < 832 then flat m' (n - 512) else 0
def ones : Block := fun i _ => if i = 3 then 1 else 0
theorem wire_strand (m m' : Block) (n) : wire (strand m m') n =
    if n < 128 then 0 else if n < 192 then 1 else if n < 512 then flat m (n - 192) else if n < 832 then flat m' (n - 512) else 0 := by
  by_cases h : n < 840
  · obtain ⟨i, rfl⟩ : ∃ i : Wit, i.num = n :=
      if h' : n < 128 then ⟨.inl ⟨n, h'⟩, rfl⟩ else ⟨.inr ⟨n - 128, by omega⟩, by simp [Wit.num]; omega⟩
    exact wire_num _ i
  · rw [wire_big _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem affine_strand (m m' : Block) (f : Key → Block) : affine (strand m m') f = f (1, 1, 0) + f (1, 0, 0) + f (0, 1, 0) := by
  ext i j
  have hj := ZMod.val_lt j
  simp only [affine, up, Ascon.map, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, lifted, wire_strand,
    show j.val < 192 by omega, show 64 + j.val < 192 by omega, show 128 + j.val < 192 by omega, show j.val < 128 by omega,
    show 64 + j.val < 128 by omega, show ¬ 128 + j.val < 128 by omega, show ¬ 192 + j.val < 192 by omega, if_true, if_false,
    show ¬ 640 + (192 + j.val) < 128 by omega, show ¬ 640 + (192 + j.val) < 192 by omega, show ¬ 640 + (192 + j.val) < 512 by omega,
    show ¬ 640 + (192 + j.val) < 832 by omega]
  generalize f (0, 0, 0) i j = a, f (1, 0, 0) i j = b, f (0, 1, 0) i j = c, f (1, 1, 0) i j = d, f (0, 0, 1) i j = e
  revert a b c d e; decide
theorem start_strand (m m' h : Block) : start (strand m m') h = layer sbox (h + const 0) + ones := by
  have key : ∀ (c : Fin 5 → F2) i, sbox (c + ![1, 0, 0, 0, 1]) i + sbox (c + ![1, 0, 0, 0, 0]) i + sbox (c + ![0, 0, 0, 0, 1]) i =
    sbox c i + if i = 3 then 1 else 0 := by decide +kernel
  have col (a b : F2) (j) : column (h + place (fun _ => a, fun _ => b, 0) + const 0) j = column (h + const 0) j + ![a, 0, 0, 0, b] := by
    ext r; fin_cases r <;> simp [column, place, add_right_comm] <;> rfl
  rw [start, affine_strand]
  ext i j
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (sbox · i) (col 1 1 j)) (congrArg (sbox · i) (col 1 0 j)))
    (congrArg (sbox · i) (col 0 1 j))).trans (key _ i)
theorem state_strand (m m' : Block) : state (strand m m') 192 = m ∧ state (strand m m') 512 = m' := by
  constructor <;> ext i j <;> have := ZMod.val_lt j <;> have := i.2 <;> rw [state, add_assoc, wire_strand]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, flat_eq]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, flat_eq]
/-- For each value there is a statement that no key opens, and a string of bits that meets all its constraints but the 64 on products. -/
theorem without_products (y : Block) : ∃ (s : St Unit) (w : Bits Wit), s.y = y ∧ (∀ n : Fin 904, n.val < 840 → quad w n = 0) ∧
    (∀ n, high w s n = 0) ∧ ∀ k, ¬ Valid s k := by
  let Z := finish (strand 0 0) y
  let x := back 0 11 Z
  let x' := back 0 1 (lin (layer sbox (const 0 + const 0) + ones))
  let z' := fwd 0 11 x'
  have twice (a b : Block) : a + b + b = a := by rw [add_assoc, add_self, add_zero]
  refine ⟨⟨(0, half 0 z', half 1 z'), (), y, (const 0, 0, 0), layer unbox (unlin (fwd 0 1 x) + ones) + const 0, ()⟩,
    strand (fwd 0 6 x) (fwd 0 6 x'), rfl, fun n hn => ?_, (high_iff _ _).2 ⟨(gap_iff x _ _ _ ?_).2 ⟨(state_strand ..).1, ?_⟩,
      (gap_iff x' _ _ _ ?_).2 ⟨(state_strand ..).2, state_ext fun n hn => ?_⟩⟩, fun k ⟨⟨a, b⟩, _⟩ => ?_⟩
  · rw [quad, if_pos hn]; generalize wire (K := F2) _ n.val = a; revert a; decide
  · rw [start_strand]; dsimp only; erw [twice, layer_layer (K := F2) sbox unbox sbox_unbox, twice]; exact lin_unlin _
  · rw [(inverse 0 11 Z).2]; simp only [Z, finish, affine_strand]
  · rw [start_strand]; exact ((inverse 0 1 _).2).symm
  · show _ = flat z' n
    rw [flat, unmask, flat_index n hn]
    simp only [Matrix.zero_apply, _root_.map_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Algebra.algebraMap_self, RingHom.id_apply, half_eq, Fin.val_ofNat]
    split_ifs with h
    · rw [show 160 * (0 : Fin 2).val + n % 160 = n by simp; omega]
    · rw [show 160 * (1 : Fin 2).val + (n - 160) % 160 = n by simp; omega]
  · have e : fwd 0 11 (const 0 + place k) = z' := halves_inj (Prod.ext (by simpa using a) (by simpa using b))
    have e' := congrArg (back 0 11) e
    rw [(inverse 0 11 _).1, (inverse 0 11 _).1] at e'
    have := congrFun (congrFun e' 1) 0
    simp only [x', back, unround, unlin_lin, add_self, Pi.add_apply, layer] at this
    revert this; simp only [place, Matrix.cons_val, Pi.zero_apply]; decide +kernel
end Vrf.Symmetric.AsconVrf
