import VrfRefine.LatticeVrf.Proof.Abs
import Vrf.Lattice.Proof.Bytes.Pack
/-! # Little-endian strings -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem number_eq (b : Bytes) : number b = Vrf.Lattice.le b := rfl
theorem le_eq (n k : ℕ) : Rust.le n k = toLE n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [le_succ, toLE_succ, ih]
theorem toLE_add (m k x : ℕ) : toLE (m + k) x = toLE m x ++ toLE k (x / 256 ^ m) := by
  induction m generalizing x with
  | zero => simp [toLE]
  | succ m ih => rw [Nat.add_right_comm, toLE_succ, ih, toLE_succ, pow_succ', Nat.div_div_eq_div_mul]; rfl
theorem toLE_congr (n : ℕ) {x y : ℕ} (h : x % 256 ^ n = y % 256 ^ n) : toLE n x = toLE n y :=
  le_inj (by simp) (by rw [le_toLE_mod, le_toLE_mod, h])
theorem toLE_take (m k x : ℕ) : (toLE (m + k) x).take m = toLE m x := by rw [toLE_add, List.take_left' (by simp)]
theorem le_drop (x : Bytes) (a : ℕ) : Vrf.Lattice.le (x.drop a) = Vrf.Lattice.le x / 256 ^ a := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => cases x with
    | nil => simp
    | cons b x =>
      rw [List.drop_succ_cons, ih, le_cons, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1; have := b.isLt; omega
theorem le_take (x : Bytes) (n : ℕ) : Vrf.Lattice.le (x.take n) = Vrf.Lattice.le x % 256 ^ n := by
  rcases le_total n x.length with h | h
  · have := le_lt (x.take n)
    conv_rhs => rw [← List.take_append_drop n x, le_append]
    rw [List.length_take, min_eq_left h] at *
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · rw [List.take_of_length_le h, Nat.mod_eq_of_lt ((le_lt x).trans_le (Nat.pow_le_pow_right (by norm_num) h))]
theorem le_get (l : List U8) (i : ℕ) (h : i < l.length) : l[i].val = Vrf.Lattice.le (bytes l) / 256 ^ i % 256 := by
  rw [← le_drop, ← bytes_drop, List.drop_eq_getElem_cons h, bytes_cons, le_cons, byte_val]
  have : l[i].val < 256 := by scalar_tac
  omega
theorem le_zeros (x : Bytes) (n : ℕ) : Vrf.Lattice.le (x ++ List.replicate n 0) = Vrf.Lattice.le x := number_zeros x n
theorem le_read {L : ℕ} (f : Stream L) (i n : ℕ) : Vrf.Lattice.le (read f i n) = word f i n := by
  unfold Vrf.Lattice.le read word
  rw [List.map_ofFn]; congr 2; funext k; simp only [Function.comp]; split <;> rfl
theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = toLE 16 x.val := by
  rw [← le_eq]; simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 x.bv
theorem or_up {x k : ℕ} (v : ℕ) (h : x < 2 ^ k) : x ||| v * 2 ^ k = x + v * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem mod_of {r N k x : ℕ} (h : r < N) (e : x = r + N * k) : r = x % N := by
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem hcast64 (x : U64) (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem hcast32 (x : U64) (h : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
end VrfRefine.LatticeVrf
