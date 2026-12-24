import VrfRefine.LatticeVrf.Proof.Abs
import Vrf.Lattice.Proof.Bytes.Pack
/-! # The low and the high digits of a list of words -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
variable {ty : UScalarTy} (B : ℕ) (l : List (UScalar ty))
/-- The number of the first k digits, and of the digits from k on. -/
def lo (k : ℕ) : ℕ := Nat.ofDigits B (nats (l.take k))
def hi (k : ℕ) : ℕ := Nat.ofDigits B (nats (l.drop k))
theorem lo_zero : lo B l 0 = 0 := rfl
theorem lo_all {k} (h : l.length = k) : lo B l k = Nat.ofDigits B (nats l) := by rw [lo, List.take_of_length_le h.le]
theorem hi_all {k} (h : l.length = k) : hi B l k = 0 := by rw [hi, List.drop_of_length_le h.le]; rfl
theorem lo_succ {k} (h : k < l.length) : lo B l (k + 1) = lo B l k + B ^ k * l[k].val := by
  rw [lo, List.take_succ_eq_append_getElem h, nats_append, Nat.ofDigits_append, nats_length, List.length_take_of_le h.le]
  simp [lo, nats]
theorem hi_succ {k} (h : k < l.length) : hi B l k = l[k].val + B * hi B l (k + 1) := by
  rw [hi, List.drop_eq_getElem_cons h, nats, List.map_cons, Nat.ofDigits_cons]; rfl
theorem lo_set {i k} (h : k ≤ i) (x) : lo B (l.set i x) k = lo B l k := by rw [lo, List.take_set_of_le h, lo]
theorem hi_set {i k} (h : i < k) (x) : hi B (l.set i x) k = hi B l k := by rw [hi, List.drop_set_of_lt h, hi]
theorem lo_set_succ {k} (h : k < l.length) (x) : lo B (l.set k x) (k + 1) = lo B l k + B ^ k * x.val := by
  rw [lo_succ _ _ (by simpa), lo_set _ _ le_rfl, List.getElem_set_self]
theorem hi_set_self {k} (h : k < l.length) (x) : hi B (l.set k x) k = x.val + B * hi B l (k + 1) := by
  rw [hi_succ _ _ (by simpa), hi_set _ _ (Nat.lt_succ_self _), List.getElem_set_self]
theorem le_bytes (l : List U8) : Vrf.Lattice.le (bytes l) = Nat.ofDigits 256 (nats l) := by
  simp [Vrf.Lattice.le, bytes, nats, Function.comp_def]
theorem dec_eq_lo (d : coder.Decoder) : dec d = lo 65536 d.digits.val 426 := (lo_all _ _ d.digits.property).symm
theorem dec_eq_hi (d : coder.Decoder) : dec d = hi 65536 d.digits.val 0 := rfl
theorem two_digits (k : ℕ) : 256 ^ (2 * k) = 65536 ^ k := by rw [pow_mul]; rfl
theorem dec_lt (d : coder.Decoder) : dec d < 256 ^ 852 := by
  have := ofDigits_lt (B := 65536) (a := nats d.digits.val) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; scalar_tac
  rwa [nats_length, show d.digits.val.length = 426 from d.digits.property, ← two_digits] at this
/-- Entry s of a table of cumulative frequencies. -/
theorem IsTable.length {t f} (h : IsTable t f) : t.length = f.length + 1 := by simpa using congrArg List.length h.cumulative
theorem IsTable.get {t f} (h : IsTable t f) {s} (hs : s < t.length) : t[s].val = f.below s := by
  have := List.getElem_of_eq h.cumulative (i := s) (by simpa)
  simpa [nats] using this
end VrfRefine.LatticeVrf
