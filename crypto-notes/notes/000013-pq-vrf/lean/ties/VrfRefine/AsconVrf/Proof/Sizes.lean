import VrfRefine.AsconVrf.Proof.Bits
/-! # Parameters and challenges -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.params lean.proof
variable {s : Size} {p : Params}

@[step] theorem tree_count_spec (h : size p = s) : p.tree_count ⦃ r => r.val = s.τ ⦄ := by
  subst h; cases p <;> simp [Params.tree_count, size, Size.τ]
@[step] theorem challenge_bits_spec (h : size p = s) : p.challenge_bits ⦃ r => r.val = s.b ⦄ := by
  subst h; cases p <;> simp [Params.challenge_bits, size, Size.b]
@[step] theorem challenge_bytes_spec (h : size p = s) : p.challenge_bytes ⦃ r => r.val = (s.b + 7) / 8 ⦄ := by
  unfold Params.challenge_bytes; step*
@[step] theorem commitment_bytes_spec (h : size p = s) : p.commitment_bytes ⦃ r => r.val = s.c ⦄ := by
  subst h; cases p <;> simp [Params.commitment_bytes, size, Size.c]
theorem start_eq (i : Fin s.τ) : Size.start s i = Crt.start (fun i => Crt.depth s.τ s.b i - 1 + 1) i := rfl
theorem start_formula (i : Fin s.τ) :
    Size.start s i = if i.val < s.b % s.τ then i * (s.b / s.τ + 1) else i * (s.b / s.τ) + s.b % s.τ := by
  rw [start_eq]; revert i; cases s <;> decide +kernel
@[step] theorem tree_spec (h : size p = s) (i : Usize) (l : i.val < s.τ) : p.tree i ⦃ r => ShapeIs s r ⟨i.val, l⟩ ⦄ := by
  obtain ⟨h0, h1, h2, h3, -, -, -, h4⟩ := s.bounds Unit
  have := usize_big
  have a := Nat.div_le_self s.b s.τ
  have b := Nat.mod_lt s.b h0
  have c : i.val * (s.b / s.τ + 1) ≤ 14 * 118 := Nat.mul_le_mul (by omega) (by omega)
  have d : i.val * (s.b / s.τ) ≤ 14 * 118 := Nat.mul_le_mul (by omega) (by omega)
  unfold Params.tree ShapeIs
  rw [(h4 _).2.2.1, start_formula, Crt.depth]
  step*
  all_goals simp_all
theorem pos_eq_start (i : Fin s.τ) (t) : Crt.pos (n := s.G.n) ⟨i, t⟩ = Size.start s i + t := rfl
/-- The trees follow one another. -/
theorem start_succ (i : Fin s.τ) : Size.start s i + (s.G.n i + 1) = if h : i + 1 < s.τ then Size.start s ⟨i + 1, h⟩ else s.b := by
  change _ + (Crt.depth s.τ s.b i - 1 + 1) = _
  simp only [start_eq]; revert i; cases s <;> decide +kernel
@[step] theorem challenge_new_spec (h : size p = s) (w : U128) :
    Challenge.new p w ⦃ r => r = if w.val ≠ 0 ∧ w.val < 2 ^ s.b then some w else none ⦄ := by
  obtain ⟨-, -, -, h3, -⟩ := s.bounds Unit
  have e : w.val >>> s.b = 0 ↔ w.val < 2 ^ s.b := by simp [Nat.shiftRight_eq_div_pow]
  unfold Challenge.new
  step*
  all_goals simp_all [nums]
@[step] theorem challenge_bits_spec' (c : U128) : Challenge.bits c ⦃ r => r = c ⦄ := by simp [Challenge.bits]
theorem bit_shiftRight (a k t : ℕ) : bit (a >>> k) t = bit a (k + t) := by simp [bit]
theorem bit_mod (a k t : ℕ) : bit (a % 2 ^ k) t = if t < k then bit a t else 0 := by
  by_cases l : t < k <;> simp [bit, l]
@[step] theorem hidden_leaf_spec (c : U128) (t) {x i} (hc : ChalIs s c x) (ht : ShapeIs s t i) :
    Challenge.hidden_leaf c t ⦃ r => r.val < 2 ^ (s.G.n i + 1) ∧ Size.leaf _ r.val = part x i ⦄ := by
  obtain ⟨-, -, -, h3, -, -, -, h4⟩ := s.bounds Unit
  obtain ⟨-, t1, t2⟩ := ht
  have := (h4 i).2.1
  have : Size.start s i < s.b := pos_lt s _
  have := usize_big
  unfold Challenge.hidden_leaf
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  have l : i2.val < 2 ^ (s.G.n i + 1) := by rw [i2_post, t1]; exact Nat.mod_lt _ (by positivity)
  have : 2 ^ (s.G.n i + 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
  have e : (UScalar.cast .Usize i2).val = i2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := l.trans_le this; clear l i2_post; scalar_tac)
  rw [e]
  refine ⟨l, funext fun u => ?_⟩
  rw [part_eq, hc.2, Size.leaf, i2_post, t1, bit_mod, if_pos u.2, i1_post, bit_shiftRight, t2]; rfl
theorem ChalIs.eq_iff {a b : U128} {x y} (ha : ChalIs s a x) (hb : ChalIs s b y) : a = b ↔ x = y := by
  refine ⟨fun e => funext fun q => by rw [ha.2, hb.2, e], fun e => UScalar.eq_of_val_eq (eq_of_bit ha.1 hb.1 fun k l => ?_)⟩
  obtain ⟨q, rfl⟩ := chalAt_onto s l
  rw [← ha.2, ← hb.2, e]
theorem ChalIs.zero_iff {a : U128} {x} (ha : ChalIs s a x) : a.val = 0 ↔ x = 0 := by
  rw [← ha.eq_iff (b := 0#u128) ⟨by simp, fun q => by simp [bit]⟩]; scalar_tac
theorem pack_chal {c : U128} {x} (h : ChalIs s c x) : pack ((s.b + 7) / 8) (bit c.val) = put ((s.b + 7) / 8) (chalAt s) x :=
  eq_put (chalAt_injective s) (by simp) (fun i l => by rw [bitAt_pack, if_pos l, h.2]) fun k l e => by
    rw [bitAt_pack, if_pos l]
    exact Vrf.Math.bit_of_lt h.1 (not_lt.1 fun a => (chalAt_onto s a).elim e)
end VrfRefine.AsconVrf
