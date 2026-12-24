import AnyHardCode.Codes.Time
import Shared.Complexity.PolyTime.Calculus.Algebra

/-! # The length and the prime

Since `n < p`, a polynomial in the length of the input is at most a power of `p`. -/

noncomputable section
namespace AnyHardCode.Shape
open Complexity

theorem two_le_n (s : Shape) : 2 ≤ s.n := s.2.1
theorem n_lt_p (s : Shape) : s.n < s.p := s.2.2.1
theorem three_le_p (s : Shape) : 3 ≤ s.p := s.two_le_n.trans_lt s.n_lt_p

instance (s : Shape) : NeZero s.n := ⟨by have := s.two_le_n; omega⟩

variable {α : Type} {e : α → Tree} {s : α → Shape} {b : Shape → ℕ}

@[ptime] theorem ptime_n (h : PTime e s) : PTime e fun a => (s a).n := PTree.fst h
@[ptime] theorem ptime_p (h : PTime e s) : PTime e fun a => (s a).p := PTree.snd h

theorem pring (h : PTime e s) : PRing e fun a => ZMod (s a).p := .zmod (ptime_p h)

theorem pring_code : PRing enc fun x : Σ s : Shape, s.Code => ZMod x.1.p := pring (PTime.sigmaFst .self)

theorem size_enc_le (s : Shape) : (enc s).size ≤ 5 * s.p := by
  have : (enc s).size = (enc s.n).size + (enc s.p).size + 1 := rfl
  have := s.n_lt_p
  simp only [size_enc_nat] at *
  omega

theorem exists_le_pow (h : PBound enc b) : ∃ C, ∀ s, b s ≤ s.p ^ C :=
  (h.pull_of_size (e' := fun s : Shape => enc s.p) (fun s => s)
    (((PBound.const 5).mul (PTime.pbound (n := Shape.p) PTree.self)).of_le size_enc_le)).exists_le_pow
    fun s => Nat.le_of_succ_le s.three_le_p

/-- A polynomial in the length of a code is at most a power of `p`. -/
theorem exists_le_pow_of_code {b : (Σ s : Shape, s.Code) → ℕ} (h : PBound enc b) : ∃ C, ∀ x, b x ≤ x.1.p ^ C :=
  have columns := Listed.fin (ptime_n PTime.self)
  let ⟨_, bound, le⟩ := PBound.exists_forall_le (e := enc) h (.matrix columns columns (pring .self).listed.bounded)
  (exists_le_pow bound).imp fun _ le' x => (le x).trans (le' x.1)

/-! ## The numbers of scalars, points and masks -/

variable (s : Shape)

theorem card_scalars : Fintype.card (ZMod s.p)ˣ < s.p := ZMod.card_units s.p ▸ Nat.sub_one_lt (NeZero.ne _)

theorem length_lt_char : s.n < ringChar (ZMod s.p) := (ZMod.ringChar_zmod_n _).symm ▸ s.n_lt_p

/-- This is why the field must be a prime field. -/
theorem scalars_lt_char : Fintype.card (ZMod s.p)ˣ < ringChar (ZMod s.p) :=
  s.card_scalars.trans_eq (ZMod.ringChar_zmod_n _).symm

theorem card_points : Fintype.card (Point (ZMod s.p) s.n) ≤ s.n * s.p := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ s.card_scalars.le

/-- The parties imitate the exact draws to this many binary places. -/
def precision : ℕ := s.n * s.p * s.n + 4

/-- So their errors are much smaller than the chance of guessing a mask. -/
theorem card_masks : Nat.card (Mask (ZMod s.p) s.n) * 2 ^ 4 ≤ 2 ^ s.precision := by
  have injective : Function.Injective fun (g : Mask (ZMod s.p) s.n) i => (g.perm i, g.scale i) := fun g h same =>
    Mask.ext (Equiv.ext fun i => congr(($same i).1)) (funext fun i => congr(($same i).2))
  grw [Nat.card_le_card_of_injective _ injective, Nat.card_eq_fintype_card, Fintype.card_pi_const,
    s.card_points.trans Nat.lt_two_pow_self.le, precision, pow_add, pow_mul _ (s.n * s.p)]

theorem n_le_precision : s.n ≤ s.precision :=
  Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)))

end AnyHardCode.Shape
