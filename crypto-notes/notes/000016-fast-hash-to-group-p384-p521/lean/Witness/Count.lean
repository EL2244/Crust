import Witness.Exec

/-!
# Counting preimages on a small curve by running the executable on every input

All counts are held in one number, as its digits in base p^2 + 1, so the kernel runs each input once.
-/
namespace HashToGroup.Proof.Witness
open NistP Finset

/-- The digit i of a sum of fewer than M powers of M is the number of terms with exponent i. -/
theorem digit_sum_pow {α : Type*} {M : ℕ} (i : ℕ) (S : Finset α) (c : α → ℕ) (h : #S < M) :
    (∑ a ∈ S, M ^ c a) / M ^ i % M = #{a ∈ S | c a = i} := by
  have split (S : Finset α) (c : α → ℕ) :
      ∑ a ∈ S, M ^ c a = #{a ∈ S | c a = 0} + M * ∑ a ∈ S with c a ≠ 0, M ^ (c a - 1) := by
    rw [← sum_filter_add_sum_filter_not S (c · = 0), card_eq_sum_ones, mul_sum]
    congr 1 <;> refine sum_congr rfl fun a ha => ?_
    · rw [(mem_filter.1 ha).2, pow_zero]
    · rw [← pow_succ', Nat.sub_one_add_one (mem_filter.1 ha).2]
  induction i generalizing S c with
  | zero => rw [split, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((card_filter_le ..).trans_lt h)]
  | succ i ih =>
    rw [split, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ((card_filter_le ..).trans_lt h), zero_add, ih _ _ ((card_filter_le ..).trans_lt h), filter_filter]
    exact congrArg card (filter_congr fun a _ => by omega)

/-- The place of the digit of a point: its abscissa and the parity of its ordinate. -/
def place : EPoint → ℕ
  | none => 0
  | some (x, y) => 2 * x + y % 2 + 1

/-- The counts of all outputs of e on pairs of numbers below p. -/
def tally (p : ℕ) [NeZero p] (e : ℕ → ℕ → EPoint) : ℕ :=
  ∑ a : ZMod p × ZMod p, (p * p + 1) ^ place (e a.1.val a.2.val)

/-- The count of one point. -/
def digit (p tally : ℕ) (v : EPoint) : ℕ := tally / (p * p + 1) ^ place v % (p * p + 1)

/-- The points of the curve, in reduced coordinates. -/
def points (p b : ℕ) : Finset EPoint :=
  insertNone {a ∈ range p ×ˢ range p | a.2 ^ 2 % p = Exec.cubic p b a.1 % p}

variable {C : Curve}

theorem place_injective : Function.Injective fun P : C.Point => place (C.toExec P) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp only [Curve.toExec, place] at e
  · rfl
  · omega
  · omega
  have a : IsAff (.some x y h : C.Point) x y := ⟨h, rfl⟩
  have a' : IsAff (.some x' y' h' : C.Point) x' y' := ⟨h', rfl⟩
  refine ((a.x_eq_iff a').1 (ZMod.val_injective _ (by omega))).resolve_right fun n => ?_
  have := odd_neg_iff (yOf_ne_zero a'.ne_zero)
  rw [(IsAff.xOf_eq a').2, ← (a.unique (y' := -y') (n ▸ a'.neg)).2, odd, odd] at this
  omega

theorem toExec_injective : Function.Injective C.toExec := fun _ _ e => place_injective (congrArg place e)

theorem mem_points {v : EPoint} : v ∈ points C.p C.b ↔ ∃ P, C.toExec P = v := by
  rcases v with _ | ⟨x, y⟩
  · exact iff_of_true none_mem_insertNone ⟨0, rfl⟩
  simp only [points, some_mem_insertNone, mem_filter, mem_product, mem_range, mod_eq_iff, cast_cubic, Nat.cast_pow]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    obtain ⟨_, h, rfl⟩ := Curve.exists_isAff_of_eqn h
    exact ⟨.some _ _ h, by rw [Curve.toExec, ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy]⟩
  · rintro ⟨_ | ⟨x, y, h⟩, e⟩ <;> cases e
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact ⟨⟨x.val_lt, y.val_lt⟩, IsAff.eqn ⟨h, rfl⟩⟩

/-- The numbers of preimages of all points, with multiplicity. -/
noncomputable def sizes (f : C.F × C.F → C.Point) : Multiset ℕ := univ.val.map (fibre f)

theorem tv_eq (f : C.F × C.F → C.Point) :
    tv f = ((sizes f).map fun c : ℕ => |(c : ℝ) / C.p ^ 2 - 1 / C.n|).sum / 2 := by
  rw [tv, sizes, Multiset.map_map, Fintype.card_prod, card_F, card_point, one_div_mul_eq_div, Nat.cast_mul, sq]
  rfl

variable [C.Layout] {f : C.F × C.F → C.Point} {e : ℕ → ℕ → EPoint}
  (h : ∀ b : Bytes C × Bytes C, C.toExec (fromBytes f b) = e (beNat b.1) (beNat b.2))
include h

theorem toExec_eq (a : C.F × C.F) : C.toExec (f a) = e a.1.val a.2.val := by
  simpa [fromBytes_ofField, beNat_ofField] using h (ofField a.1 ⟨0, by positivity⟩, ofField a.2 ⟨0, by positivity⟩)

theorem fibre_eq_digit (P : C.Point) : fibre f P = digit C.p (tally C.p e) (C.toExec P) := by
  rw [digit, tally, digit_sum_pow _ _ _ (by rw [card_univ, Fintype.card_prod, card_F]; omega), fibre]
  congr; funext a
  rw [← toExec_eq h, eq_iff_iff]
  exact place_injective.eq_iff.symm

/-- The numbers of preimages: of all points, of the identity and of the image of (0, 0). -/
theorem census {m : Multiset ℕ} {z c : ℕ} (run : (seq (tally C.p e) fun T => decide
      ((points C.p C.b).val.map (digit C.p T) = m ∧ digit C.p T none = z ∧ digit C.p T (e 0 0) = c)) = true) :
    sizes f = m ∧ fibre f 0 = z ∧ fibre f (f (0, 0)) = c := by
  have : points C.p C.b = univ.map ⟨C.toExec, toExec_injective⟩ := by ext; simp [mem_points]
  rw [seq_eq, decide_eq_true_iff, this, map_val, Multiset.map_map] at run
  simp only [sizes, funext (fibre_eq_digit h), toExec_eq h, ZMod.val_zero]
  exact run

end HashToGroup.Proof.Witness
