import TwoSource.Basic
import Shared.Complexity.Bits.Strings

/-!
# The construction of the correlation breaker (Appendix A.2)

The construction extracts alternately from its two arguments, each output serving as the seed for the next. In every
round it computes an early and a late string from `x`, and a bit of the advice says which of them updates the state.
-/

noncomputable section

namespace TwoSource

variable {n D w d r a : ℕ}

/-- The first `d` bits of a string. -/
def prefixOf (d : ℕ) (x : BitString w) : BitString d := Complexity.resize w d x

theorem law_prefixOf (h : d ≤ w) : law (prefixOf d : BitString w → BitString d) = unif (BitString d) :=
  law_of_surjective (Complexity.resize w d).toAddMonoidHom fun x => ⟨_, Complexity.resize_resize h x⟩

/-- The bits of the advice, followed by those of its complement. -/
def withComplement (advice : BitString a) (l : ℕ) : Bool :=
  decide (∃ j : Fin a, l = j ∧ advice j = 1 ∨ l = a + j ∧ advice j = 0)

/-- For different advice, there is a round in which only the first evaluation takes the late string. -/
theorem exists_late_round {advice advice' : BitString a} (h : advice' ≠ advice) :
    ∃ l < 2 * a, withComplement advice l = true ∧ withComplement advice' l = false := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have bits : ∀ b b' : ZMod 2, b' ≠ b → b = 1 ∧ b' ≠ 1 ∨ b = 0 ∧ b' ≠ 0 := by decide
  simp only [withComplement, decide_eq_true_eq, decide_eq_false_iff_not]
  obtain ⟨hb, hb'⟩ | ⟨hb, hb'⟩ := bits _ _ hj
  · refine ⟨j, by omega, ⟨j, .inl ⟨rfl, hb⟩⟩, ?_⟩
    rintro ⟨j', ⟨eq, bit⟩ | ⟨eq, -⟩⟩
    exacts [hb' (Fin.ext eq ▸ bit), by omega]
  · refine ⟨a + j, by omega, ⟨j, .inr ⟨rfl, hb⟩⟩, ?_⟩
    rintro ⟨j', ⟨eq, -⟩ | ⟨eq, bit⟩⟩
    exacts [by omega, hb' (Fin.ext (Nat.add_left_cancel eq) ▸ bit)]

/-- The four seeded extractors of the construction. The source has `n` bits, the long seed `D`, the state `w`, the short
seeds `d`, and the output `r`. -/
structure FlipFlop (n D w d r : ℕ) where
  extX : BitString n → BitString d → BitString d
  extQ : BitString w → BitString d → BitString d
  extY : BitString D → BitString d → BitString w
  extOut : BitString n → BitString d → BitString r

namespace FlipFlop

variable (B : FlipFlop n D w d r)

/-- The early string, `ρ₀` in the paper. -/
def early (x : BitString n) (q : BitString w) : BitString d := B.extX x (prefixOf d q)

/-- The late string, `ρ₁` in the paper. -/
def late (x : BitString n) (q : BitString w) : BitString d := B.extX x (B.extQ q (B.early x q))

/-- The string that a bit of the advice selects. -/
def lookAhead (x : BitString n) (q : BitString w) (b : Bool) : BitString d := bif b then B.late x q else B.early x q

/-- The state after `l` rounds. -/
def state (x : BitString n) (y : BitString D) (b : ℕ → Bool) : ℕ → BitString w
  | 0 => prefixOf w y
  | l + 1 => B.extY y (B.lookAhead x (state x y b l) (b l))

/-- The correlation breaker. -/
def output (x : BitString n) (y : BitString D) (advice : BitString a) : BitString r :=
  B.extOut x (prefixOf d (B.state x y (withComplement advice) (2 * a)))

/-- The four extractors have error `2⁻ᵉ`, and the state is long enough for `N` evaluations. -/
structure Valid (N e : ℕ) : Prop where
  extX : IsStrongExtractor B.extX (2 * d : ℕ) (2⁻¹ ^ e)
  extQ : IsStrongExtractor B.extQ (2 * d : ℕ) (2⁻¹ ^ e)
  extY : IsStrongExtractor B.extY (2 * w : ℕ) (2⁻¹ ^ e)
  extOut : IsStrongExtractor B.extOut (2 * r + d : ℕ) (2⁻¹ ^ e)
  state_long : 2 * d + 1 + N * d + e ≤ w

end FlipFlop

end TwoSource
