import Proof.Claims.Symbol
import Proof.SymbolText
import Proof.SymbolText.Quiet

namespace HashToGroup.Claim
open Standards Sp800186 Symbol.Twin

theorem symbol_text_384 (x y : List (BitVec 64)) (a b : GF P384.p) (hl : x.length = 6 ∧ y.length = 6)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P384.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.Returns (Symbol.one "p384_is_square" 6) x [mask a] ∧
    Symbol.Returns (Symbol.two "p384_is_square2" 6) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.Returns (Symbol.inverse "p384_invert_is_square" 6) x (inv ++ [mask a]) := by
  intro mask
  obtain ⟨a1, a2, -, a4⟩ := symbol_384 x a hl.1 hx
  have b1 := (symbol_384 y b hl.2 hy).1
  have t := returns_two (.inl rfl) Two384.agrees hl.1 y
  have i := returns_inverse (.inl rfl) Inverse384.agrees x
  simp only [Symbol.isSquare2, a1, b1] at t
  rw [show (Symbol.invertIsSquare x Symbol.P384).1 = _ from a2] at i
  have o := returns_one (.inl rfl) One384.agrees x
  rw [a1] at o
  exact ⟨o, t, _, a4, i⟩

theorem symbol_text_521 (x y : List (BitVec 64)) (a b : GF P521.p) (hl : x.length = 9 ∧ y.length = 9)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P521.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.Returns (Symbol.one "p521_is_square" 9) x [mask a] ∧
    Symbol.Returns (Symbol.two "p521_is_square2" 9) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.Returns (Symbol.inverse "p521_invert_is_square" 9) x (inv ++ [mask a]) := by
  intro mask
  obtain ⟨a1, a2, -, a4⟩ := symbol_521 x a hl.1 hx
  have b1 := (symbol_521 y b hl.2 hy).1
  have t := returns_two (.inr rfl) Two521.agrees hl.1 y
  have i := returns_inverse (.inr rfl) Inverse521.agrees x
  simp only [Symbol.isSquare2, a1, b1] at t
  rw [show (Symbol.invertIsSquare x Symbol.P521).1 = _ from a2] at i
  have o := returns_one (.inr rfl) One521.agrees x
  rw [a1] at o
  exact ⟨o, t, _, a4, i⟩

theorem symbol_text_quiet (X : NistP.Edge.Outside) :
    ∀ f ∈ ["p384_is_square", "p521_is_square", "p384_is_square2", "p521_is_square2", "p384_invert_is_square",
      "p521_invert_is_square"], NistP.Edge.Quiet Symbol.text X f [] [] :=
  fun f h => plan.quiet NistP.Edge.Q.tame_nil (f, []) (List.mem_map.2 ⟨f, h, rfl⟩)

theorem symbol_text_step (w : Symbol.Regs) : Symbol.Returns Symbol.once w.words (Symbol.step w).words :=
  returns_step w

theorem symbol_frame_384 (x y : List (BitVec 64)) (a b : GF P384.p) (hl : x.length = 6 ∧ y.length = 6)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P384.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.ReturnsOver (Symbol.one "p384_is_square" 6) x [mask a] ∧
    Symbol.ReturnsOver (Symbol.two "p384_is_square2" 6) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.ReturnsOver (Symbol.inverse "p384_invert_is_square" 6) x (inv ++ [mask a]) := by
  intro mask
  obtain ⟨a1, a2, -, a4⟩ := symbol_384 x a hl.1 hx
  have b1 := (symbol_384 y b hl.2 hy).1
  refine ⟨fun X h => ?_, fun X h => ?_, _, a4, fun X h => ?_⟩
  · have o := gives_one (frame_parts h) (.inl rfl) One384.agrees' x
    rwa [a1] at o
  · simpa only [Symbol.isSquare2, a1, b1] using gives_two (frame_parts h) (.inl rfl) Two384.agrees' hl.1 y
  · have i := gives_inverse (frame_parts h) (.inl rfl) Inverse384.agrees' x
    rwa [show (Symbol.invertIsSquare x Symbol.P384).1 = _ from a2] at i

theorem symbol_frame_521 (x y : List (BitVec 64)) (a b : GF P521.p) (hl : x.length = 9 ∧ y.length = 9)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P521.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.ReturnsOver (Symbol.one "p521_is_square" 9) x [mask a] ∧
    Symbol.ReturnsOver (Symbol.two "p521_is_square2" 9) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.ReturnsOver (Symbol.inverse "p521_invert_is_square" 9) x (inv ++ [mask a]) := by
  intro mask
  obtain ⟨a1, a2, -, a4⟩ := symbol_521 x a hl.1 hx
  have b1 := (symbol_521 y b hl.2 hy).1
  refine ⟨fun X h => ?_, fun X h => ?_, _, a4, fun X h => ?_⟩
  · have o := gives_one (frame_parts h) (.inr rfl) One521.agrees' x
    rwa [a1] at o
  · simpa only [Symbol.isSquare2, a1, b1] using gives_two (frame_parts h) (.inr rfl) Two521.agrees' hl.1 y
  · have i := gives_inverse (frame_parts h) (.inr rfl) Inverse521.agrees' x
    rwa [show (Symbol.invertIsSquare x Symbol.P521).1 = _ from a2] at i

theorem symbol_frame_quiet (X : NistP.Edge.Outside) (h : NistP.Edge.Tame X ["step"] []) :
    ∀ f ∈ ["p384_is_square", "p521_is_square", "p384_is_square2", "p521_is_square2", "p384_invert_is_square",
      "p521_invert_is_square"], NistP.Edge.Quiet Symbol.frame X f [] ["step"] :=
  fun f e => plan'.quiet h (f, []) (List.mem_map.2 ⟨f, e, rfl⟩)

end HashToGroup.Claim
