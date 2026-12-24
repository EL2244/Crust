import SixRounds.Definitions
import Shared.Complexity.Math.F2

/-!
# Points, chains and the closure rules

The analysis for six rounds takes place in the real world, with the round functions `F` fixed. A table is then just a set of
points of `F`, and a chain is one encryption, so the graph of the paper's Section 10 is not needed. We name a chain by its
plaintext or by its ciphertext, and count its rounds from the side by which it is named. So every statement about chains
includes its own mirror image.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W]

/-! ## Computing with XOR -/

theorem xor_eq_zero {a b : W} : a + b = 0 ↔ a = b := by rw [← ZModModule.sub_eq_add, sub_eq_zero]

theorem xor_using {a b x : W} (h : a = b) (H : x + (a + b) = 0) : x = 0 := by rwa [h, ZModModule.add_self, add_zero] at H

/-- `xor [h₁, …, hₙ]` proves an equation between words that is the XOR of the given equations. -/
syntax "xor" "[" term,* "]" : tactic
macro_rules
  | `(tactic| xor [$hs,*]) => `(tactic| (
      refine xor_eq_zero.1 ?_
      $[refine xor_using $hs ?_];*
      simp only [add_assoc, add_comm, add_left_comm, ZModModule.add_self, add_add_cancel_left, add_zero, zero_add]))

/-! ## Chains -/

/-- A point of the round functions: a round, a key and an input. -/
abbrev Point (K W : Type) : Type := Fin 6 × K × W

/-- The input of a point. -/
abbrev Point.input {V : Type} (p : Point K V) : V := p.2.2

/-- The `j`-th round, for `1 ≤ j ≤ 6`, counted from the plaintext if `forward` and from the ciphertext otherwise. -/
def nthRound (forward : Bool) (j : ℕ) : Fin 6 := Fin.ofNat 6 (if forward then j - 1 else 6 - j)

theorem nthRound_eq_iff {d d' : Bool} {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ 6) (hj : 1 ≤ j ∧ j ≤ 6) :
    nthRound d i = nthRound d' j ↔ d = d' ∧ i = j ∨ d = !d' ∧ i + j = 7 := by
  cases d <;> cases d' <;> simp [nthRound, Fin.ext_iff, Fin.ofNat] <;> omega

/-- A side of an encryption: a plaintext `(x₀, x₁)` or a ciphertext `(x₆, x₇)`, with its key. The outer word is `x₀` or `x₇`. -/
@[ext] structure Side (K V : Type) where
  forward : Bool
  key : K
  outer : V
  inner : V
deriving DecidableEq

instance {V : Type} [Finite K] [Finite V] : Finite (Side K V) := .of_equiv _ (proxy_equiv% (Side K V))

namespace Side

/-- The side with the given block. -/
def ofQuery (z : K × Bool × (W × W)) : Side K W :=
  if z.2.1 then ⟨true, z.1, z.2.2.1, z.2.2.2⟩ else ⟨false, z.1, z.2.2.2, z.2.2.1⟩

/-- The cipher query at a side. -/
def query (c : Side K W) : K × Bool × (W × W) :=
  (c.key, c.forward, if c.forward then (c.outer, c.inner) else (c.inner, c.outer))

/-- The opposite side, if the cipher answers with the block `y`. -/
def opposite (c : Side K W) (y : W × W) : Side K W := ofQuery (c.key, !c.forward, y)

variable (F : Point K W → W) (c : Side K W)

/-- The words `x₀, …, x₇` of the chain that starts at a side. -/
def word : ℕ → W
  | 0 => c.outer
  | 1 => c.inner
  | j + 2 => word j + F (nthRound c.forward (j + 1), c.key, word (j + 1))

/-- The point at which the chain uses its `j`-th round function. -/
def point (j : ℕ) : Point K W := (nthRound c.forward j, c.key, c.word F j)

/-- The same chain, named by its other side. -/
def rev : Side K W := ⟨!c.forward, c.key, c.word F 7, c.word F 6⟩

/-- All six points of the chain are in `S`. -/
def LiesIn (S : Set (Point K W)) : Prop := ∀ j, 1 ≤ j ∧ j ≤ 6 → c.point F j ∈ S

omit [Module F2 W] in
theorem word_step (j : ℕ) : c.word F (j + 2) = c.word F j + F (c.point F (j + 1)) := rfl

theorem word_rev {i j : ℕ} (h : i + j = 7) : (c.rev F).word F i = c.word F j := by
  induction i using Nat.strong_induction_on generalizing j with | _ i ih => ?_
  match i with
  | 0 => obtain rfl : j = 7 := by omega
         rfl
  | 1 => obtain rfl : j = 6 := by omega
         rfl
  | i + 2 =>
    have round : nthRound (c.rev F).forward (i + 1) = nthRound c.forward (j + 1) :=
      (nthRound_eq_iff (by omega) (by omega)).2 (.inr ⟨rfl, by omega⟩)
    rw [word, ih i (j := j + 2) (by omega) (by omega), ih (i + 1) (j := j + 1) (by omega) (by omega), round, word, add_assoc]
    exact add_eq_left.2 (ZModModule.add_self _)

theorem point_rev (i j : ℕ) (h : i + j = 7 ∧ 1 ≤ i ∧ 1 ≤ j := by omega) : (c.rev F).point F i = c.point F j :=
  Prod.ext ((nthRound_eq_iff (by omega) (by omega)).2 (.inr ⟨rfl, h.1⟩)) (Prod.ext rfl (word_rev F c h.1))

@[simp] theorem rev_rev : (c.rev F).rev F = c :=
  Side.ext (Bool.not_not _) rfl (word_rev F c (i := 7) (j := 0) rfl) (word_rev F c (i := 6) (j := 1) rfl)

variable {F c} {c' : Side K W} {S : Set (Point K W)}

theorem LiesIn.rev (h : c.LiesIn F S) : (c.rev F).LiesIn F S := fun j hj => by
  rw [point_rev F c j (7 - j)]; exact h _ (by omega)

omit [Module F2 W] in
/-- A point that two chains share is in the same round of both. -/
theorem position_eq {i j : ℕ} (h : c.point F i = c'.point F j) (hi : 1 ≤ i ∧ i ≤ 6 := by omega)
    (hj : 1 ≤ j ∧ j ≤ 6 := by omega) : c.forward = c'.forward ∧ i = j ∨ c.forward = !c'.forward ∧ i + j = 7 :=
  (nthRound_eq_iff hi hj).1 (congrArg Prod.fst h)

omit [Module F2 W] in
theorem forward_eq {j : ℕ} (h : c.point F j = c'.point F j) (hj : 1 ≤ j ∧ j ≤ 6 := by omega) : c.forward = c'.forward := by
  rcases position_eq h hj hj with h | h
  · exact h.1
  · omega

omit [Module F2 W] in
/-- **Two adjacent words determine a chain.** -/
theorem eq_of_words (j : ℕ) (hd : c.forward = c'.forward) (hk : c.key = c'.key) (h : c.word F j = c'.word F j)
    (h' : c.word F (j + 1) = c'.word F (j + 1)) : c = c' := by
  induction j with
  | zero => exact Side.ext hd hk h h'
  | succ j ih =>
    rw [word, word, hd, hk, h] at h'
    exact ih (add_right_cancel h') h

omit [Module F2 W] in
theorem key_eq {i j : ℕ} (h : c.point F i = c'.point F j) : c.key = c'.key := congrArg (·.2.1) h

omit [Module F2 W] in
theorem word_eq {i j : ℕ} (h : c.point F i = c'.point F j) : c.word F i = c'.word F j := congrArg (·.2.2) h

omit [Module F2 W] in
theorem eq_of_points (j : ℕ) (h : c.point F j = c'.point F j) (h' : c.point F (j + 1) = c'.point F (j + 1))
    (hj : 1 ≤ j ∧ j ≤ 6 := by omega) : c = c' :=
  eq_of_words j (forward_eq h hj) (key_eq h) (word_eq h) (word_eq h')

end Side

/-! ## The closure rules -/

/-- A set of points to which neither of the first two closure rules of Definition 11.2 applies. The work of the third rule,
(Xor), is done here by the checks (`Checked.second`). -/
structure Closed (F : Point K W → W) (S : Set (Point K W)) : Prop where
  /-- The rule (Length): three points in a row are followed by a fourth. -/
  length : ∀ (c : Side K W) (j : ℕ), j < 3 →
    c.point F (j + 1) ∈ S → c.point F (j + 2) ∈ S → c.point F (j + 3) ∈ S → c.point F (j + 4) ∈ S
  /-- The rule (Meet): a point of round 3 is reached both from the rounds 1, 2 and from the rounds 5, 4. -/
  meet : ∀ c c' : Side K W, c.point F 3 = c'.point F 3 →
    c.point F 1 ∈ S → c.point F 2 ∈ S → c'.point F 4 ∈ S → c'.point F 5 ∈ S → c.point F 3 ∈ S

/-- In a closed set, a chain with three points in a row is complete. -/
theorem Closed.liesIn {F : Point K W → W} {S : Set (Point K W)} (h : Closed F S) {c : Side K W} (j : ℕ)
    (h₁ : c.point F (j + 1) ∈ S) (h₂ : c.point F (j + 2) ∈ S) (h₃ : c.point F (j + 3) ∈ S) (hj : j ≤ 3 := by omega) :
    c.LiesIn F S := by
  have f₀ := h.length c 0; have f₁ := h.length c 1; have f₂ := h.length c 2
  have b₀ := h.length (c.rev F) 0; have b₁ := h.length (c.rev F) 1; have b₂ := h.length (c.rev F) 2
  simp only [Nat.reduceAdd, Nat.reduceLT, forall_const, c.point_rev F 1 6, c.point_rev F 2 5, c.point_rev F 3 4,
    c.point_rev F 4 3, c.point_rev F 5 2, c.point_rev F 6 1] at f₀ f₁ f₂ b₀ b₁ b₂
  rintro i ⟨_, _⟩
  interval_cases j <;> interval_cases i <;> grind

/-! ## The real world -/

/-- A distinguisher may query the cipher and the six round functions. -/
abbrev Distinguisher (K W : Type) : Type := QueryAlg (K × Bool × (W × W) ⊕ Point K W) ((W × W) ⊕ W) Bool

/-- The answers that it gets in the real world. -/
abbrev realWorld (F : Point K W → W) : K × Bool × (W × W) ⊕ Point K W → (W × W) ⊕ W := Sum.map (feistel F) F

/-- The set `S` contains the points that the real world uses to answer a query of the distinguisher. -/
def Covers (F : Point K W → W) (S : Set (Point K W)) : K × Bool × (W × W) ⊕ Point K W → Prop
  | .inl z => (Side.ofQuery z).LiesIn F S
  | .inr p => p ∈ S

/-- The run of `D` in the real world uses only points of `S`, which is closed and has at most `M` points. -/
structure Confined (M : ℕ) (D : Distinguisher K W) (F : Point K W → W) (S : Finset (Point K W)) : Prop where
  small : S.card ≤ M
  closed : Closed F S
  covers : ∀ z ∈ D.asked (realWorld F), Covers F S z

end SixRounds.Six
