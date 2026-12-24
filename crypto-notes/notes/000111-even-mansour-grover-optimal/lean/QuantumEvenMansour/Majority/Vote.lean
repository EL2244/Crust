import QuantumEvenMansour.Basic.Lengths

/-! # The majority of commuting involutions

Commuting involutions of a set act on its real functions, and in a common eigenbasis they are signs. So one can take
their majority, sgn(σ₁ + ⋯ + σₘ). We define it by counting the votes one at a time, and prove the facts behind
Lemma 7.3:

* it commutes with whatever commutes with every voter, and it is an odd function of the voters;
* it is an isometry if their number is odd;
* it fixes every function that most of them fix. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Finset
open Function (Involutive)
open scoped BigOperators
variable {Ω J : Type}

/-- A linear operator on the real functions on `Ω`. -/
abbrev Operator (Ω : Type) : Type := Module.End ℝ (Ω → ℝ)

/-- The part of a function on which the involution `σ` acts as the sign `ε`. -/
def part (σ : Ω → Ω) (ε : ℝ) : Operator Ω := (1 / 2 : ℝ) • (1 + ε • LinearMap.funLeft ℝ ℝ σ)

theorem part_eq (σ : Ω → Ω) (ε : ℝ) (f : Ω → ℝ) : part σ ε f = (1 / 2 : ℝ) • (f + ε • (f ∘ σ)) := rfl

theorem part_apply (σ : Ω → Ω) (ε : ℝ) (f : Ω → ℝ) (ω : Ω) : part σ ε f ω = 1 / 2 * (f ω + ε * f (σ ω)) := rfl

theorem part_add_part (σ : Ω → Ω) (f : Ω → ℝ) : part σ 1 f + part σ (-1) f = f := by
  funext ω
  simp only [Pi.add_apply, part_apply]
  ring

/-- The operator sgn(`lead` + ∑ σ c), where `c` runs over the voters. -/
def vote (σ : J → Ω → Ω) : (voters : List J) → (lead : ℤ) → Operator Ω
  | [], lead => (lead.sign : ℝ) • 1
  | c :: rest, lead => vote σ rest (lead + 1) * part (σ c) 1 + vote σ rest (lead - 1) * part (σ c) (-1)

variable {σ : J → Ω → Ω}

theorem vote_nil (m : ℤ) (f : Ω → ℝ) : vote σ [] m f = (m.sign : ℝ) • f := rfl

theorem vote_cons (c : J) (l : List J) (m : ℤ) (f : Ω → ℝ) :
    vote σ (c :: l) m f = vote σ l (m + 1) (part (σ c) 1 f) + vote σ l (m - 1) (part (σ c) (-1) f) := rfl

/-- For three voters this is the paper's formula (A + B + C − ABC) / 2. -/
theorem vote_three (a b c : J) (f : Ω → ℝ) (ω : Ω) :
    vote σ [a, b, c] 0 f ω = (f (σ a ω) + f (σ b ω) + f (σ c ω) - f (σ a (σ b (σ c ω)))) / 2 := by
  simp only [vote_cons, vote_nil, Pi.add_apply, Pi.smul_apply, part_apply, smul_eq_mul]
  norm_num [show Int.sign 3 = 1 from rfl]
  ring

/-- On a branch that cannot tell B from C, the terms A and ABC cancel, and only B is left. -/
theorem vote_three_of_alike (invol : ∀ c, Involutive (σ c)) (comm : ∀ c c', Function.Commute (σ c) (σ c')) (a : J) {b c : J}
    {f : Ω → ℝ} (alike : ∀ ω, f (σ c ω) = f (σ b ω)) (ω : Ω) : vote σ [a, b, c] 0 f ω = f (σ b ω) := by
  rw [vote_three, comm b c, comm a c, alike, alike, comm a b, invol b]
  ring

/-- An operator that commutes with every voter commutes with the vote. -/
theorem vote_comm (A : Operator Ω) (l : List J) (h : ∀ c ∈ l, ∀ f, A (f ∘ σ c) = A f ∘ σ c) (m : ℤ) (f : Ω → ℝ) :
    A (vote σ l m f) = vote σ l m (A f) := by
  induction l generalizing m f with
  | nil => rw [vote_nil, vote_nil, map_smul]
  | cons c l ih =>
    rw [List.forall_mem_cons] at h
    have parts (ε : ℝ) : A (part (σ c) ε f) = part (σ c) ε (A f) := by
      rw [part_eq, part_eq, map_smul, map_add, map_smul, h.1]
    rw [vote_cons, vote_cons, map_add, ih h.2, ih h.2, parts, parts]

/-- An operator that reverses every vote reverses the result. -/
theorem vote_anticomm (A : Operator Ω) (h : ∀ c f, A (f ∘ σ c) = -(A f ∘ σ c)) (l : List J) (m : ℤ) (f : Ω → ℝ) :
    A (vote σ l m f) = -vote σ l (-m) (A f) := by
  have parts (c ε f) : A (part (σ c) ε f) = part (σ c) (-ε) (A f) := by
    rw [part_eq, part_eq, map_smul, map_add, map_smul, h, smul_neg, neg_smul]
  induction l generalizing m f with
  | nil => rw [vote_nil, vote_nil, map_smul, Int.sign_neg, Int.cast_neg, neg_smul, neg_neg]
  | cons c l ih =>
    rw [vote_cons, vote_cons, map_add, ih, ih, parts, parts, neg_neg, show -(m + 1) = -m - 1 by omega,
      show -(m - 1) = -m + 1 by omega, neg_add_rev]

/-- If every voter exchanges the factors `u` and `u'`, then so does the majority. -/
theorem vote_mul {u u' : Ω → ℝ} (h : ∀ c ω, u (σ c ω) = u' ω) (h' : ∀ c ω, u' (σ c ω) = u ω) (l : List J)
    (f : Ω → ℝ) : vote σ l 0 (fun ω => u ω * f ω) = fun ω => u' ω * vote σ l 0 f ω := by
  -- The voters commute with u + u' and anticommute with u − u'.
  have even := vote_comm (σ := σ) (LinearMap.mulLeft ℝ (u + u')) l (fun c _ f => by funext ω; simp [h, h', add_comm]) 0 f
  have odd := vote_anticomm (σ := σ) (LinearMap.mulLeft ℝ (u - u')) (fun c f => by funext ω; simp [h, h', sub_mul]) l 0 f
  simp only [LinearMap.mulLeft_apply, add_mul, sub_mul, map_add, map_sub, neg_zero] at even odd
  funext ω
  have even := congrFun even ω
  have odd := congrFun odd ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_def] at even odd
  linarith

/-- Voters that fix `f` all vote the same way. If they carry the vote, it fixes `f`. -/
theorem vote_eq_self (comm : ∀ c c', Function.Commute (σ c) (σ c')) (fixes : J → Bool) (l : List J) (m : ℤ)
    (f : Ω → ℝ) (fixed : ∀ c, fixes c → ∀ ω, f (σ c ω) = f ω) (most : (l.length : ℤ) < m + 2 * l.countP fixes) :
    vote σ l m f = f := by
  induction l generalizing m f with
  | nil => rw [vote_nil, Int.sign_eq_one_of_pos (by simpa using most), Int.cast_one, one_smul]
  | cons c l ih =>
    have parts (ε : ℝ) (c' : J) (h : fixes c') (ω : Ω) : part (σ c) ε f (σ c' ω) = part (σ c) ε f ω := by
      rw [part_apply, part_apply, comm c c', fixed c' h, fixed c' h]
    rw [List.length_cons, List.countP_cons] at most
    rw [vote_cons, ih _ _ (parts 1) (by split_ifs at most <;> omega)]
    suffices vote σ l (m - 1) (part (σ c) (-1) f) = part (σ c) (-1) f by rw [this, part_add_part]
    split_ifs at most with hc
    · have : part (σ c) (-1) f = 0 := by
        funext ω
        rw [part_apply, fixed c hc, Pi.zero_apply]
        ring
      rw [this, map_zero]
    · exact ih _ _ (parts (-1)) (by omega)

variable [Fintype Ω]

/-- Pythagoras. -/
theorem expect_add_sq {a b : Ω → ℝ} (orthogonal : 𝔼 ω : Ω, a ω * b ω = 0) :
    𝔼 ω : Ω, (a ω + b ω) ^ 2 = 𝔼 ω : Ω, a ω ^ 2 + 𝔼 ω : Ω, b ω ^ 2 := by
  simp only [add_sq', mul_assoc, expect_add_distrib, ← mul_expect, orthogonal, mul_zero, add_zero]

/-- An even function is orthogonal to an odd one. -/
theorem expect_even_mul_odd {τ : Ω → Ω} (invol : Involutive τ) {a b : Ω → ℝ} (even : a ∘ τ = a) (odd : b ∘ τ = -b) :
    𝔼 ω : Ω, a ω * b ω = 0 := by
  have : 𝔼 ω : Ω, (a ∘ τ) ω * (b ∘ τ) ω = 𝔼 ω : Ω, a ω * b ω := expect_comp invol.toPerm fun ω => a ω * b ω
  rw [even, odd] at this
  simp only [Pi.neg_apply, mul_neg, expect_neg_distrib] at this
  linarith

/-- A vote that cannot end in a tie is an isometry. -/
theorem expect_vote_sq (invol : ∀ c, Involutive (σ c)) (comm : ∀ c c', Function.Commute (σ c) (σ c')) (l : List J)
    (m : ℤ) (f : Ω → ℝ) (noTie : (m + l.length) % 2 = 1) : 𝔼 ω : Ω, vote σ l m f ω ^ 2 = 𝔼 ω : Ω, f ω ^ 2 := by
  induction l generalizing m f with
  | nil =>
    rw [List.length_nil] at noTie
    obtain neg | pos : m < 0 ∨ 0 < m := by omega
    · simp [vote_nil, Int.sign_eq_neg_one_of_neg neg]
    · simp [vote_nil, Int.sign_eq_one_of_pos pos]
  | cons c l ih =>
    rw [List.length_cons] at noTie
    have even : part (σ c) 1 f ∘ σ c = part (σ c) 1 f := by
      funext ω; simp only [Function.comp_apply, part_apply, invol c ω]; ring
    have odd : part (σ c) (-1) f ∘ σ c = -part (σ c) (-1) f := by
      funext ω; simp only [Function.comp_apply, Pi.neg_apply, part_apply, invol c ω]; ring
    have passes (m g) : vote σ l m g ∘ σ c = vote σ l m (g ∘ σ c) :=
      vote_comm (LinearMap.funLeft ℝ ℝ (σ c)) l (fun c' _ g => funext fun ω => congrArg g (comm c' c ω)) m g
    simp only [vote_cons, Pi.add_apply]
    rw [expect_add_sq (expect_even_mul_odd (invol c) (by rw [passes, even]) (by rw [passes, odd, map_neg])),
      ih _ _ (by omega), ih _ _ (by omega), ← expect_add_sq (expect_even_mul_odd (invol c) even odd)]
    exact expect_congr rfl fun ω _ => congrArg (· ω ^ 2) (part_add_part (σ c) f)

end QuantumEvenMansour.Majority
