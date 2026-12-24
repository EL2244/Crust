import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Standards.Rfc5649.Lemmas

/-! What SP 800-38F asserts of lengths, of random strings, of long messages and of the earlier specifications. -/
namespace Standards.Sp80038f
open Fips197 (Combination)
open Rfc3394 Rfc5649
variable {n : ℕ} {E D : Block → Block}

/-- The examples of 4.5 whose operations are Lean's. -/
theorem examples : ([0, 0, 1] ++ [1, 0, 1, 1, 1] : Bits) = [0, 0, 1, 1, 0, 1, 1, 1] ∧ len([0, 0, 0, 1, 0]) = 5 :=
  ⟨rfl, rfl⟩

/-- AES meets the hypotheses on the cipher, whichever transformation is designated. -/
theorem aes_inverse {Nk Nr : ℕ} [Combination Nk Nr] (K : KEK Nk) :
    (∀ x, AES_1 K (AES K x) = x) ∧ ∀ x, AES K (AES_1 K x) = x := ⟨AES_1_AES K, AES_AES_1 K⟩

/-! ## Lengths -/

theorem KW_lengths : KW_plaintext n ↔ KW_ciphertext (n + 1) := by unfold KW_plaintext KW_ciphertext; omega

/-- The ciphertext of `n` octets is within the limits for all but the seven greatest `n`. -/
theorem KWP_lengths (h : KWP_plaintext n) : KWP_ciphertext (ceilDiv (8 * n) 64 + 1) ↔ n ≤ 2 ^ 32 - 8 := by
  unfold KWP_plaintext KWP_ciphertext ceilDiv at *; omega

/-! ## Equality of plaintexts, and strings chosen at random -/

theorem card_strings (α : Type) (n : ℕ) : Nat.card (Vector α n) = Nat.card α ^ n := by
  rw [Nat.card_congr (β := Fin n → α) ⟨fun v i => v[i], .ofFn, fun _ => by ext; simp, fun _ => by ext; simp⟩]
  simp [Nat.card_fun]

theorem card_isSome {α β : Type} (f : α → β) (g : β → Option α) (h : ∀ y x, g y = some x ↔ f x = y) :
    Nat.card {y // (g y).isSome} = Nat.card α := by
  refine (Nat.card_eq_of_bijective (fun x => ⟨f x, by simp [(h _ x).2 rfl]⟩) ⟨fun x x' e => ?_, fun y => ?_⟩).symm
  · exact Option.some_inj.1 (((h _ x).2 rfl).symm.trans ((h _ x').2 (Subtype.mk.inj e).symm))
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 y.2
    exact ⟨x, Subtype.ext ((h ..).1 hx)⟩

section
variable (hD : ∀ x, D (E x) = x) (hE : ∀ x, E (D x) = x)
include hD hE

theorem KW_AE_inj {n' : ℕ} (P : Semiblocks n) (P' : Semiblocks n') (h h') :
    (KW_AE E P h).toList = (KW_AE E P' h').toList ↔ P.toList = P'.toList := by
  by_cases e : n = n'
  · subst e
    rw [Vector.toList_inj, Vector.toList_inj, ← KW_AD_eq_some hD hE _ _ (KW_lengths.1 h), (KW_AD_eq_some hD hE ..).2 rfl,
      Option.some_inj, eq_comm]
  · constructor <;> intro e <;> have := congrArg List.length e <;> simp at this <;> omega

theorem KWP_AE_inj (P P' : Bits) (h h') : (KWP_AE E P h).toList = (KWP_AE E P' h').toList ↔ P = P' := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  have l : 2 ≤ ceilDiv len(P') 64 + 1 ∧ 6 * (ceilDiv len(P') 64 + 1 - 1) < 2 ^ 64 := by
    unfold KWP_plaintext ceilDiv at *; omega
  exact Option.some_inj.1 (((recover_unwrapAny hD hE _ P l).2 ⟨h, e⟩).symm.trans
    ((recover_unwrapAny hD hE _ P' l).2 ⟨h', rfl⟩))

/-- Exactly one in `2^64` of all strings of a valid length is a ciphertext of KW. -/
theorem card_KW (h) :
    Nat.card {C : Semiblocks (n + 1) // (KW_AD D C h).isSome} * 2 ^ 64 = Nat.card (Semiblocks (n + 1)) := by
  rw [card_isSome (KW_AE E · (KW_lengths.2 h)) (KW_AD D · h) (KW_AD_eq_some hD hE · · _ _)]
  simp [card_strings, mul_add, pow_add]

/-- The share for KWP is `2^-64 (1 + 2^-8 + … + 2^-56)`. -/
theorem card_KWP (h) : Nat.card {C : Semiblocks (n + 1) // (KWP_AD D C h).isSome} * 2 ^ 64 * 2 ^ 56 =
    Nat.card (Semiblocks (n + 1)) * ∑ b : Fin 8, 2 ^ (8 * b.val) := by
  have hn : 1 ≤ n ∧ n < 2 ^ 29 := by unfold KWP_ciphertext at h; omega
  have valid (b : Fin 8) (P : Vector Bool (64 * (n - 1) + 8 + 8 * b)) : 8 ∣ len(P) ∧ KWP_plaintext (len(P) / 8) := by
    simp [KWP_plaintext]; omega
  rw [← Nat.card_eq_of_bijective (α := Σ b : Fin 8, Vector Bool (64 * (n - 1) + 8 + 8 * b))
    (fun P => ⟨(KWP_AE E P.2 (valid ..)).cast (by simp [ceilDiv]; omega),
      Option.isSome_of_eq_some ((KWP_AD_eq_some hD hE _ P.2 _).2 ⟨valid .., rfl⟩)⟩) ⟨?inj, ?surj⟩]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have (k : ℕ) : Finite (Vector Bool k) := Nat.finite_of_card_ne_zero (by simp [card_strings])
    simp only [Nat.card_sigma, card_strings, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Finset.sum_mul,
      Finset.mul_sum, ← pow_add]
    exact Finset.sum_congr rfl fun _ _ => by congr 1; omega
  · rintro ⟨b, P⟩ ⟨b', P'⟩ e
    have := (KWP_AE_inj hD hE ..).1 (congrArg (·.val.toList) e)
    obtain rfl : b = b' := by have := congrArg List.length this; simp at this; omega
    exact congrArg _ (Vector.toList_inj.1 this)
  · rintro ⟨C, hC⟩
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hC
    obtain ⟨hP, e⟩ := (KWP_AD_eq_some hD hE ..).1 hP
    have l : 64 * ((len(P) + 63) / 64 + 1) = 64 * (n + 1) :=
      Vector.length_toList.symm.trans ((congrArg List.length e).trans Vector.length_toList)
    refine ⟨⟨⟨(len(P) - 64 * (n - 1) - 8) / 8, by omega⟩, ⟨P.toArray, by simp; omega⟩⟩, Subtype.ext ?_⟩
    exact Vector.toList_inj.1 e

end

/-! ## Extremely long messages -/

section
variable {m : ℕ} (D) (S : Semiblocks m) (T U : Semiblock)

/-- `A^t` in Algorithm 2 for `W⁻¹(S || T)`, after the steps from `6m` down to `t + 1`. -/
def A (t : ℕ) : Semiblock := (unwound D (6 * m) (state (n := m + 1) (S ++ T) (by omega)) (6 * m - t)).1

/-- The collision conditions, as printed. -/
def Collisions (i₁ i₂ i₃ i₄ i₅ i₆ : ℕ) : Prop :=
  (0 < i₁ ∧ i₁ < m ∧ i₁ + m < i₂ ∧ i₂ + m < i₃ ∧ i₃ + m < i₄ ∧ i₄ + m < i₅ ∧ i₅ + m < i₆ ∧ i₆ ≤ 6 * m) ∧
    ∀ i ∈ [i₁, i₂, i₃, i₄, i₅, i₆], A D S T i = A D S U i

variable {D S T U} {i₁ i₂ i₃ i₄ i₅ i₆ : ℕ}

private theorem start {m : ℕ} (S : Semiblocks (m + 1)) (T U : Semiblock) {x y : State}
    (hx : state (n := m + 1 + 1) (S ++ T) (by omega) = x) (hy : state (n := m + 1 + 1) (S ++ U) (by omega) = y) :
    x.2.length = m + 1 ∧ y.2.length = m + 1 ∧ Agree (unwound D (6 * (m + 1)) x 0) (unwound D (6 * (m + 1)) y 0) 0 m := by
  subst hx hy
  refine ⟨by simp [state], by simp [state], fun j _ hj => ?_⟩
  simp only [unwound, state, List.getElem?_ofFn, Nat.add_sub_cancel, show j < m + 1 by omega, dite_true]
  congr 1
  ext k hk
  simp [block, show 64 * (j + 1) + k < 64 * (m + 1) by omega]

/-- Equation 1 with `d = i₁`, if `i₆ < 6m`. -/
theorem equation_1 (c : Collisions D S T U i₁ i₂ i₃ i₄ i₅ i₆) (h₆ : i₆ < 6 * m) (h) :
    MSB (64 * i₁) (W_inv (n := m + 1) D (S ++ T) h) (by have := c.1; bound) =
      MSB (64 * i₁) (W_inv (n := m + 1) D (S ++ U) h) (by have := c.1; bound) := by
  obtain ⟨c, e⟩ := c
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, A] at e
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
  rw [← Vector.toList_inj, toList_MSB, toList_MSB, W_inv_eq_unwound, W_inv_eq_unwound, Nat.add_sub_cancel]
  generalize hx : state (n := m + 1 + 1) (S ++ T) _ = x at *
  generalize hy : state (n := m + 1 + 1) (S ++ U) _ = y at *
  obtain ⟨lx, ly, start⟩ := start (D := D) S T U hx hy
  have r₆ := Agree.round lx ly start e₆ (i₆ - 5 * (m + 1)) (m + 1) (by omega)
  have r₅ := Agree.round lx ly r₆.2 e₅ (i₅ - 4 * (m + 1)) (2 * (m + 1)) (by omega)
  have r₄ := Agree.round lx ly r₅.2 e₄ (i₄ - 3 * (m + 1)) (3 * (m + 1)) (by omega)
  have r₃ := Agree.round lx ly r₄.2 e₃ (i₃ - 2 * (m + 1)) (4 * (m + 1)) (by omega)
  have r₂ := Agree.round lx ly r₃.2 e₂ (i₂ - (m + 1)) (5 * (m + 1)) (by omega)
  have r₁ := Agree.round lx ly r₂.2 e₁ i₁ (6 * (m + 1)) (by omega)
  have := congrArg (List.take (64 * i₁)) (Agree.take_bits r₁.1 r₁.2)
  rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this

/-- `W⁻¹(S || T)` and `W⁻¹(S || U)` have the same first semiblock, at every length for which Algorithm 2 is defined. -/
theorem check_collisions (c : Collisions D S T U i₁ i₂ i₃ i₄ i₅ i₆) (h₆ : i₆ < 6 * m) (h) :
    MSB 64 (W_inv (n := m + 1) D (S ++ T) h) = MSB 64 (W_inv (n := m + 1) D (S ++ U) h) := by
  have := c.1
  have e := congrArg (List.take 64 ·.toList) (equation_1 c h₆ h)
  simp only [toList_MSB, List.take_take, Nat.min_eq_left (show 64 ≤ 64 * i₁ by omega)] at e
  exact Vector.toList_inj.1 e

/-- After a collision at `j` with `5m < j < 6m`, a collision at `j - m` lasts to `j - m - 1`, the next index of the
procedure. -/
theorem collision_lasts {j : ℕ} (hj : 5 * m < j ∧ j < 6 * m) (e : A D S T j = A D S U j)
    (e' : A D S T (j - m) = A D S U (j - m)) : A D S T (j - m - 1) = A D S U (j - m - 1) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold A at *
  generalize hx : state (n := m + 1 + 1) (S ++ T) _ = x at *
  generalize hy : state (n := m + 1 + 1) (S ++ U) _ = y at *
  obtain ⟨lx, ly, start⟩ := start (D := D) S T U hx hy
  have one (k) := Agree.back (D := D) ((length_unwound (D := D) (6 * (m + 1)) x k).trans lx)
    ((length_unwound (D := D) (6 * (m + 1)) y k).trans ly) (6 * (m + 1) - k)
  have drift (i) : Agree (unwound D (6 * (m + 1)) x (m + 1 + i)) (unwound D (6 * (m + 1)) y (m + 1 + i)) i
      (j - 5 * (m + 1) + i) := by
    induction i with
    | zero => exact (Agree.round lx ly start e (j - 5 * (m + 1)) (m + 1) (by omega)).2
    | succ i ih => exact (one _).1 _ _ ih
  rw [show 6 * (m + 1) - (j - (m + 1)) = m + 1 + (6 * (m + 1) - j) by omega] at e'
  rw [show 6 * (m + 1) - (j - (m + 1) - 1) = m + 1 + (6 * (m + 1) - j) + 1 by omega]
  exact ((one _).2 e' fun i _ _ => drift _ i (by omega) (by omega)).1

/-- With the identity as the cipher, the conditions with `i₆ < 6m` are met for all `S`, `T` and `U`, and every
plaintext of seven semiblocks has a ciphertext `S || T`. -/
theorem collisions_example : (∀ S T U, Collisions (m := 7) id S T U 1 9 17 25 33 41) ∧ ∀ P : Semiblocks 7,
    (∃ (S : Semiblocks 7) (T : Semiblock), ∃ h, KW_AD (n := 7 + 1) id (S ++ T) h = some P) ∧
      ∃ (S : Semiblocks 7) (T : Semiblock), ∃ h, KWP_AD (n := 7 + 1) id (S ++ T) h = some P := by
  have split (C : Semiblocks (7 + 1)) : ∃ (S : Semiblocks 7) (T : Semiblock), S ++ T = C :=
    ⟨MSB (64 * 7) C, LSB 64 C, Vector.toList_inj.1 (by
      rw [Vector.toList_append, toList_MSB, toList_LSB, Vector.length_toList]; exact List.take_append_drop ..)⟩
  refine ⟨fun S T U => ?_, fun P => ⟨?_, ?_⟩⟩
  rotate_left
  · obtain ⟨S, T, e⟩ := split (KW_AE id P (by simp [KW_plaintext]))
    exact ⟨S, T, by simp [KW_ciphertext], (KW_AD_eq_some (E := id) (fun _ => rfl) (fun _ => rfl) ..).2 e.symm⟩
  · have valid : 8 ∣ len(P) ∧ KWP_plaintext (len(P) / 8) := by simp [KWP_plaintext]
    obtain ⟨S, T, e⟩ := split ((KWP_AE id P valid).cast (by rw [Vector.length_toList]; rfl))
    exact ⟨S, T, by simp [KWP_ciphertext], (KWP_AD_eq_some (E := id) (fun _ => rfl) (fun _ => rfl) ..).2
      ⟨valid, (congrArg Vector.toList e).symm⟩⟩
  have (x y : State) (l : x.2.length = 7 ∧ y.2.length = 7) (e : x.1 = y.1) (k) :
      (unwound id 42 x k).1 = (unwound id 42 y k).1 := by
    have (x : State) (t) (l : x.2.length = 7) : (back id t x).1 = x.1 ^^^ tag t := by
      simp [back, List.getLast?_eq_getElem?, l, MSB_append]
    induction k <;> simp [unwound, length_unwound, *]
  exact ⟨by omega, fun _ _ => this _ _ (by simp [state])
    (by ext k hk; simp [state, block, Vector.getElem_append_left (show k < 64 * 7 by omega)]) _⟩

/-- With `i₆ = 6m`, the last condition always holds and Equation 1 can fail. The cipher exchanges the halves. -/
theorem equation_1_fails :
    let D (B : Block) : Block := LSB 64 B ++ MSB 64 B
    (∀ B, D (D B) = B) ∧ Collisions (m := 6) D (zeros _) (zeros 64) ICV1 1 8 15 22 29 36 ∧
      MSB 64 (W_inv (n := 7) D (zeros (64 * 6) ++ zeros 64)) ≠ MSB 64 (W_inv (n := 7) D (zeros (64 * 6) ++ ICV1)) := by
  intro D
  have one (t A r₁ r₂ r₃ r₄ r₅ r₆) :
      back D t (A, [r₁, r₂, r₃, r₄, r₅, r₆]) = (r₆, [A ^^^ tag t, r₁, r₂, r₃, r₄, r₅]) := by
    simp [back, D, MSB_append, LSB_append]
  have start (T h) : state (n := 7) (zeros (64 * 6) ++ T) h =
      (zeros 64, [zeros 64, zeros 64, zeros 64, zeros 64, zeros 64, T]) :=
    state_eq _ (by
      rw [Vector.toList_append, show (zeros (64 * 6)).toList = ((List.replicate 6 (zeros 64)).map (·.toList)).flatten by
        decide +kernel]
      simp only [State.bits, List.replicate, List.map, List.flatten_cons, List.flatten_nil, List.append_assoc,
        List.append_nil])
  refine ⟨fun B => by simp only [D, MSB_append, LSB_append, MSB_append_LSB], ⟨by omega, ?_⟩, ?_⟩
  · simp [A, start, unwound, one]
  · simp only [ne_eq, ← Vector.toList_inj, toList_MSB, W_inv_eq, start, Nat.reduceMul, Nat.reduceSub, backs, one]
    decide +kernel

/-- `S || U` passes the check of KW if `S || T` does, and the first `i₁ - 1` semiblocks of the plaintexts are equal. -/
theorem KW_AD_collisions (c : Collisions D S T U i₁ i₂ i₃ i₄ i₅ i₆) (h₆ : i₆ < 6 * m) (h) {P}
    (hP : KW_AD (n := m + 1) D (S ++ T) h = some P) : ∃ P', KW_AD (n := m + 1) D (S ++ U) h = some P' ∧
      P.toList.take (64 * (i₁ - 1)) = P'.toList.take (64 * (i₁ - 1)) := by
  have e := congrArg Vector.toList (equation_1 c h₆ (by unfold KW_ciphertext at h; omega))
  have := c.1
  simp only [KW_AD, toList_MSB, ne_eq, ite_not, Option.ite_none_right_eq_some, Option.some.injEq,
    ← Vector.toList_inj (ys := ICV1)] at e hP ⊢
  obtain ⟨hP, rfl⟩ := hP
  refine ⟨_, ⟨?_, rfl⟩, ?_⟩
  · have := congrArg (List.take 64) e
    rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega), hP, eq_comm] at this
  · have := congrArg (List.drop 64) e
    simp only [toList_LSB, Vector.length_toList, show 64 * (m + 1) - 64 * (m + 1 - 1) = 64 by omega]
    rwa [List.drop_take, List.drop_take, show 64 * i₁ - 64 = 64 * (i₁ - 1) by omega] at this

/-- The same for KWP, if the plaintext has no padding. -/
theorem KWP_AD_collisions (c : Collisions D S T U i₁ i₂ i₃ i₄ i₅ i₆) (h₆ : i₆ < 6 * m) (h) {P}
    (hP : KWP_AD (n := m + 1) D (S ++ T) h = some P) (l : len(P) = 64 * m) :
    (KWP_AD (n := m + 1) D (S ++ U) h).isSome := by
  have := c.1
  have e := congrArg (List.take 64 ·.toList) (equation_1 c h₆ (by unfold KWP_ciphertext at h; omega))
  simp only [toList_MSB, List.take_take, Nat.min_eq_left (show 64 ≤ 64 * i₁ by omega)] at e
  simp only [KWP_AD_eq, unwrapAny, dif_no (show ¬m + 1 = 2 by omega), recover, Option.ite_none_right_eq_some,
    Option.some.injEq] at hP ⊢
  have e' := congrArg (List.take 32) e
  simp only [List.take_take, show min 32 64 = 32 from rfl] at e'
  obtain ⟨⟨h₁, h₂, h₃, -⟩, hP⟩ := hP
  have := congrArg List.length hP
  simp only [List.length_take, List.length_drop, Vector.length_toList] at this h₂ h₃
  rw [← e, ← e', if_yes ⟨h₁, by simpa, by simpa, by
    rw [List.drop_eq_nil_of_le (by simp; omega), Vector.length_toList, Nat.sub_eq_zero_of_le (by omega)]; rfl⟩]
  rfl

end

/-- The probability of six or more collisions among `m` independent events of probability `2^-64`. -/
def P (m : ℕ) : ℚ :=
  1 - ∑ i ∈ Finset.range 6, (m.choose i : ℚ) * (1 / 2 ^ 64) ^ i * ((2 ^ 64 - 1) / 2 ^ 64) ^ (m - i)

theorem P_eq (m : ℕ) :
    P m = ∑ i ∈ Finset.Ico 6 (m + 1), (m.choose i : ℚ) * (1 / 2 ^ 64) ^ i * ((2 ^ 64 - 1) / 2 ^ 64) ^ (m - i) := by
  have all (k) (hk : m + 1 ≤ k) : ∑ i ∈ Finset.range k,
      (m.choose i : ℚ) * (1 / 2 ^ 64) ^ i * ((2 ^ 64 - 1) / 2 ^ 64) ^ (m - i) = 1 := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hk) fun i _ hi => by
      simp [Nat.choose_eq_zero_of_lt (show m < i by simpa using hi)]]
    calc _ = (1 / 2 ^ 64 + (2 ^ 64 - 1) / 2 ^ 64 : ℚ) ^ m := by
          rw [add_pow]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by norm_num
  rcases le_or_gt 6 (m + 1) with hm | hm
  · rw [Finset.sum_Ico_eq_sub _ hm, all _ le_rfl, P]
  · rw [P, all _ hm.le, Finset.Ico_eq_empty_of_le hm.le]; simp

/-- The approximation is an upper bound. -/
theorem P_le (m : ℕ) : P m ≤ 1 / 720 * (m / 2 ^ 64) ^ 6 := by
  have tail (p q : ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p + q = 1) :
      ∑ i ∈ Finset.Ico 6 (m + 1), (m.choose i : ℚ) * p ^ i * q ^ (m - i) ≤ m.choose 6 * p ^ 6 := by
    rcases le_or_gt 6 m with hm | hm
    · rw [Finset.sum_Ico_eq_sum_range, ← mul_one (_ * p ^ 6), ← one_pow (M := ℚ) (m - 6), ← e, add_pow, Finset.mul_sum,
        show m + 1 - 6 = m - 6 + 1 by omega]
      refine Finset.sum_le_sum fun i _ => ?_
      have : m.choose (6 + i) ≤ m.choose 6 * (m - 6).choose i := by
        have := Nat.choose_mul (n := m) (Nat.le_add_right 6 i)
        rw [Nat.add_sub_cancel_left] at this
        exact this ▸ Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_add_right ..))
      calc _ ≤ (m.choose 6 * (m - 6).choose i : ℚ) * p ^ (6 + i) * q ^ (m - (6 + i)) := by gcongr; exact_mod_cast this
        _ = _ := by rw [Nat.sub_sub]; ring
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; positivity
  calc _ ≤ _ := P_eq m ▸ tail _ _ (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (m ^ 6 / (6 : ℕ).factorial : ℚ) * (1 / 2 ^ 64) ^ 6 := by gcongr; exact Nat.choose_le_pow_div 6 m
    _ = _ := by norm_num [Nat.factorial]; ring

theorem P_lt {m : ℕ} (h : m < 2 ^ 54) : P m < 1 / 2 ^ 64 := by
  have : (m : ℚ) ≤ 2 ^ 54 := by exact_mod_cast h.le
  calc _ ≤ _ := P_le m
    _ ≤ 1 / 720 * ((2 ^ 54 : ℚ) / 2 ^ 64) ^ 6 := by gcongr
    _ < _ := by norm_num

/-! ## RFC 3394 and RFC 5649 -/

variable {Nk Nr : ℕ} [Combination Nk Nr] (K : KEK Nk)

/-- `W` is key wrap with the first semiblock as the initial value, on the same lengths. -/
theorem W_eq_key_wrap (IV : Block64) (P : Vector Block64 n) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64) :
    (W (AES K) ((IV ++ P.flatten).cast (by omega) : Semiblocks (n + 1)) ⟨by omega, h.2⟩).toList =
      (wrap K IV P).flatten.toList :=
  W_eq_wrap K IV P h _ _ Vector.toList_append

theorem KW_AE_eq_wrap (P : Vector Block64 n) (h : KW_plaintext n) :
    (KW_AE (AES K) (P.flatten.cast (mul_comm ..)) h).toList =
      (wrap K defaultIV P (by unfold KW_plaintext at h; omega)).flatten.toList :=
  W_eq_key_wrap K _ P _

theorem KW_AD_eq_unwrap (C : Vector Block64 (n + 1)) (h : KW_ciphertext (n + 1)) :
    (KW_AD (AES_1 K) (C.flatten.cast (mul_comm ..)) h).map (·.toList) =
      (unwrap K defaultIV C (by unfold KW_ciphertext at h; omega)).map (·.flatten.toList) := by
  have h' : 2 ≤ n ∧ 6 * n < 2 ^ 64 := by unfold KW_ciphertext at h; omega
  have := W_inv_eq_unwrapRegisters K C h' (C.flatten.cast (mul_comm ..)) ⟨by omega, h'.2⟩ rfl
  simp only [KW_AD, unwrap, ne_eq, ite_not, ← Vector.toList_inj, toList_MSB, this, apply_ite (Option.map _),
    Option.map_some, Option.map_none, toList_LSB]
  simp [show defaultIV = ICV1 from rfl, show 64 + n * 64 - 64 * n = 64 by omega]

theorem KWP_AE_eq_extendedWrap (Q : Bytes) (h : KWP_plaintext Q.length) :
    (KWP_AE (AES K) (bitsOfBytesMsb Q) (by simpa)).toList =
      (extendedWrap K Q (by unfold KWP_plaintext at h; omega)).flatten.toList :=
  (extendedWrap_eq ..).symm

theorem KWP_AD_eq_extendedUnwrap (C : Vector Block64 (n + 1)) (h : KWP_ciphertext (n + 1)) :
    KWP_AD (AES_1 K) (C.flatten.cast (mul_comm ..)) h =
      (extendedUnwrap K C (by unfold KWP_ciphertext at h; omega)).map bitsOfBytesMsb := by
  rw [KWP_AD_eq, extendedUnwrap_eq]

end Standards.Sp80038f
