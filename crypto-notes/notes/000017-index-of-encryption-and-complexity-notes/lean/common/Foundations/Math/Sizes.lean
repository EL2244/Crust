import Mathlib

/-! Natural numbers bounded by powers of a single number: their sums, products and powers. -/

noncomputable section

namespace Pke

variable {M a b k l : ℕ}

theorem mul_le_pow_add (ha : a ≤ M ^ k) (hb : b ≤ M ^ l) : a * b ≤ M ^ (k + l) :=
  pow_add M k l ▸ Nat.mul_le_mul ha hb

theorem add_le_pow_succ (h2 : 2 ≤ M) (ha : a ≤ M ^ k) (hb : b ≤ M ^ l) (hlk : l ≤ k := by decide) :
    a + b ≤ M ^ (k + 1) :=
  calc a + b ≤ M ^ k + M ^ k := add_le_add ha (hb.trans (Nat.pow_le_pow_right (by omega) hlk))
    _ = M ^ k * 2 := (mul_two _).symm
    _ ≤ M ^ (k + 1) := Nat.mul_le_mul_left _ h2

theorem pow_add_pow_le (h2 : 2 ≤ M) (k l : ℕ) : M ^ k + M ^ l ≤ M ^ (k + l + 1) :=
  add_le_pow_succ h2 (Nat.pow_le_pow_right (by omega) (k.le_add_right l)) le_rfl (l.le_add_left k)

theorem mul_pow_succ_add_pow_le (h2 : 2 ≤ M) (ha : a ≤ M ^ k) (l : ℕ) :
    a * (M ^ l + 1) + M ^ k ≤ M ^ (l + 2 * k + 2) :=
  (Nat.add_le_add_right (mul_le_pow_add ha (pow_add_pow_le h2 l 0)) _).trans
    ((pow_add_pow_le h2 _ k).trans_eq (congrArg _ (by omega)))

theorem le_pow_of_le_two_pow (h2 : 2 ≤ M) (ha : a ≤ 2 ^ k) : a ≤ M ^ k :=
  ha.trans (Nat.pow_le_pow_left h2 k)

/-- A constant factor is absorbed by adding a constant to the exponent. -/
theorem le_pow_add (k : ℕ) (h2 : 2 ≤ M) (ha : a ≤ 2 ^ k * M ^ l) : a ≤ M ^ (l + k) :=
  ha.trans (Nat.add_comm k l ▸ mul_le_pow_add (Nat.pow_le_pow_left h2 k) le_rfl)

theorem add_succ_le_pow (h2 : 2 ≤ M) (ha : a ≤ M ^ k) (hb : b ≤ M ^ k) : a + b + 1 ≤ M ^ (k + 2) :=
  le_pow_add 2 h2 (by have := Nat.one_le_pow k M (by omega); omega)

theorem pow_le_pow_mul {t u k : ℕ} (h : t ≤ u ^ k) (a : ℕ) : t ^ a ≤ u ^ (k * a) :=
  (Nat.pow_le_pow_left h a).trans_eq (pow_mul u k a).symm

theorem pow_le_of_pow_le_of_le {S i j u : ℕ} (h : S ^ j ≤ u) (hij : i ≤ j) (hu : 1 ≤ u) : S ^ i ≤ u := by
  rcases S.eq_zero_or_pos with rfl | hS
  · exact (pow_le_one₀ le_rfl zero_le_one).trans hu
  · exact (Nat.pow_le_pow_right hS hij).trans h

theorem pow_le_two_pow_mul (u a : ℕ) : u ^ a ≤ 2 ^ (u * a) := pow_le_pow_mul Nat.lt_two_pow_self.le a

/-- A bound on the size of a program counting `n` programs, each of size roughly `P`. -/
theorem count_size_le {P c : ℕ} (n : ℕ) (hP : 1 ≤ P) (hc : c ≤ P + 3) : n * (n + 1) * c + 1 ≤ P * (n + 2) ^ 3 :=
  calc n * (n + 1) * c + 1 ≤ n * (n + 1) * (4 * P) + P := by gcongr; omega
    _ = P * (4 * n ^ 2 + 4 * n + 1) := by ring
    _ ≤ P * (n ^ 3 + 2 * n ^ 2 + 8 * n + 7 + (4 * n ^ 2 + 4 * n + 1)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ = P * (n + 2) ^ 3 := by ring

theorem two_pow_mul_log_le (a t : ℕ) : 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a := by
  rcases t.eq_zero_or_pos with rfl | ht
  · cases a <;> simp
  · rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ht.ne') a).trans (Nat.le_add_right _ _)

theorem pow_le_two_pow_mul_log {C D t : ℕ} (hD : 2 * C ≤ D) (ht : 1 ≤ Nat.log 2 t) : t ^ C ≤ 2 ^ (D * Nat.log 2 t) :=
  calc t ^ C ≤ (2 ^ (Nat.log 2 t + 1)) ^ C := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two t).le C
    _ ≤ 2 ^ (D * Nat.log 2 t) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem two_mul_succ_le_two_pow_log (S : ℕ) : 2 * (S + 1) ≤ 2 ^ (Nat.log 2 S + 2) := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by decide) S
  simp only [pow_succ 2, Nat.succ_eq_add_one] at *
  omega

theorem succ_le_two_pow_log (S : ℕ) : S + 1 ≤ 2 ^ (Nat.log 2 S + 2) :=
  le_trans (by omega) (two_mul_succ_le_two_pow_log S)

theorem mul_le_of_sq_le {a b t : ℕ} (ha : a ^ 2 ≤ t) (hb : b ^ 2 ≤ t) : a * b ≤ t := by
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
  rw [mul_pow, sq t]
  exact Nat.mul_le_mul ha hb

theorem mul_lt_of_sq_lt_of_sq_le {a b n : ℕ} (ha : a ^ 2 < n) (hb : b ^ 2 ≤ n) : a * b < n := by
  zify at *
  nlinarith [sq_nonneg ((a : ℤ) - b)]

theorem lt_two_mul_mul_div {n σ : ℕ} (h : 0 < n / σ) : n < 2 * σ * (n / σ) := by
  have hσ : 0 < σ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have := Nat.lt_mul_div_succ n hσ
  nlinarith

/-- If a sequence starts at a positive value and is at most `g ^ J` after `J` steps, then in some step it grows
by a factor of at most `g`. -/
theorem exists_succ_le_mul {N : ℕ → ℕ} {g J : ℕ} (h0 : 0 < N 0) (hJ : 0 < J) (h : N J ≤ g ^ J) :
    ∃ j < J, N (j + 1) ≤ g * N j := by
  by_contra! H
  have grow (j) (hj : j < J) : g ^ (j + 1) < N (j + 1) := by
    induction j with
    | zero => exact lt_of_le_of_lt (by simpa using Nat.le_mul_of_pos_right g h0) (H 0 hj)
    | succ j ih => exact lt_of_le_of_lt (by rw [pow_succ']; exact Nat.mul_le_mul_left g (ih (by omega)).le) (H _ hj)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  exact (grow j j.lt_succ_self).not_ge h

/-! ## Bounding an expression by a monomial in two bounds -/

/-- `a` is bounded by the monomial `c * M ^ i * N ^ j`. -/
def MonoLe (M N a c i j : ℕ) : Prop := a ≤ c * M ^ i * N ^ j

namespace MonoLe
variable {N q c c' i i' j j' : ℕ}

theorem const (c : ℕ) : MonoLe M N c c 0 0 := by simp [MonoLe]

theorem of_le (h : a ≤ M) : MonoLe M N a 1 1 0 := by simpa [MonoLe] using h

theorem of_le_pow (h : a ≤ M ^ i) : MonoLe M N a 1 i 0 := by simpa [MonoLe] using h

theorem of_le_mul (h : a ≤ c * M) : MonoLe M N a c 1 0 := by simpa [MonoLe] using h

theorem of_le_right (h : a ≤ N) : MonoLe M N a 1 0 1 := by simpa [MonoLe] using h

theorem of_le_pred (h : a ≤ N) : MonoLe M (N + 1) a 1 0 1 := of_le_right (Nat.le_succ_of_le h)

theorem mono (hM : 0 < M) (hN : 0 < N) (h : MonoLe M N a c i j) (hi : i ≤ i') (hj : j ≤ j') : MonoLe M N a c i' j' :=
  h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hM hi)) (Nat.pow_le_pow_right hN hj))

theorem add (hM : 0 < M) (hN : 0 < N) (h : MonoLe M N a c i j) (h' : MonoLe M N b c' i' j') :
    MonoLe M N (a + b) (c + c') (max i i') (max j j') :=
  (Nat.add_le_add (h.mono hM hN (le_max_left _ _) (le_max_left _ _))
    (h'.mono hM hN (le_max_right _ _) (le_max_right _ _))).trans_eq (by ring)

theorem mul (h : MonoLe M N a c i j) (h' : MonoLe M N b c' i' j') : MonoLe M N (a * b) (c * c') (i + i') (j + j') :=
  (Nat.mul_le_mul h h').trans_eq (by ring)

theorem pow (h : MonoLe M N a c i j) (k : ℕ) : MonoLe M N (a ^ k) (c ^ k) (i * k) (j * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (by ring)

/-- A power of `M` absorbs the coefficient. -/
theorem le_pow_mul (hq : q ≤ M) (hN : 0 < N) (h : 0 < M → 0 < N → MonoLe M N a c i j)
    (e : 0 < q ∧ i ≤ k ∧ c ≤ q ^ (k - i) ∧ j ≤ 1) : a ≤ M ^ k * N :=
  calc a ≤ c * M ^ i * N ^ j := h (e.1.trans_le hq) hN
    _ ≤ M ^ (k - i) * M ^ i * N ^ 1 := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (e.2.2.1.trans (Nat.pow_le_pow_left hq _))) (Nat.pow_le_pow_right hN e.2.2.2)
    _ = M ^ k * N := by rw [← pow_add, Nat.sub_add_cancel e.2.1, pow_one]

theorem le_pow (hq : q ≤ M) (h : 0 < M → 0 < 1 → MonoLe M 1 a c i j) (e : 0 < q ∧ i ≤ k ∧ c ≤ q ^ (k - i)) :
    a ≤ M ^ k := by
  simpa using le_pow_mul (j := 0) hq one_pos (fun hM hN => by simpa [MonoLe] using h hM hN)
    ⟨e.1, e.2.1, e.2.2, zero_le_one⟩

end MonoLe

/-- Given `h : q ≤ M` with a numeral `q > 0`, the tactic `monomial_bound h` proves goals `a ≤ M ^ k` and
`a ≤ M ^ k * N` (with `N` visibly positive). Here `k` is a numeral, and `a` is formed with `+ * ^` from
numerals, `M`, `N` and terms having a hypothesis `_ ≤ M`, `_ ≤ M ^ i`, `_ ≤ c * M` or `_ ≤ N`
(or `_ ≤ σ` when `N` is `σ + 1`). -/
macro (name := monomialBoundTac) (priority := low) "monomial_bound " h:term : tactic => `(tactic| focus (
  first | (with_reducible apply MonoLe.le_pow_mul $h); rotate_left | with_reducible apply MonoLe.le_pow $h
  · intro hM hN
    repeat' with_reducible first
      | exact MonoLe.of_le ‹_› | exact MonoLe.of_le le_rfl | exact MonoLe.of_le_pow ‹_›
      | exact MonoLe.of_le_right ‹_› | exact MonoLe.of_le_right le_rfl | exact MonoLe.of_le_pred ‹_›
      | exact MonoLe.of_le_pred le_rfl | exact MonoLe.of_le_mul ‹_›
      | apply MonoLe.add hM hN | apply MonoLe.mul | apply MonoLe.pow | exact MonoLe.const _
  · decide
  all_goals positivity))

-- Where `Pke` is open, it takes precedence over the shared library's tactic of the same name.
attribute [scoped tactic_parser high] monomialBoundTac

end Pke
