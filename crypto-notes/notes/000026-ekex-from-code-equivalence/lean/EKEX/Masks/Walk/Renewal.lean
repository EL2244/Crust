import Shared.Probability.Events

/-! # A chain that falls to one state forgets where it started

The states of a Markov chain have levels. A step raises the level by at most one, and with probability 36/37 it lowers a
positive level. All states of level 0 look alike. Then the chain comes down in little more steps than its level. A few hundred
more steps, each taken with probability one half to break any period, make two copies of it meet. -/

noncomputable section
namespace EKEX.Masks
variable {α : Type} {K : α → Law α} {ok : α → Prop} {level : α → ℕ} {F : α → ℝ} {a b : α}

structure Falls (K : α → Law α) (ok : α → Prop) (level : α → ℕ) : Prop where
  stays : ∀ a, ok a → ∀ b ∈ (K a).support, ok b ∧ level b ≤ level a + 1
  falls : ∀ a, ok a → level a ≠ 0 → ((K a).pr fun b => level a ≤ level b) ≤ 1 / 37

def next (K : α → Law α) (F : α → ℝ) (a : α) : ℝ := (K a).ex F

def lazily (K : α → Law α) (F : α → ℝ) (a : α) : ℝ := (F a + next K F a) / 2

/-- A bound on the mean of a monotone function of the level after one step from the level `e`. -/
def after (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 1
  | e + 1 => 36 / 37 * g e + g (e + 2) / 37

theorem Falls.ex_le (chain : Falls K ok level) (fine : ok a) {g : ℕ → ℝ} (mono : Monotone g) :
    ((K a).ex fun b => g (level b)) ≤ after g (level a) := by
  classical
  have stays := chain.stays a fine
  have falls := chain.falls a fine
  cases e : level a with
  | zero => exact Law.ex_le_const_support _ fun b m => mono (by have := (stays b m).2; omega)
  | succ k =>
    refine (Law.ex_mono_support _ (ψ := fun b => if level a ≤ level b then g (k + 2) else g k) fun b m => ?_).trans ?_
    · have := (stays b m).2
      split_ifs <;> exact mono (by omega)
    · rw [Law.ex_ite, after]
      nlinarith only [falls (by omega), mono (show k ≤ k + 2 by omega)]

theorem Falls.drift (chain : Falls K ok level) (fine : ok a) : next K (fun b => 2 ^ level b) a ≤ 0.541 * 2 ^ level a + 1.5 := by
  refine (chain.ex_le fine (g := fun e => 2 ^ e) fun _ _ le => pow_le_pow_right₀ one_le_two le).trans ?_
  cases level a with
  | zero => norm_num [after]
  | succ k => simp only [after, pow_succ]; linarith [pow_pos (two_pos (α := ℝ)) k]

/-- How far two states are from having met. -/
def apart (e f : ℕ) : ℝ := if e = 0 ∧ f = 0 then 0 else 2 ^ e + 2 ^ f

theorem apart_comm (e f : ℕ) : apart e f = apart f e := by simp only [apart, and_comm, add_comm]

theorem apart_mono (e : ℕ) : Monotone (apart e) := fun f f' le => by
  unfold apart
  split_ifs
  · exact le_rfl
  · positivity
  · omega
  · linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) le]

theorem apart_contracts {e f : ℕ} (ne : f ≠ 0) : after (apart e) f + after (apart f) e ≤ 1.84 * apart e f := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have le (e f : ℕ) : apart e f ≤ 2 ^ e + 2 ^ f := by unfold apart; split_ifs; exacts [by positivity, le_rfl]
  have value : apart e (f + 1) = 2 ^ e + 2 ^ (f + 1) := by simp [apart]
  rw [Nat.succ_eq_add_one, value]
  rcases e with _ | e
  · rcases f with _ | f
    · norm_num [after, apart]
    · have h1 := le 0 (f + 1); have h2 := le 0 (f + 1 + 2); have h3 := le (f + 1 + 1) 1
      simp only [after, pow_succ, pow_zero] at h1 h2 h3 ⊢
      linarith [one_le_pow₀ (n := f) (one_le_two (α := ℝ))]
  · have h1 := le (e + 1) f; have h2 := le (e + 1) (f + 2); have h3 := le (f + 1) e; have h4 := le (f + 1) (e + 2)
    simp only [after, pow_succ] at h1 h2 h3 h4 ⊢
    linarith [pow_pos (two_pos (α := ℝ)) e, pow_pos (two_pos (α := ℝ)) f]

/-- Two lazy copies meet: at each step, a coin decides which of the two moves. -/
theorem Falls.meet (chain : Falls K ok level) (range : ∀ a b, F a - F b ≤ 1)
    (alike : ∀ s a b, ok a → ok b → level a = 0 → level b = 0 → (lazily K)^[s] F a = (lazily K)^[s] F b) (s : ℕ)
    (ha : ok a) (hb : ok b) : (lazily K)^[s] F a - (lazily K)^[s] F b ≤ 0.92 ^ s * apart (level a) (level b) := by
  induction s generalizing a b with
  | zero =>
    rw [apart]
    split_ifs with met
    · rw [alike 0 a b ha hb met.1 met.2]; simp
    · simp only [Function.iterate_zero, id, pow_zero]
      linarith [range a b, one_le_pow₀ (n := level a) (one_le_two (α := ℝ)), pow_pos (two_pos (α := ℝ)) (level b)]
  | succ s ih =>
    by_cases met : level a = 0 ∧ level b = 0
    · rw [alike _ a b ha hb met.1 met.2]; simp [apart, met]
    have moves {a b} (ha : ok a) (hb : ok b) {G : α → ℝ} (le : ∀ c, ok c → G c ≤ 0.92 ^ s * apart (level a) (level c)) :
        (K b).ex G ≤ 0.92 ^ s * after (apart (level a)) (level b) :=
      ((Law.ex_mono_support _ fun c m => le c (chain.stays b hb c m).1).trans_eq (Law.ex_const_mul _ _ _)).trans
        (mul_le_mul_of_nonneg_left (chain.ex_le hb (apart_mono _)) (by positivity))
    have right := moves ha hb fun c hc => ih ha hc
    have left := moves hb ha fun c hc => apart_comm _ _ ▸ ih hc hb
    have contracts : after (apart (level a)) (level b) + after (apart (level b)) (level a) ≤ 1.84 * apart (level a) (level b) := by
      rcases not_and_or.1 met with ne | ne
      · rw [add_comm, apart_comm (level a)]; exact apart_contracts ne
      · exact apart_contracts ne
    rw [Law.ex_sub, Law.ex_const] at left right
    rw [Function.iterate_succ_apply', lazily, lazily, next, next, pow_succ]
    linarith [mul_le_mul_of_nonneg_left contracts (show (0 : ℝ) ≤ 0.92 ^ s by positivity)]

/-- If `F` is near `m` on low levels, then after the chain comes down `(next K)^[t] F` is near `m` from any level: the part that grows with the level decays like `0.541 ^ t`. -/
theorem Falls.descend (chain : Falls K ok level) {m c : ℝ} (c0 : 0 ≤ c) (near : ∀ a, ok a → |F a - m| ≤ c * (2 ^ level a + 4)) (t : ℕ)
    (ha : ok a) : |(next K)^[t] F a - m| ≤ c * (0.541 ^ t * (2 ^ level a - 4) + 8) := by
  induction t generalizing a with
  | zero => exact (near a ha).trans_eq (by ring)
  | succ t ih =>
    rw [Function.iterate_succ_apply', next, ← (K a).ex_const m, ← Law.ex_sub]
    refine (Law.abs_ex_le _ _).trans ((Law.ex_mono_support _ fun b mem => ih (chain.stays a ha b mem).1).trans ?_)
    simp only [Law.ex_const_mul, Law.ex_add, Law.ex_sub, Law.ex_const, pow_succ]
    have drift := chain.drift ha
    rw [next] at drift
    exact mul_le_mul_of_nonneg_left (by nlinarith only [drift, show (0 : ℝ) ≤ 0.541 ^ t by positivity]) c0

/-- **Mixing**, towards any stationary distribution `μ`. -/
theorem Falls.mixes (chain : Falls K ok level) (range : ∀ a b, F a - F b ≤ 1)
    (alike : ∀ s a b, ok a → ok b → level a = 0 → level b = 0 → (lazily K)^[s] F a = (lazily K)^[s] F b)
    {μ : Law α} (on : ∀ a ∈ μ.support, ok a) (stationary : μ.bind K = μ) {k : ℕ} (s : ℕ) (ha : ok a) (low : level a ≤ 7 * k) :
    |(next K)^[8 * k] ((lazily K)^[s] F) a - μ.ex F| ≤ 0.92 ^ s * 9 := by
  have kept (G : α → ℝ) : μ.ex (next K G) = μ.ex G := congrArg (·.ex G) stationary
  have mean : (μ.ex fun b => 2 ^ level b) ≤ 4 := by
    have := μ.ex_mono_support fun a m => chain.drift (on a m)
    rw [kept, Law.ex_add, Law.ex_const_mul, Law.ex_const] at this
    linarith
  have same : μ.ex ((lazily K)^[s] F) = μ.ex F := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (μ.ex_div_const _ 2).trans (by rw [Law.ex_add, kept, ih]; ring)
  refine (chain.descend (c := 0.92 ^ s) (by positivity) (fun a ha => ?_) _ ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [← same, ← μ.ex_const ((lazily K)^[s] F a), ← Law.ex_sub]
    refine (Law.abs_ex_le _ _).trans ((μ.ex_mono_support (ψ := fun b => 0.92 ^ s * (2 ^ level a + 2 ^ level b)) fun b m => ?_).trans ?_)
    · refine (abs_sub_le_iff.2 ⟨chain.meet range alike s ha (on b m), apart_comm _ _ ▸ chain.meet range alike s (on b m) ha⟩).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      unfold apart; split_ifs; exacts [by positivity, le_rfl]
    · rw [Law.ex_const_mul, Law.ex_add, Law.ex_const]; gcongr
  · have down : (0.541 : ℝ) ^ (8 * k) * 2 ^ level a ≤ 1 :=
      calc _ ≤ (0.541 : ℝ) ^ (8 * k) * 2 ^ (7 * k) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two low) (by positivity)
        _ = (0.541 ^ 8 * 2 ^ 7) ^ k := by rw [pow_mul, pow_mul, mul_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith [show (0 : ℝ) ≤ 0.541 ^ (8 * k) by positivity]

end EKEX.Masks
