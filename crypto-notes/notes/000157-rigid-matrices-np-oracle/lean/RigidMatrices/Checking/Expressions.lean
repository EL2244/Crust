import RigidMatrices.Checking.Basic

/-!
# Expressions, and the size of their values

Expressions can compare numbers and take pairs apart, and one can be substituted into another. Their values are short.
-/

noncomputable section

namespace RigidMatrices

open Pairing

namespace Expression

variable {F G U V : Environment → ℕ}

theorem congr (h : Expression F) (same : ∀ s, G s = F s) : Expression G := (funext same : G = F) ▸ h

theorem mod (hF : Expression F) (hG : Expression G) : Expression fun s => F s % G s :=
  (hF.sub (hG.mul (hF.div hG))).congr fun _ => Nat.mod_def _ _

theorem pow (hF : Expression F) : ∀ c : ℕ, Expression fun s => F s ^ c
  | 0 => const 1
  | c + 1 => (hF.pow c).mul hF

theorem ite_lt (hF : Expression F) (hG : Expression G) (hU : Expression U) (hV : Expression V) :
    Expression fun s => if F s < G s then U s else V s := by
  have no := (const 1).sub (hG.sub hF)
  refine ((((const 1).sub no).mul hU).add (no.mul hV)).congr fun s => ?_
  split_ifs with h
  · simp [show 1 - (G s - F s) = 0 by omega]
  · simp [show G s - F s = 0 by omega]

protected theorem pair (hF : Expression F) (hG : Expression G) : Expression fun s => pair (F s) (G s) :=
  ite_lt hF hG ((hG.mul hG).add hF) (((hF.mul hF).add hF).add hG)

protected theorem left (hF : Expression F) : Expression fun s => left (F s) :=
  have rest := hF.sub (hF.sqrt.mul hF.sqrt)
  (ite_lt rest hF.sqrt rest hF.sqrt).congr fun _ => apply_ite Prod.fst ..

protected theorem right (hF : Expression F) : Expression fun s => right (F s) :=
  have rest := hF.sub (hF.sqrt.mul hF.sqrt)
  (ite_lt rest hF.sqrt hF.sqrt (rest.sub hF.sqrt)).congr fun _ => apply_ite Prod.snd ..

theorem base : ∀ m : Slack, Expression fun s => m.base s.logOrder
  | .polylog => Expression.logOrder.add (const 2)
  | .poly => (const 2).mul order

/-- The input, the guess and the index can be replaced by expressions. -/
theorem subst (hF : Expression F) {input guess : Environment → ℕ → ℕ}
    (hinput : ∀ K, Expression K → Expression fun s => input s (K s))
    (hguess : ∀ K, Expression K → Expression fun s => guess s (K s)) (hG : Expression G) :
    Expression fun s => F ⟨s.logOrder, input s, guess s, G s⟩ := by
  induction hF with
  | const n => exact const n
  | logOrder => exact .logOrder
  | order => exact order
  | index => exact hG
  | input _ ih => exact hinput _ ih
  | guess _ ih => exact hguess _ ih
  | add _ _ ih ih' => exact ih.add ih'
  | sub _ _ ih ih' => exact ih.sub ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | div _ _ ih ih' => exact ih.div ih'
  | sqrt _ ih => exact ih.sqrt

/-- The value of an expression is not much longer than the words that it reads. -/
theorem bounded (hF : Expression F) : ∃ b, Tame b ∧
    ∀ s B, (∀ k, s.input k ≤ B) → (∀ k, s.guess k ≤ B) → s.index ≤ B → F s ≤ b s.logOrder B := by
  have order_le (ν : ℕ) : 2 ^ ν ≤ 2 ^ (ν + 2) ^ 1 := Nat.pow_le_pow_right Nat.two_pos (by simp)
  induction hF with
  | const n => exact ⟨_, .const n, fun _ _ _ _ _ => le_rfl⟩
  | logOrder => exact ⟨_, (Tame.const 2).pow 1, fun _ _ _ _ _ => Nat.lt_two_pow_self.le.trans (order_le _)⟩
  | order => exact ⟨_, (Tame.const 2).pow 1, fun _ _ _ _ _ => order_le _⟩
  | index => exact ⟨_, .input, fun _ _ _ _ h => h⟩
  | input => exact ⟨_, .input, fun _ _ h _ _ => h _⟩
  | guess => exact ⟨_, .input, fun _ _ _ h _ => h _⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro ih ih'
    exact ⟨_, ha.add hb, fun s B i g x => Nat.add_le_add (le s B i g x) (le' s B i g x)⟩
  | mul _ _ ih ih' =>
    obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro ih ih'
    exact ⟨_, ha.mul hb, fun s B i g x => Nat.mul_le_mul (le s B i g x) (le' s B i g x)⟩
  | sub _ _ ih => exact ih.imp fun _ h => ⟨h.1, fun s B i g x => (Nat.sub_le _ _).trans (h.2 s B i g x)⟩
  | div _ _ ih => exact ih.imp fun _ h => ⟨h.1, fun s B i g x => (Nat.div_le_self _ _).trans (h.2 s B i g x)⟩
  | sqrt _ ih => exact ih.imp fun _ h => ⟨h.1, fun s B i g x => (Nat.sqrt_le_self _).trans (h.2 s B i g x)⟩

end Expression

/-! ## Tame bounds -/

/-- A bound on the pair of two numbers that are at most `a` and `b`. -/
def pairBound (a b : ℕ) : ℕ := (a + b) * (a + b) + (a + b) + (a + b)

theorem pair_le_pairBound {u v a b : ℕ} (hu : u ≤ a) (hv : v ≤ b) : pair u v ≤ pairBound a b :=
  pair_le (by omega) (by omega)

protected theorem Tame.pairBound {a b : ℕ → ℕ → ℕ} (ha : Tame a) (hb : Tame b) :
    Tame fun ν B => pairBound (a ν B) (b ν B) :=
  have sum := ha.add hb
  ((sum.mul sum).add sum).add sum

/-- A tame bound multiplies the length of words by a power of `ν + 2`. -/
theorem Tame.le_pow {b : ℕ → ℕ → ℕ} (h : Tame b) : ∃ c, ∀ ν B, b ν B + 2 ≤ (B + 2) ^ (ν + 2) ^ c := by
  have product {u v ν B c d : ℕ} (hu : u ≤ (B + 2) ^ (ν + 2) ^ c) (hv : v ≤ (B + 2) ^ (ν + 2) ^ d) :
      u * v ≤ (B + 2) ^ (ν + 2) ^ (c + d + 1) := by
    refine (Nat.mul_le_mul hu hv).trans ?_
    rw [← Nat.pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : (ν + 2) ^ c ≤ (ν + 2) ^ (c + d) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (ν + 2) ^ d ≤ (ν + 2) ^ (c + d) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ, Nat.mul_add]
    omega
  have power {u ν B c : ℕ} (d : ℕ) (hu : u ≤ (B + 2) ^ (ν + 2) ^ c) :
      u ^ (ν + 2) ^ d ≤ (B + 2) ^ (ν + 2) ^ (c + d) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.pow_le_pow_left hu _
  induction h with
  | const n =>
    refine ⟨n, fun ν B => ?_⟩
    have : n < (ν + 2) ^ n := Nat.lt_pow_self (by omega)
    have : (ν + 2) ^ n < (B + 2) ^ (ν + 2) ^ n := Nat.lt_pow_self (by omega)
    beta_reduce
    omega
  | input => exact ⟨0, by simp⟩
  | add _ _ ih ih' | mul _ _ ih ih' =>
    obtain ⟨⟨c, le⟩, d, le'⟩ := And.intro ih ih'
    refine ⟨c + d + 1, fun ν B => le_trans ?_ (product (le ν B) (le' ν B))⟩
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  | @pow a d _ ih =>
    obtain ⟨c, le⟩ := ih
    refine ⟨c + d, fun ν B => le_trans ?_ (power d (le ν B))⟩
    have positive : (ν + 2) ^ d ≠ 0 := (Nat.pow_pos (by omega)).ne'
    have := Nat.pow_lt_pow_left (Nat.lt_add_one (a ν B)) positive
    have := Nat.pow_lt_pow_left (show a ν B + 1 < a ν B + 2 by omega) positive
    beta_reduce
    omega
  | comp _ _ ih ih' =>
    obtain ⟨⟨d, le⟩, c, le'⟩ := And.intro ih ih'
    exact ⟨c + d, fun ν B => (le ν _).trans (power d (le' ν B))⟩

/-! ## The ignored factors -/

theorem Slack.le_base (m : Slack) (ν : ℕ) : ν + 2 ≤ m.base ν := by
  have := @Nat.lt_two_pow_self ν
  cases m <;> simp only [Slack.base] <;> omega

theorem Slack.pow_pos (m : Slack) (ν c : ℕ) : 0 < m.base ν ^ c := Nat.pow_pos (by have := m.le_base ν; omega)

theorem Slack.mul_pow_le (m : Slack) (t ν : ℕ) {c d : ℕ} (le : c ≤ d) : t * m.base ν ^ c ≤ t * m.base ν ^ d :=
  Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by have := m.le_base ν; omega) le)

/-- A bound absorbs one more, and any ignored factor. -/
theorem AtMost.absorb {Γ : Type} [Context Γ] {m : Slack} {T n : Γ → ℕ} (h : AtMost m T n) (c : ℕ) :
    AtMost m T fun γ => (n γ + 1) * m.base (logOrder γ) ^ c := by
  obtain ⟨d, le⟩ := h
  refine ⟨d + 1 + c, fun γ => ?_⟩
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.pow_succ, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.mul_le_mul_left _ ((Nat.le_add_left 2 _).trans (m.le_base _))))
  have := Nat.mul_pos (Nat.add_one_pos (T γ)) (m.pow_pos (logOrder γ) d)
  have := le γ
  omega

end RigidMatrices
