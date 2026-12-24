import LearningDnf.Identity.Game
import LearningDnf.Identity.Tower

/-! # Choosing the tree

Let there be at most 2^(q t) lookups, and let a referee have at most 2^x blocks and overhead, with x at most the fourth
root of t. We merge 2^(q x) pointers at each of about t/x levels. The overhead is then 2^O(t), with a constant that does
not depend on q, and the number of blocks is only 2^O(q x). -/

noncomputable section
namespace LearningDnf.Identity
open Pke Filter
open Pke.Halving (Ref)

/-- The three bounds of the identity, in terms of one number u that exceeds the numbers of teams, blocks and levels. -/
private theorem bounds {u Q b μ a K z f n : ℕ} (big : 11 ≤ u) (teams : Q + 1 ≤ u) (blocks : b + 1 ≤ u) (digest : μ ≤ u ^ 5 * f)
    (extra : K * a ≤ 3 * (u * z)) (few : K ≤ z) (pos : 0 < z) (z_le_f : z ≤ f) (z_le_n : z ≤ n) (f_le : f ≤ 2 * n) :
    (Q + 1) * (2 * (μ + K * a)) ≤ u ^ 7 * f ∧ (Q + 1) * (2 * (K * (a + b + 1)) + 1) ≤ u ^ 7 * z ∧
      (Q + 1) * (3 * K + 4 + (b + 1) * f) ≤ u ^ 7 * n := by
  have le_fifth (x : ℕ) : u * x ≤ u ^ 5 * x := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) u)
  have le_mul (x : ℕ) : x ≤ u * x := Nat.le_mul_of_pos_left _ (by omega)
  have enough {c x : ℕ} (h : c ≤ 11 * (u ^ 5 * x)) : (Q + 1) * c ≤ u ^ 7 * x :=
    (Nat.mul_le_mul teams (h.trans (Nat.mul_le_mul_right _ big))).trans_eq (by ring)
  refine ⟨enough ?_, enough ?_, enough ?_⟩
  · have := (Nat.mul_le_mul_left u z_le_f).trans (le_fifth f)
    omega
  · have : K * (b + 1) ≤ u * z := (Nat.mul_le_mul few blocks).trans_eq (mul_comm ..)
    have := le_fifth z
    have := le_mul z
    rw [add_assoc, mul_add K a]
    omega
  · have : (b + 1) * f ≤ 2 * (u * n) := (Nat.mul_le_mul blocks f_le).trans_eq (by ring)
    have := le_fifth n
    have := le_mul n
    omega

theorem identities_of_referees {q : ℕ} (q_pos : 0 < q) : ∀ᶠ x : ℕ in atTop, ∀ {t k U a K z n τ : ℕ}, x ^ 4 ≤ t → t ≤ 2 ^ x →
    0 < k → 0 < U → k * U ≤ 2 ^ x → K ≤ 2 ^ (q * t) → K ≤ z → K * a ≤ z → 0 < z → z ≤ n → 2 ^ (7 * t) ≤ τ →
    (∀ f l, z ≤ f → f ≤ 2 * n → 2 ^ t * f ≤ l → l ≤ 2 ^ (5 * t) * f → Ref k l f U (2 ^ a)) → Identities K z n τ := by
  have linear : ∀ᶠ x : ℕ in atTop, q * x + 2 ≤ 2 ^ x := by growth
  filter_upwards [linear, eventually_ge_atTop (256 * (q + 8) ^ 3), eventually_ge_atTop (q + 6)] with x linear cubic big
  intro t k U a K z n τ x_small t_small k_pos U_pos kU K_le few extra z_pos z_le τ_ge referees
  have square : (q + 6) * x ≤ t :=
    (Nat.mul_le_mul_right x big).trans (((pow_two x).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans x_small)
  have qx : x ≤ q * x := Nat.le_mul_of_pos_left _ q_pos
  rw [add_mul] at square
  -- The height of the tree.
  obtain ⟨h, h_lo, h_hi⟩ : ∃ h, t ≤ x * h ∧ x * h ≤ 2 * t :=
    ⟨t / x + 1, (Nat.lt_mul_div_succ t (by omega)).le, by have := Nat.mul_div_le t x; rw [mul_add]; omega⟩
  have h_le : h ≤ t := by have := Nat.mul_le_mul_right h (show 2 ≤ x by omega); omega
  -- The numbers of blocks and of teams.
  have tree : h * (2 ^ (q * x) * k) ≤ 2 ^ (x + (q * x + x)) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (h_le.trans t_small) (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ U_pos).trans kU))
  have blocks : h * (2 ^ (q * x) * k) + 1 + 1 ≤ 2 ^ (x + (q * x + x) + 2) := by
    have := Nat.two_pow_pos (x + (q * x + x))
    rw [pow_add 2 _ 2]
    omega
  have teams : q * t + 1 + 1 ≤ 2 ^ (x + x) := by
    have := Nat.mul_le_mul (show q + 2 ≤ 2 ^ x by omega) t_small
    rw [add_mul, ← pow_add] at this
    omega
  refine ⟨(q * t + 1 + 1) * (h * (2 ^ (q * x) * k) + 1), by positivity, le_trans (two_pow_le ?_) τ_ge, fun f z_le_f f_le => ?_⟩
  · have total := (Nat.mul_le_mul teams (Nat.le_of_succ_le blocks)).trans (pow_add ..).ge
    have T_pos : 0 < (q * t + 1 + 1) * (h * (2 ^ (q * x) * k) + 1) := by positivity
    generalize (q * t + 1 + 1) * (h * (2 ^ (q * x) * k) + 1) = T at total T_pos ⊢
    have log : (T + T).log2 < x + x + (x + (q * x + x) + 2) + 2 := (Nat.log2_lt (by omega)).2 (by rw [pow_add 2 _ 2]; omega)
    calc _ ≤ 256 * ((q + 8) * x) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [add_mul]; omega) 3)
      _ = 256 * (q + 8) ^ 3 * x ^ 3 := by ring
      _ ≤ x * x ^ 3 := Nat.mul_le_mul_right _ cubic
      _ = x ^ 4 := by ring
      _ ≤ _ := by omega
  have one_level : growth k U (q * x) ≤ 2 ^ (2 * x) :=
    calc _ ≤ U * (k + k * (q * x + 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right k_pos _)
      _ = k * U * (q * x + 2) := by ring
      _ ≤ _ := (Nat.mul_le_mul kU linear).trans_eq (by rw [two_mul, pow_add])
  have digest : 2 ^ t * f * growth k U (q * x) ^ h ≤ 2 ^ (5 * t) * f := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left one_level h)).trans ?_
    rw [mul_right_comm, ← pow_mul, ← pow_add, mul_assoc 2]
    exact Nat.mul_le_mul_right _ (two_pow_le (by omega))
  obtain ⟨B, _, _, card, ⟨M⟩⟩ := merge_of_referees (K := K) (j := q * x) k_pos U_pos (by omega) h
    (Nat.le_mul_of_pos_left f (Nat.two_pow_pos t)) (K_le.trans (two_pow_le (mul_assoc q x h ▸ Nat.mul_le_mul_left q h_lo)))
    fun l lo hi => referees f l z_le_f f_le lo (hi.trans digest)
  have levels : h * (q * x) ≤ 2 ^ t := le_trans (Nat.mul_le_mul_left _
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ k_pos))) (tree.trans (two_pow_le (by omega)))
  have extras : K * (h * (2 * (q * x) + a)) ≤ 3 * (2 ^ t * z) :=
    calc _ = 2 * (h * (q * x) * K) + h * (K * a) := by ring
      _ ≤ _ := by
        have := Nat.mul_le_mul levels few
        have := Nat.mul_le_mul (h_le.trans Nat.lt_two_pow_self.le) extra
        omega
  obtain ⟨digests, summands, circuits⟩ := bounds (u := 2 ^ t) (le_trans (by decide) (two_pow_le (show 4 ≤ t by omega)))
    (teams.trans (two_pow_le (by omega))) (blocks.trans (two_pow_le (by omega)))
    (digest.trans_eq (by rw [← pow_mul, mul_comm t])) extras few z_pos z_le_f z_le f_le
  have overhead (c : ℕ) : (2 ^ t) ^ 7 * c ≤ τ * c := Nat.mul_le_mul_right _ (by rwa [← pow_mul, mul_comm t])
  rw [← card] at summands circuits ⊢
  exact identity_of_merge M (K_le.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))) (digests.trans (overhead f))
    (summands.trans (overhead z)) (circuits.trans (overhead n))

end LearningDnf.Identity
