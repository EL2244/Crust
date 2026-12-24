import BlockCiphers.SecretSBoxes.Notions

/-! A minimax lemma, by multiplicative weights. -/

open scoped Classical

noncomputable section
namespace BlockCiphers.SecretSBoxes
open Real

variable {Ψ α : Type}

theorem mx_lose {q h : ℝ} (hq : 2 ≤ q) (h0 : 0 ≤ h) (h1 : h ≤ 1) : q * exp (-(h / (q - 1))) ≤ q - h := by
  have e := add_one_le_exp (h / (q - 1))
  have p : 0 < q - 1 := by linarith
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have a := mul_le_mul_of_nonneg_left e (show 0 ≤ q - h by linarith)
  refine le_trans ?_ a
  have b : h / (q - 1) + 1 = (h + (q - 1)) / (q - 1) := by rw [add_div, div_self p.ne']
  rw [b, ← mul_div_assoc, le_div_iff₀ p]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

def mx_tot (L : List Ψ) (f : Ψ → ℕ) : ℕ := (L.map f).sum

theorem mx_le_tot {L : List Ψ} (f : Ψ → ℕ) {a : Ψ} (h : a ∈ L) : f a ≤ mx_tot L f := by
  induction L with
  | nil => exact nomatch h
  | cons b L ih =>
    simp only [mx_tot, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem mx_tot_step (L : List Ψ) (w k : Ψ → ℕ) (B : ℕ) (h : ∀ a, k a ≤ B) :
    mx_tot L (fun a => w a * (B - k a)) + mx_tot L (fun a => w a * k a) = B * mx_tot L w := by
  induction L with
  | nil => simp [mx_tot]
  | cons b L ih =>
    simp only [mx_tot, List.map_cons, List.sum_cons] at *
    have : w b * (B - k b) + w b * k b = B * w b := by rw [← Nat.mul_add, Nat.sub_add_cancel (h b), Nat.mul_comm]
    rw [Nat.mul_add]; omega

theorem mx_tot_one (L : List Ψ) : mx_tot L (fun _ => 1) = L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [mx_tot, List.map_cons, List.sum_cons, List.length_cons] at *; omega

theorem mx_rounds (L : List Ψ) (all : ∀ a, a ∈ L) (a₀ : Ψ) (k : α → Ψ → ℕ) {Q q : ℕ} (hQ : 0 < Q) (hq : 2 ≤ q) (hk : ∀ A a, k A a ≤ Q)
    (Good : α → Prop) {θ : ℝ} (θ1 : θ ≤ 1)
    (H : ∀ w : Ψ → ℕ, 0 < mx_tot L w → ∃ A, Good A ∧ θ * Q * mx_tot L w ≤ (mx_tot L (fun a => w a * k A a) : ℕ)) (m : ℕ) :
    ∃ (l : List α) (w : Ψ → ℕ), l.length = m ∧ (∀ A ∈ l, Good A) ∧
      (∀ a, ((q : ℝ) * Q) ^ m * exp (-(((mx_tot l fun A => k A a : ℕ) : ℝ) / Q / (q - 1))) ≤ w a) ∧
      ((mx_tot L w : ℕ) : ℝ) ≤ L.length * (((q : ℝ) * Q) ^ m * exp (-(m * θ / q))) := by
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  induction m with
  | zero => exact ⟨[], fun _ => 1, rfl, fun _ h => (nomatch h), fun a => by simp [mx_tot], by simp [mx_tot_one]⟩
  | succ m ih =>
    obtain ⟨l, w, len, good, low, up⟩ := ih
    have pos : (0 : ℝ) < (q * Q) ^ m := pow_pos (mul_pos q0 Q0) m
    have w₀ : 0 < w a₀ := Nat.cast_pos.1 (lt_of_lt_of_le (mul_pos pos (exp_pos _)) (low a₀))
    obtain ⟨A, hA, adv⟩ := H w (lt_of_lt_of_le w₀ (mx_le_tot w (all a₀)))
    have kB (a) : k A a ≤ q * Q := (hk A a).trans (Nat.le_mul_of_pos_left _ (by omega))
    refine ⟨A :: l, fun a => w a * (q * Q - k A a), by simp [len], fun B hB => ?_, fun a => ?_, ?_⟩
    · rcases List.mem_cons.1 hB with rfl | h
      exacts [hA, good B h]
    · have e : (mx_tot (A :: l) fun B => k B a) = mx_tot l (fun B => k B a) + k A a := by
        simp only [mx_tot, List.map_cons, List.sum_cons]; omega
      have kq : (k A a : ℝ) / Q ≤ 1 := by rw [div_le_one Q0]; exact_mod_cast hk A a
      have ls := mul_le_mul_of_nonneg_left (mx_lose q2 (div_nonneg (Nat.cast_nonneg _) Q0.le) kq) Q0.le
      have ls' : (Q : ℝ) * (q - k A a / Q) = q * Q - k A a := by rw [mul_sub, mul_div_cancel₀ _ Q0.ne']; ring
      rw [ls'] at ls
      have := mul_le_mul (low a) ls (mul_pos Q0 (mul_pos q0 (exp_pos _))).le (Nat.cast_nonneg _)
      rw [e, Nat.cast_mul, Nat.cast_sub (kB a), Nat.cast_add, add_div, add_div, neg_add, exp_add, pow_succ]
      push_cast
      refine le_trans (le_of_eq ?_) this
      ring
    · have st : ((mx_tot L (fun a => w a * (q * Q - k A a)) : ℕ) : ℝ) + (mx_tot L (fun a => w a * k A a) : ℕ) = q * Q * (mx_tot L w : ℕ) := by
        exact_mod_cast mx_tot_step L w (k A) (q * Q) kB
      have h := add_one_le_exp (-(θ / q))
      have h2 : q - θ ≤ q * exp (-(θ / q)) := by
        have := mul_le_mul_of_nonneg_left h q0.le
        rw [mul_add, mul_neg, mul_div_cancel₀ _ q0.ne'] at this
        linarith
      have h3 := mul_le_mul up (mul_le_mul_of_nonneg_left h2 Q0.le) (mul_nonneg Q0.le (by linarith)) ((Nat.cast_nonneg _).trans up)
      rw [show ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ by push_cast; ring, add_div, neg_add, exp_add, pow_succ]
      refine le_trans ?_ (h3.trans (le_of_eq (by ring)))
      linarith

theorem mx_minimax (L : List Ψ) (all : ∀ a, a ∈ L) (a₀ : Ψ) {N : ℕ} (hN : L.length ≤ 2 ^ N) (k : α → Ψ → ℕ) {Q s : ℕ} (hQ : 0 < Q)
    (hs : 0 < s) (hk : ∀ A a, k A a ≤ Q) (Good : α → Prop)
    (H : ∀ w : Ψ → ℕ, 0 < mx_tot L w → ∃ A, Good A ∧ (s + 1) * Q * mx_tot L w ≤ 2 * s * mx_tot L (fun a => w a * k A a)) :
    ∃ l : List α, l.length = 64 * s ^ 2 * (N + 1) ∧ (∀ A ∈ l, Good A) ∧
      ∀ a, (2 * s + 1) * Q * l.length ≤ 4 * s * mx_tot l fun A => k A a := by
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have s0 : (0 : ℝ) < s := by linarith
  have θ1 : ((s : ℝ) + 1) / (2 * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨l, w, len, good, low, up⟩ := mx_rounds L all a₀ k (q := 8 * s) hQ (by omega) hk Good θ1 (fun w hw => by
    obtain ⟨A, hA, h⟩ := H w hw
    refine ⟨A, hA, ?_⟩
    have h' : ((s : ℝ) + 1) * Q * (mx_tot L w : ℕ) ≤ 2 * s * (mx_tot L (fun a => w a * k A a) : ℕ) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith) (64 * s ^ 2 * (N + 1))
  refine ⟨l, len, good, fun a => ?_⟩
  have h1 := ((low a).trans (Nat.cast_le.2 (mx_le_tot w (all a)))).trans up
  have card : (L.length : ℝ) ≤ exp N := by
    have : exp (N : ℝ) = exp 1 ^ N := by rw [← exp_nat_mul, mul_one]
    rw [this]
    refine le_trans (by exact_mod_cast hN : (L.length : ℝ) ≤ 2 ^ N) ?_
    exact pow_le_pow_left₀ (by norm_num) (by have := add_one_le_exp 1; linarith) _
  have q : (0 : ℝ) < (((8 * s : ℕ) : ℝ) * Q) ^ (64 * s ^ 2 * (N + 1)) := pow_pos (mul_pos (by push_cast; linarith) Q0) _
  have h2 := h1.trans (mul_le_mul_of_nonneg_right card (mul_pos q (exp_pos _)).le)
  rw [mul_left_comm, ← exp_add] at h2
  have h3 := exp_le_exp.1 (le_of_mul_le_mul_left h2 q)
  rw [len]
  generalize (mx_tot l fun A => k A a) = T at h3 ⊢
  have e : ((64 * s ^ 2 * (N + 1) : ℕ) : ℝ) * ((s + 1) / (2 * s)) / ((8 * s : ℕ) : ℝ) = 4 * (s + 1) * (N + 1) := by
    push_cast; field_simp; ring
  rw [e] at h3
  have h4 : 4 * ((s : ℝ) + 1) * (N + 1) - N ≤ T / Q / (((8 * s : ℕ) : ℝ) - 1) := by linarith
  rw [le_div_iff₀ (by push_cast; linarith), le_div_iff₀ Q0] at h4
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have key : (2 * (s : ℝ) + 1) * (16 * s * (N + 1)) ≤ (4 * (s + 1) * (N + 1) - N) * (8 * s - 1) := by
    nlinarith [mul_nonneg N0 (sub_nonneg.2 s1), s1, N0]
  have : (2 * (s : ℝ) + 1) * Q * (64 * s ^ 2 * (N + 1)) ≤ 4 * s * T := by
    have a := mul_le_mul_of_nonneg_right key Q0.le
    push_cast at h4
    have b := mul_le_mul_of_nonneg_left (a.trans h4) (show (0 : ℝ) ≤ 4 * s by linarith)
    refine le_trans (le_of_eq ?_) b
    ring
  exact_mod_cast this

end BlockCiphers.SecretSBoxes
