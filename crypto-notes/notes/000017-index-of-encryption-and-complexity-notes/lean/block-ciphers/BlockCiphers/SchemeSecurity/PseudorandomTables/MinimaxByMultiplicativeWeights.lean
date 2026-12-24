import BlockCiphers.SchemeSecurity.PseudorandomTables.AvoidingCircuits
import Foundations.Circuit.Simulation

/-! If no small circuit rejects every member of a set G while accepting a fraction 1/(4S) of all strings, then some
multiset of members of G is pseudorandom for size S and advantage 1/S (`minimaxStatement`). Otherwise multiplicative
weights yield a list of distinguishers, and a threshold on their votes is such a circuit. -/

noncomputable section
namespace Pke.Natural
open Pke.Keys Finset Real
open Classical

def ind (b : F2) : ℝ := if b = 1 then 1 else 0
theorem ind_nonneg (b : F2) : 0 ≤ ind b := by unfold ind; split <;> norm_num
theorem ind_le (b : F2) : ind b ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_not (b : F2) : ind (b + 1) = 1 - ind b := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · simp [ind]
  · have : ¬((1 : F2) + 1 = 1) := by decide
    simp [ind, this]

variable {Y : Type} [Fintype Y]

def acc (C : (Y → F2) → F2) : ℝ := (unif (Y → F2)).ex fun T => ind (C T)

theorem mwStep {G : Set (Y → F2)} {S : ℕ}
    (H : ¬∃ (K : Type) (_ : Finite K) (_ : Nonempty K) (F : K → Y → F2), (∀ k, F k ∈ G) ∧ Pseudorandom S (1 / S) F)
    (w : (Y → F2) → ℕ) (supp : ∀ T, w T ≠ 0 → T ∈ G) (pos : ∃ T, 0 < w T) :
    ∃ C : (Y → F2) → F2, HasCirc C (S + 1) ∧ (acc C + 1 / S) * ∑ T, (w T : ℝ) ≤ ∑ T, (w T : ℝ) * ind (C T) := by
  obtain ⟨T₀, h₀⟩ := pos
  have ne : Nonempty (Σ T, Fin (w T)) := ⟨⟨T₀, ⟨0, h₀⟩⟩⟩
  have W : (0 : ℝ) < ∑ T, (w T : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.2 h₀) (single_le_sum (f := fun T => (w T : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ T₀))
  have mean (C : (Y → F2) → F2) : ((law fun k : Σ T, Fin (w T) => k.1).pr fun a => C a = 1) * ∑ T, (w T : ℝ) =
      ∑ T, (w T : ℝ) * ind (C T) := by
    rw [Law.pr_eq, ex_law, Finset.expect_eq_sum_div_card, Fintype.sum_sigma, card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    rw [div_mul_cancel₀ _ W.ne']
    refine sum_congr rfl fun T _ => ?_
    change ∑ _k : Fin (w T), ind (C T) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have np : ¬Pseudorandom S (1 / S) fun k : Σ T, Fin (w T) => k.1 := fun h =>
    H ⟨_, inferInstance, ne, _, fun k => supp _ (by have := k.2.2; omega), h⟩
  unfold Pseudorandom Indist at np
  obtain ⟨C, np⟩ := not_forall.1 np
  obtain ⟨hC, big⟩ := Classical.not_imp.1 np
  have big := not_le.1 big
  have u : ((unif (Y → F2)).pr fun a => C a = 1) = acc C := by rw [Law.pr_eq]; rfl
  rw [u] at big
  rcases lt_abs.1 big with h | h
  · refine ⟨C, hC.mono S.le_succ, ?_⟩
    rw [← mean]
    exact mul_le_mul_of_nonneg_right (by linarith) W.le
  · refine ⟨fun T => C T + 1, (hC.op (· + ·) (IsProj.const (1 : F2)).hasCirc (t := 0)), ?_⟩
    have a : acc (fun T => C T + 1) = 1 - acc C := by
      unfold acc
      simp only [ind_not]
      rw [Law.ex_sub, Law.ex_const]
    have b : ∑ T, (w T : ℝ) * ind (C T + 1) = ∑ T, (w T : ℝ) - ∑ T, (w T : ℝ) * ind (C T) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by rw [ind_not]; ring
    rw [a, b, ← mean]
    have := mul_le_mul_of_nonneg_right (show 1 - acc C + 1 / S ≤ 1 - ((law fun k : Σ T, Fin (w T) => k.1).pr fun a => C a = 1) by linarith) W.le
    linarith

theorem lose {q : ℝ} (hq : 2 ≤ q) (b : F2) : q * exp (-(ind b / (q - 1))) ≤ q - ind b := by
  unfold ind
  split
  · have h := add_one_le_exp (1 / (q - 1))
    have p : 0 < q - 1 := by linarith
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have := mul_le_mul_of_nonneg_left h p.le
    rw [mul_add, mul_one_div_cancel p.ne'] at this
    linarith
  · simp

theorem rounds {G : Set (Y → F2)} {S : ℕ} (hS : 0 < S)
    (H : ¬∃ (K : Type) (_ : Finite K) (_ : Nonempty K) (F : K → Y → F2), (∀ k, F k ∈ G) ∧ Pseudorandom S (1 / S) F)
    (ne : ∃ T, T ∈ G) (m : ℕ) :
    ∃ (C : ℕ → (Y → F2) → F2) (w : (Y → F2) → ℕ), (∀ i, HasCirc (C i) (S + 1)) ∧ (∀ T, w T ≠ 0 → T ∈ G) ∧
      (∑ i ∈ range m, acc (C i) + m / S ≤ m) ∧
      (∀ T ∈ G, (4 * S : ℝ) ^ m * exp (-((∑ i ∈ range m, ind (C i T)) / (4 * S - 1))) ≤ w T) ∧
      ∑ T, (w T : ℝ) ≤ Fintype.card (Y → F2) * ((4 * S : ℝ) ^ m * exp (-((∑ i ∈ range m, acc (C i) + m / S) / (4 * S)))) := by
  have one : (1 : ℝ) ≤ S := by exact_mod_cast hS
  induction m with
  | zero =>
    refine ⟨fun _ _ => 0, fun T => if T ∈ G then 1 else 0, fun _ => (IsProj.const (0 : F2)).hasCirc,
      fun T h => by by_contra g; simp [g] at h, by simp, fun T h => by simp [h], ?_⟩
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_div, add_zero, neg_zero, exp_zero, pow_zero, mul_one]
    calc _ ≤ ∑ _T : Y → F2, (1 : ℝ) := sum_le_sum fun T _ => by split <;> simp
      _ = _ := by simp
  | succ m ih =>
    obtain ⟨C, w, circ, supp, le, low, up⟩ := ih
    have qpos : (0 : ℝ) < 4 * S := by linarith
    obtain ⟨T₀, h₀⟩ := ne
    have w₀ : 0 < w T₀ := Nat.cast_pos.1 (lt_of_lt_of_le (mul_pos (pow_pos qpos m) (exp_pos _)) (low T₀ h₀))
    obtain ⟨D, hD, adv⟩ := mwStep H w supp ⟨T₀, w₀⟩
    have W : (0 : ℝ) < ∑ T, (w T : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.2 w₀) (single_le_sum (f := fun T => (w T : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ T₀))
    have old {f : ((Y → F2) → F2) → ℝ} : ∑ i ∈ range (m + 1), f (if i = m then D else C i) = ∑ i ∈ range m, f (C i) + f D := by
      rw [sum_range_succ, ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.1 hi).ne]
    have cast (T) : ((w T * (4 * S - if D T = 1 then 1 else 0) : ℕ) : ℝ) = w T * (4 * S - ind (D T)) := by
      unfold ind
      split
      · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
      · push_cast; simp
    have cap : acc D + 1 / S ≤ 1 := by
      refine le_of_mul_le_mul_right (adv.trans ?_) W
      rw [one_mul]
      exact sum_le_sum fun T _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (ind_le _)
    have e : ((m + 1 : ℕ) : ℝ) / S = m / S + 1 / S := by push_cast; rw [add_div]
    refine ⟨fun i => if i = m then D else C i, fun T => w T * (4 * S - if D T = 1 then 1 else 0),
      fun i => by dsimp only; split; exacts [hD, circ i], fun T h => supp T (left_ne_zero_of_mul h), ?_, fun T hT => ?_, ?_⟩
    · rw [old (f := acc), e]; push_cast; linarith
    · rw [old (f := fun C => ind (C T)), cast, add_div, neg_add, exp_add, pow_succ]
      have := mul_le_mul (low T hT) (lose (q := 4 * S) (by linarith) (D T)) (mul_pos qpos (exp_pos _)).le (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) this
      ring
    · rw [old (f := acc), e]
      simp only [cast, mul_sub, sum_sub_distrib, ← sum_mul]
      have h := add_one_le_exp (-((acc D + 1 / S) / (4 * S)))
      have h2 : 4 * S - (acc D + 1 / S) ≤ 4 * S * exp (-((acc D + 1 / S) / (4 * S))) := by
        have := mul_le_mul_of_nonneg_left h qpos.le
        rw [mul_add, mul_neg, mul_div_cancel₀ _ qpos.ne'] at this
        linarith
      have h3 := mul_le_mul up h2 (by linarith) (W.le.trans up)
      rw [show ∑ i ∈ range m, acc (C i) + acc D + ((m : ℝ) / S + 1 / S) =
        (∑ i ∈ range m, acc (C i) + m / S) + (acc D + 1 / S) by ring, add_div, neg_add, exp_add, pow_succ]
      refine le_trans ?_ (h3.trans (le_of_eq (by ring)))
      rw [mul_sub, mul_comm _ (acc D + 1 / S)]
      linarith

theorem count_eq (C : ℕ → (Y → F2) → F2) (m : ℕ) (T : Y → F2) :
    ((#((range m).filter fun i => C i T = 1) : ℕ) : ℝ) = ∑ i ∈ range m, ind (C i T) := by
  rw [← sum_boole]; rfl

theorem margin {a P m N s : ℝ} (hs : 1 ≤ s) (hN : 0 ≤ N) (hm : m = 16 * s ^ 2 * (N + 1)) (le : P + m / s ≤ m)
    (h : (P + m / s) / (4 * s) - N ≤ a / (4 * s - 1)) : P + m / (2 * s) ≤ a := by
  have s0 : 0 < s := by linarith
  have d : m / s = 16 * s * (N + 1) := by rw [hm, div_eq_iff s0.ne']; ring
  have d2 : m / (2 * s) = 8 * s * (N + 1) := by rw [hm, div_eq_iff (by linarith)]; ring
  rw [le_div_iff₀ (by linarith)] at h
  obtain ⟨X, hX⟩ : ∃ X, X = (P + m / s) / (4 * s) := ⟨_, rfl⟩
  have e : X * (4 * s) = P + m / s := by rw [hX, div_mul_cancel₀ _ (by linarith)]
  have x : X ≤ 4 * s * (N + 1) := by
    rw [hX, div_le_iff₀ (by linarith)]
    refine le.trans (le_of_eq ?_); rw [hm]; ring
  rw [← hX] at h
  have h' : (X - N) * (4 * s - 1) = X * (4 * s) - X - 4 * s * N + N := by ring
  rw [h', e, d] at h
  rw [d2]
  have : 4 * s * (N + 1) = 4 * s * N + 4 * s := by ring
  have t1 : 8 * s * (N + 1) = 2 * (4 * s * (N + 1)) := by ring
  have t2 : 16 * s * (N + 1) = 4 * (4 * s * (N + 1)) := by ring
  linarith

theorem size_le (S N θ : ℕ) (hS : 0 < S) (h : θ ≤ 16 * S ^ 2 * (N + 1)) :
    16 * S ^ 2 * (N + 1) * (S + 1 + 3 * (θ + 1)) + 0 + 1 ≤ (S + N + 2) ^ 16 := by
  obtain ⟨B, hB⟩ : ∃ B, B = S + N + 2 := ⟨_, rfl⟩
  rw [← hB]
  have b : 3 ≤ B := by omega
  have p (k : ℕ) : 3 ^ k ≤ B ^ k := Nat.pow_le_pow_left b k
  have m : 16 * S ^ 2 * (N + 1) ≤ B ^ 6 :=
    calc _ ≤ B ^ 3 * B ^ 2 * B := Nat.mul_le_mul (Nat.mul_le_mul (le_trans (by decide) (p 3)) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
      _ = _ := by ring
  have b6 : B ≤ B ^ 6 := Nat.le_self_pow (by decide) B
  have m2 : S + 1 + 3 * (θ + 1) ≤ 9 * B ^ 6 := by omega
  have := Nat.mul_le_mul m m2
  have e : B ^ 16 = B ^ 6 * (B ^ 4 * B ^ 6) := by ring
  have f : B ^ 6 * (10 * B ^ 6) ≤ B ^ 6 * (B ^ 4 * B ^ 6) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_trans (by decide) (p 4)))
  have g : 1 ≤ B ^ 6 * B ^ 6 := Nat.mul_pos (by omega) (by omega)
  have k : B ^ 6 * (10 * B ^ 6) = B ^ 6 * (9 * B ^ 6) + B ^ 6 * B ^ 6 := by ring
  omega

theorem minimaxStatement : MinimaxStatement := by
  refine ⟨16, fun {Y} _ G S hS none => by_contra fun H => none ?_⟩
  have one : (1 : ℝ) ≤ S := by exact_mod_cast hS
  by_cases ne : ∃ T, T ∈ G
  swap
  · refine ⟨fun _ => 1, (IsProj.const (1 : F2)).hasCirc, ?_, fun T h => absurd ⟨T, h⟩ ne⟩
    rw [Law.pr_eq]
    simp only [ite_true, Law.ex_const]
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = 16 * S ^ 2 * (Fintype.card Y + 1) := ⟨_, rfl⟩
  have mpos : (0 : ℝ) < m := Nat.cast_pos.2 (hm ▸ by positivity)
  obtain ⟨C, w, circ, -, le, low, up⟩ := rounds hS H ne m
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i ∈ range m, acc (C i) := ⟨_, rfl⟩
  rw [← hP] at le up
  have P0 : 0 ≤ P := hP ▸ sum_nonneg fun i _ => Law.ex_nonneg _ _ fun _ => ind_nonneg _
  have half : (m : ℝ) / (2 * S) ≤ m / S := div_le_div_of_nonneg_left mpos.le (by linarith) (by linarith)
  have dpos : (0 : ℝ) < m / (2 * S) := div_pos mpos (by linarith)
  have many (T) (hT : T ∈ G) : P + m / (2 * S) ≤ ∑ i ∈ range m, ind (C i T) := by
    refine margin (N := Fintype.card Y) one (Nat.cast_nonneg _) (by rw [hm]; push_cast; ring) le ?_
    have h1 := ((low T hT).trans (single_le_sum (f := fun T => (w T : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ T))).trans up
    have card : (Fintype.card (Y → F2) : ℝ) ≤ exp (Fintype.card Y) := by
      have : exp (Fintype.card Y : ℝ) = exp 1 ^ Fintype.card Y := by rw [← exp_nat_mul, mul_one]
      rw [this, Fintype.card_fun, ZMod.card, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by have := add_one_le_exp 1; push_cast; linarith) _
    have q : (0 : ℝ) < (4 * S : ℝ) ^ m := pow_pos (by linarith) m
    have h2 := h1.trans (mul_le_mul_of_nonneg_right card (mul_pos q (exp_pos _)).le)
    rw [mul_left_comm, ← exp_add] at h2
    have := exp_le_exp.1 (le_of_mul_le_mul_left h2 q)
    linarith
  have θle : ⌈P + m / (2 * S)⌉₊ ≤ m := Nat.ceil_le.2 (by linarith)
  have cnt := ((IsProj.apply (Fin.last ⌈P + (m : ℝ) / (2 * S)⌉₊)).comp_circ
    (HasCirc.le_count (range m) (b := C) (fun i _ => circ i) ⌈P + (m : ℝ) / (2 * S)⌉₊)).op (· + ·)
      (IsProj.const (1 : F2)).hasCirc (t := 0)
  refine ⟨_, cnt.mono ?_, ?_, fun T hT => ?_⟩
  · rw [card_range]
    exact hm ▸ size_le S _ _ hS (hm ▸ θle)
  · have mk := (unif (Y → F2)).pr_ge_le (φ := fun T => ∑ i ∈ range m, ind (C i T))
      (fun T => sum_nonneg fun _ _ => ind_nonneg _) (c := P + m / (2 * S)) (by linarith)
    rw [Law.ex_sum] at mk
    change _ ≤ (∑ i ∈ range m, acc (C i)) / _ at mk
    rw [← hP] at mk
    have frac : P / (P + m / (2 * S)) ≤ 1 - 1 / (4 * S) := by
      rw [div_le_iff₀ (by linarith)]
      have a : (P + m / (2 * S)) * (1 / (4 * S)) ≤ m * (1 / (4 * S)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have b : (m : ℝ) * (1 / (4 * S)) ≤ m / (2 * S) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left mpos.le (by linarith) (by linarith)
      rw [sub_mul, one_mul, mul_comm (1 / (4 * S : ℝ))]
      linarith
    refine le_trans ?_ ((unif (Y → F2)).pr_mono (E := fun T => ¬(P + m / (2 * S) ≤ ∑ i ∈ range m, ind (C i T)))
      fun T hT => ?_)
    · rw [Law.pr_not]; linarith
    · rw [← count_eq, ← Nat.ceil_le] at hT
      simp only [Fin.val_last]
      rw [ite_eq_right hT, zero_add]
  · have := many T hT
    rw [← count_eq, ← Nat.ceil_le] at this
    simp only [Fin.val_last]
    rw [ite_eq_left this]
    rfl

end Pke.Natural
