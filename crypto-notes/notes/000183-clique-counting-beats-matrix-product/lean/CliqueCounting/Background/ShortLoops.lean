import CliqueCounting.Background.Loops

/-!
# Loops of logarithmic length

Since time is counted up to logarithmic factors, a loop over the digits of a number is free.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset

variable {Y : Type} [Stored Y] {V : Y → Type} [∀ y, Stored (V y)] {T k N : Y → ℕ}

/-- `k` is computed in time `T`, and is at most the logarithm of another such number. -/
structure Short (T k : Y → ℕ) : Prop where
  fast : Fast T k
  logarithmic : ∃ N : Y → ℕ, Fast T N ∧ ∀ y, 2 ^ k y ≤ N y

private theorem within_log (hN : Instant N) (le : ∀ y, 2 ^ k y ≤ N y) : Within (fun _ => 0) k :=
  within_log2 hN fun y => Nat.le_succ_of_le (Nat.log2_eq_log_two ▸ Nat.le_log_of_pow_le one_lt_two (le y))

namespace Short

theorem const (c : ℕ) : Short T fun _ => c := ⟨.const c, _, .const (2 ^ c), fun _ => le_rfl⟩

theorem weaken (h : Short T k) : Short (fun p : Σ y, V y => T p.1) fun p => k p.1 :=
  let ⟨_, hN, le⟩ := h.logarithmic
  ⟨h.fast.weaken, _, hN.weaken, fun _ => le _⟩

theorem of_le (h : Short T k) (hN : Fast T N) (le : ∀ y, N y ≤ k y) : Short T N :=
  ⟨hN, h.logarithmic.imp fun _ h => ⟨h.1, fun y => (Nat.pow_le_pow_right Nat.two_pos (le y)).trans (h.2 y)⟩⟩

theorem succ (h : Short T k) : Short T fun y => k y + 1 :=
  let ⟨_, hN, le⟩ := h.logarithmic
  ⟨h.fast.addNat (.const 1), _, hN.mulNat (.const 2), fun y => Nat.mul_le_mul_right 2 (le y)⟩

theorem within (h : Short (fun _ => 0) k) : Within (fun _ => 0) k := let ⟨_, hN, le⟩ := h.logarithmic; within_log hN le

/-- The counter of a short loop is short. -/
theorem counter (h : Short (fun _ => 0) k) : Short (fun _ => 0) fun p : Σ y, Fin (k y) => p.2.val :=
  let ⟨_, hN, le⟩ := h.logarithmic
  ⟨Fast.var.finVal, _, hN.weaken, fun p => (Nat.pow_le_pow_right Nat.two_pos p.2.2.le).trans (le _)⟩

theorem array (h : Short (fun _ => 0) k) (f : ∀ y, Fin (k y) → V y) (hf : Instant fun p : Σ y, Fin (k y) => f p.1 p.2) : Instant f :=
  .lam_sum (fun _ _ => 0) h.fast hf (h.within.mono (by simp))

theorem sum (h : Short (fun _ => 0) k) (f : ∀ y, Fin (k y) → ℕ) (hf : Instant fun p : Σ y, Fin (k y) => f p.1 p.2) :
    Instant fun y => ∑ i, f y i :=
  (Fast.sumNat (h.fast.mono fun _ => Nat.zero_le _) (hf.mono fun _ => Nat.zero_le _) fun _ => le_rfl).within h.within

/-- A short product of bounded integers has `O(log n)` bits. -/
theorem prod (h : Short (fun _ => 0) k) (f : ∀ y, Fin (k y) → ℤ) (hf : Instant fun p : Σ y, Fin (k y) => f p.1 p.2) (C : ℕ)
    (bound : ∀ y i, (f y i).natAbs ≤ C) : Instant fun y => ∏ i, f y i := by
  have hk := h.fast
  obtain ⟨N, hN, short⟩ := h.logarithmic
  replace hf := h.array f hf
  let factor (y : Y) (i : ℕ) : ℤ := if h : i < k y then f y ⟨i, h⟩ else 0
  have small (y : Y) (t : ℕ) : (∏ i ∈ range t, factor y i).natAbs ≤ (2 ^ t) ^ C := by
    induction t with
    | zero => simp
    | succ t ih =>
      have : (factor y t).natAbs ≤ C := by dsimp only [factor]; split_ifs; exacts [bound .., Nat.zero_le _]
      rw [prod_range_succ, Int.natAbs_mul, pow_succ, mul_pow]
      exact Nat.mul_le_mul ih (this.trans Nat.lt_two_pow_self.le)
  refine (Fast.forRange (n := k) (fun y t => ∏ i ∈ range t, factor y i) (fun y i s => s * factor y i) (fun _ _ => 0) hk (.const 1)
    (hN.small (C + 1) ?_) (by dsimp only [factor]; fast) (fun _ _ _ => prod_range_succ ..)
    (h.within.mono (by simp))).congr fun y => by simp [← Fin.prod_univ_eq_prod_range, factor]
  rintro y B two - (fits : N y ≤ B) _ ⟨t, le, rfl⟩
  have := (small y t).trans (Nat.pow_le_pow_left ((Nat.pow_le_pow_right Nat.two_pos le).trans ((short y).trans fits)) C)
  have := Nat.mul_le_mul_left (B ^ C) two
  rw [fits_scalar, toNat_int, pow_succ]
  omega

theorem pow (h : Short (fun _ => 0) k) (b : ℕ) : Instant fun y => b ^ k y :=
  (h.prod (fun _ _ => b) (.const _) b fun _ _ => le_rfl).natAbs.congr fun _ => by simp [Int.natAbs_pow]

theorem log {b : ℕ} (hb : 1 < b) (hN : Fast T N) : Short T fun y => Nat.log b (N y) := by
  have le (n : ℕ) : 2 ^ Nat.log b n ≤ n + 1 := (Nat.pow_le_pow_left hb _).trans (Nat.pow_log_le_add_one ..)
  obtain ⟨f, hf, last⟩ := Fast.while (T := fun _ : ℕ => 0) (β := fun _ => ℕ × ℕ) (start := fun n => (0, n))
    (fun n s => s.1 + Nat.log b s.2 = Nat.log b n ∧ s.1 + s.2 ≤ n) (fun _ s => b ≤ s.2) (fun _ s _ _ => (s.1 + 1, s.2 / b))
    (fun _ _ => 0) (fun _ s => Nat.log b s.2) (by fast)
    (by exact Fast.self.small_one fun n B _ _ (le : n ≤ B) s h => ⟨show s.1 ≤ B by omega, show s.2 ≤ B by omega⟩)
    (by fast) (by fast) (by simp) (within_log (by fast) le) fun n s inv live => by
      have := Nat.log_div_base b s.2
      have := Nat.log_pos hb live
      have := Nat.div_lt_self (show 0 < s.2 by omega) hb
      dsimp only
      omega
  have fast : Instant fun n : ℕ => Nat.log b n := hf.fst.congr fun n => by
    have := Nat.log_of_lt (not_le.1 (last n).2)
    have := (last n).1.1
    omega
  exact ⟨fast.comp hN fun _ => Nat.zero_le _, _, hN.addNat (.const 1), fun _ => le _⟩

end Short

end CliqueCounting
