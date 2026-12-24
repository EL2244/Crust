import Vrf.Lattice.Statement
/-! # The bounds at stated work, and the page's figures -/
noncomputable section
namespace Vrf.Lattice.Witness
open Vrf.Core Claims.Step6

/-- Theorem 1 gives 2^-28, 2^-32 and 2^-36 at the works 2^100, 2^160 and 2^220, which quantum and classical attackers with a million
claims stay within. It is void from the work 2^T on. -/
def UniqueAt : Prop := (∀ W : ℝ, (W ≤ 2 ^ 100 → W / 2 ^ cat1.T ≤ 1 / 2 ^ 28 ∧ W / 2 ^ tight.T ≤ 1 / 2 ^ 28) ∧
    (W ≤ 2 ^ 160 → W / 2 ^ cat3.T ≤ 1 / 2 ^ 32) ∧ (W ≤ 2 ^ 220 → W / 2 ^ cat5.T ≤ 1 / 2 ^ 36)) ∧
  work (2 ^ 56) (2 ^ 40) (2 ^ 90 + 2 * 2 ^ 20) ≤ 2 ^ 100 ∧ work 0 0 (2 ^ 99 + 2 * 2 ^ 20) ≤ 2 ^ 100 ∧
  work (2 ^ 86) (2 ^ 40) 0 / 2 ^ cat1.T = 1
/-- The root is dropped for classical attackers alone, and the last term does not grow with the work. -/
def RestForms : Prop := ∀ root last d h N : ℕ, rest root last 0 d h N = h / 2 ^ root + (N + 1) / 2 ^ last ∧
  ∀ q, q ≠ 0 → rest root last q d h N = (√h + 2 * √(q * d)) / √(2 ^ root) + (N + 1) / 2 ^ last
/-- A bound on the terms beside the lattice problems, after at most 2^64 requests and at work at most 2^w, with `q` quantum queries. -/
def RestLe (root last w : ℕ) (P : ℕ → Prop) (ε : ℝ) : Prop :=
  ∀ q d c N : ℕ, P q → N ≤ 2 ^ 64 → work q d c ≤ 2 ^ w → rest root last q d c N ≤ ε
/-- **Theorem 4 after 2^64 requests.** At work 2^70 the root is 2^-32.5 and the last term 2^-35, or 2^-26 at the smaller modulus, which
pseudorandomness doubles to 2^-25. Such work leaves room for 2^40 quantum queries in 2^26 rounds and 2^64 classical ones. -/
def SecrecyAt : Prop := RestLe 135 99 70 (fun _ => True) (√(1 / 2 ^ 65) + (1 + 1 / 2 ^ 64) / 2 ^ 35) ∧
  √(1 / 2 ^ 65) + (1 + 1 / 2 ^ 64) / 2 ^ 35 < (1 / 2 ^ 32 : ℝ) ∧ RestLe 135 90 70 (fun _ => True) (1.012 / 2 ^ 26) ∧
  RestLe 199 98 130 (fun _ => True) (1 / 2 ^ 33) ∧ RestLe 255 98 186 (fun _ => True) (1 / 2 ^ 33) ∧
  RestLe 199 93 130 (fun _ => True) (1.03 / 2 ^ 29) ∧ RestLe 255 93 186 (fun _ => True) (1.03 / 2 ^ 29) ∧
  work (2 ^ 40) (2 ^ 26) (2 ^ 64 + 2 * 2 ^ 64 + 18) ≤ 2 ^ 70 ∧ ∀ q d c, 1 / 2 ^ 26 < rest 135 90 q d c (2 ^ 64)
/-- The set of section 9: the last term is 2^-65. With the factor of two, the terms beside the lattice problems are 2^-64 for a
classical attacker at work 2^66 and 2^-33 for a quantum one at work 2^67. -/
def TightAt : Prop := RestLe 135 129 66 (· = 0) (1.07 / 2 ^ 65) ∧ RestLe 135 129 67 (fun _ => True) (1.0001 / 2 ^ 34) ∧
  work 0 0 (2 ^ 64 + 2 * 2 ^ 64 + 8) ≤ 2 ^ 66 ∧ work (2 ^ 30) (2 ^ 26) (2 ^ 64 + 2 * 2 ^ 64 + 8) ≤ 2 ^ 67
/-- The root passes 1 from the work 2^135 on, and the last term from 2^99 requests on. -/
def RestVoid : Prop := (∀ q d c N : ℕ, 2 ^ 135 ≤ work q d c → 1 ≤ rest 135 99 q d c N) ∧ ∀ q d c, 1 ≤ rest 135 99 q d c (2 ^ 99)
/-- For late inputs of mass 2^-256, Theorem 2 adds 2^-78, 2^-48 and 2^-18 at the works of Theorem 1. Honest keys lie with chance 2^-28
after 2^64 requests and 2^99 calls. Theorem 3's bound on gaps at category 3, W/2^128, is void from the work 2^128 on. -/
def LateAt : Prop := (∀ W : ℝ, let f (P : Params) := W / 2 ^ P.T + √(W * (1 / 2 ^ 256))
    (W ≤ 2 ^ 100 → f cat1 ≤ 1 / 2 ^ 28 + 1 / 2 ^ 78 ∧ f tight ≤ 1 / 2 ^ 28 + 1 / 2 ^ 78) ∧
    (W ≤ 2 ^ 160 → f cat3 ≤ 1 / 2 ^ 32 + 1 / 2 ^ 48) ∧ (W ≤ 2 ^ 220 → f cat5 ≤ 1 / 2 ^ 36 + 1 / 2 ^ 18)) ∧
  work 0 0 (2 ^ 99 + 2 ^ 64 + 4096 * 2 ^ 64 + 2) / 2 ^ cat1.T ≤ 1 / 2 ^ 28 ∧ work 0 0 (2 ^ 128) / 2 ^ 128 = 1
def NumbersClaim : Prop := UniqueAt ∧ LateAt ∧ RestForms ∧ SecrecyAt ∧ TightAt ∧ RestVoid

theorem work_le {q d c a b W : ℝ} (hc : c ≤ a ^ 2) (hq : q * d ≤ b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (a + 2 * b) ^ 2 ≤ W) :
    work q d c ≤ W := by
  have := Real.sqrt_le_iff.2 ⟨ha, hc⟩; have := Real.sqrt_le_iff.2 ⟨hb, hq⟩
  exact (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans h
theorem work_nonneg (q d c : ℝ) : 0 ≤ work q d c := sq_nonneg _
theorem work_classical (d : ℝ) {c : ℝ} (h : 0 ≤ c) : work 0 d c = c := by simp [work, Real.sq_sqrt h]
theorem uniqueAt : UniqueAt := by
  refine ⟨fun W => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, work_le (a := 2 ^ 46) (b := 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), by rw [work_classical _ (by norm_num)]; norm_num, ?_⟩
  · simp only [tight, cat1]; constructor <;> linarith
  · simp only [cat3]; linarith
  · simp only [cat5]; linarith
  · rw [work, show (2 ^ 86 * 2 ^ 40 : ℝ) = (2 ^ 63) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [cat1]; norm_num
theorem lateAt : LateAt := by
  have one {W a b : ℝ} {T : ℕ} (w : ℕ) (h : W ≤ 2 ^ w) (ha : 2 ^ w / 2 ^ T ≤ a) (hb : 0 ≤ b ∧ 2 ^ w * (1 / 2 ^ 256) ≤ b ^ 2) :
      W / 2 ^ T + √(W * (1 / 2 ^ 256)) ≤ a + b :=
    add_le_add (le_trans (by gcongr) ha) (Real.sqrt_le_iff.2 ⟨hb.1, le_trans (by gcongr) hb.2⟩)
  refine ⟨fun W => ⟨fun h => ⟨one 100 h ?_ ?_, one 100 h ?_ ?_⟩, fun h => one 160 h ?_ ?_, fun h => one 220 h ?_ ?_⟩, ?_, ?_⟩
  all_goals (try rw [work_classical _ (by norm_num)]); norm_num [tight, cat1, cat3, cat5]
theorem restForms : RestForms := fun root last d h N =>
  ⟨by rw [rest, if_pos rfl, Nat.cast_zero, work_classical _ h.cast_nonneg], fun q hq => by
    rw [rest, if_neg hq, Real.sqrt_div (work_nonneg ..), work, Real.sqrt_sq (by positivity)]⟩
theorem restLe {root last w : ℕ} {P ε} (r : ℝ) (hw : (2 : ℝ) ^ w / 2 ^ root ≤ r ^ 2) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (h : r + (2 ^ 64 + 1) / 2 ^ last ≤ ε) : RestLe root last w P ε := fun q d c N _ hN hW => by
  have n : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have u : work q d c / 2 ^ root ≤ r ^ 2 := (div_le_div_of_nonneg_right hW (by positivity)).trans hw
  have v : ((N : ℝ) + 1) / 2 ^ last ≤ (2 ^ 64 + 1) / 2 ^ last := by gcongr
  have : (if q = 0 then work q d c / 2 ^ root else √(work q d c / 2 ^ root)) ≤ r := by
    split
    exacts [u.trans (by nlinarith), Real.sqrt_le_iff.2 ⟨r0, u⟩]
  unfold rest; linarith
theorem rest_ge (root last q d c N : ℕ) : ((N : ℝ) + 1) / 2 ^ last ≤ rest root last q d c N := by
  have := work_nonneg q d c
  refine le_add_of_nonneg_left ?_
  split <;> positivity
theorem secrecyAt : SecrecyAt := by
  have s : √(1 / 2 ^ 65 : ℝ) ≤ 0.7072 / 2 ^ 32 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨restLe √(1 / 2 ^ 65) (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (Real.sqrt_nonneg _) (s.trans (by norm_num))
      (by norm_num), by linarith [show 0.7072 / 2 ^ 32 + (1 + 1 / 2 ^ 64) / 2 ^ 35 < (1 / 2 ^ 32 : ℝ) by norm_num],
    restLe (0.7072 / 2 ^ 32) ?_ ?_ ?_ ?_, restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_, restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_,
    restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_, restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_,
    work_le (a := 2 ^ 33) (b := 2 ^ 33) ?_ ?_ ?_ ?_ ?_, fun q d c => lt_of_lt_of_le ?_ (rest_ge ..)⟩ <;> norm_num
theorem tightAt : TightAt := by
  refine ⟨fun q d c N hq hN hW => ?_, restLe (1 / 2 ^ 34) ?_ ?_ ?_ ?_, by rw [work_classical _ (by norm_num)]; norm_num,
    work_le (a := 2 ^ 33) (b := 2 ^ 28) ?_ ?_ ?_ ?_ ?_⟩
  · have n : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
    rw [rest, if_pos hq]; norm_num at hW ⊢; linarith
  all_goals norm_num
theorem restVoid : RestVoid := by
  refine ⟨fun q d c N h => ?_, fun q d c => le_trans (by norm_num) (rest_ge ..)⟩
  have u : 1 ≤ work q d c / 2 ^ 135 := (one_le_div (by positivity)).2 h
  have : 1 ≤ if q = 0 then work q d c / 2 ^ 135 else √(work q d c / 2 ^ 135) := by
    split
    exacts [u, Real.one_le_sqrt.2 u]
  exact this.trans (le_add_of_nonneg_right (by positivity))
theorem numbersClaim : NumbersClaim := ⟨uniqueAt, lateAt, restForms, secrecyAt, tightAt, restVoid⟩
end Vrf.Lattice.Witness
