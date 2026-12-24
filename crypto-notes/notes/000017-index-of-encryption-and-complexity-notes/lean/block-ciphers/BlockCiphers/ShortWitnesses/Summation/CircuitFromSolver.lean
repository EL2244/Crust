import BlockCiphers.ShortWitnesses.Summation.IteratingSummationStep
import BlockCiphers.ShortWitnesses.Summation.PseudorandomOneTimePads
import Foundations.Prob.Majority

/-! The summation of a polynomial starts from a hint problem whose selected labels are zero and whose only query is
at the hidden bits (`Frame.first`). A solver that finds a function of these bits with error at most 1/4 gives a
deterministic circuit for it (`hasCirc_of_finds`). Further inequalities bound the sizes involved. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

/-- The initial frame, whose point is the assignment and whose function is zero. -/
noncomputable def Frame.first (lam k : ℕ) {h : ℕ} (K : BinField h) : Frame lam (K.pts (Fin k)) K.str where
  D := .of (Fin 0 → F2)
  X := .two (Fin k)
  Q := ⟨Unit, fun _ j => if bit j.2 (1 : K) = 1 then some j.1 else none, fun _ _ _ _ => id⟩
  Γ _ := 0

theorem Frame.small_first (lam k : ℕ) {h : ℕ} (K : BinField h) : (Frame.first lam k K).Small k 1 0 :=
  ⟨(Fintype.card_fin k).le, Fintype.card_unit.le, (len_fun (ι := Fin 0)).trans_le (by simp), (IsProj.const 0).hasCirc⟩

theorem Frame.point_first {lam k h : ℕ} (K : BinField h) (x : Fin k → F2) :
    (Frame.first lam k K).Q.point x () = embed K x := by
  refine (AddEquiv.symm_apply_eq _).2 (funext fun j => ?_)
  change (if bit j.2 (1 : K) = 1 then some j.1 else none).elim 0 x = bit j.2 (if x j.1 = 1 then (1 : K) else 0)
  rcases F2.eq_zero_or_one (bit j.2 (1 : K)) with e | e <;> rcases F2.eq_zero_or_one (x j.1) with e' | e' <;>
    simp [e, e', bit_zero]

/-- A solver for the initial frame, with error at most 1/4, gives a deterministic circuit for τ. -/
theorem hasCirc_of_finds {lam k h S : ℕ} {K : BinField h} {P : (Fin k → K) → K} {τ : (Fin k → F2) → F2}
    (hf : (Frame.first lam k K).X.Finds ((Frame.first lam k K).g P) τ S (1 / 4)) :
    HasCirc τ (64 * (k + 1) * (S + 2 * k * lam + (k + 8) ^ 2)) := by
  obtain ⟨Ω, _, _, A, hA, err⟩ := hf
  let input (Z : Fin k → F2 → Key lam) (x : Fin k → F2) := ((0 : Fin 0 → F2), (Coord.two (Fin k)).plant 0 x Z)
  have shift (Z : Fin k → F2 → Key lam) : IsShift (input Z) := by
    simp only [input, Coord.plant_two]
    exact (IsShift.const _).prodMk (.pi fun a => (IsShift.of_F2 fun c b => if b = c then 0 else Z a b).comp (.apply a))
  have := hasCirc_of_random (f := τ) (A := fun (p : Ω × (Fin k → F2 → Key lam)) x => A p.1 (input p.2 x))
    (fun p => (hA p.1).comp (shift p.2).hasCirc) (err (0 : Fin 0 → F2))
  exact this.mono (le_of_eq (by simp; ring))

/-- Each two-sided coordinate is found by the solver of the planted problem. -/
theorem SolveStatement.exists_solves {k : Sides} (h : SolveStatement k) : ∃ c, ∀ {lam s₀ M t n s Z n₁ T : ℕ} {ε : ℝ},
    Sec lam s₀ ε M t → Notions.HintSolved n s Z → s ≤ Z → 2 ≤ n → n ^ 3 ≤ s → (n₁ + lam + t) ^ c ≤ n → T ≤ n →
    Z ^ 3 * s ^ c ≤ s₀ → Z ^ 2 * s ^ c ≤ M → Solves k lam n₁ T (Z ^ 3 * s ^ c) (1 / 16 + s ^ c * ε) := by
  obtain ⟨c, solve⟩ := h
  refine ⟨c, fun {lam s₀ M t n s Z n₁ T ε} sec hint hZ two hs hn hT hs₀ hM X sides D g circ hD hX => ?_⟩
  have : n + n + n ^ 2 ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_right (n ^ 2) two]
  exact solve sec hint hZ X sides D g circ ((Nat.pow_le_pow_left (by omega) c).trans hn) (by omega) hs₀ hM

/-- Powers of q bound the sizes of the frames. -/
theorem frame_sizes {q a b c k N T h lam t : ℕ} (hq : 2 ≤ q) (hk : k ≤ q) (hN : N ≤ q) (hT : T ≤ q) (hh : 2 ^ h ≤ q)
    (hlam : lam ≤ q) (ht : t ≤ q) (hc : (b + 4) * a + (b + 3) * b + 11 ≤ c) :
    k + N * q ^ b ≤ q ^ (b + 2) ∧ (q ^ (b + 2) + lam + t) ^ a ≤ q ^ c ∧
      N * (q ^ (b + 2) + q) ^ b + q * (q * (T * (4 ^ h * (4 * h)) + h)) ≤ q ^ c := by
  have one {x : ℕ} (hx : x ≤ q) : x ≤ q ^ 1 := hx.trans_eq (pow_one q).symm
  have up {x d e : ℕ} (hx : x ≤ q ^ d) (hd : d ≤ e) : x ≤ q ^ e := hx.trans (Nat.pow_le_pow_right (by omega) hd)
  have hh' : h ≤ q ^ 1 := one (Nat.lt_two_pow_self.le.trans hh)
  have four : 4 ^ h ≤ q ^ 2 := by
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hh 2
  have tables : T * (4 ^ h * (4 * h)) ≤ q ^ 6 :=
    mul_le_pow_add (one hT) (mul_le_pow_add four (mul_le_pow_add (le_pow_of_le_two_pow (k := 2) hq le_rfl) hh'))
  have sum : q * (q * (T * (4 ^ h * (4 * h)) + h)) ≤ q ^ 9 :=
    mul_le_pow_add (one le_rfl) (mul_le_pow_add (one le_rfl) (add_le_pow_succ hq tables hh'))
  have steps : N * (q ^ (b + 2) + q) ^ b ≤ q ^ (1 + (b + 3) * b) :=
    mul_le_pow_add (one hN) (pow_le_pow_mul (add_le_pow_succ hq le_rfl (one le_rfl) (by omega)) b)
  refine ⟨?_, up (pow_le_pow_mul (k := b + 4) ?_ a) (by omega), ?_⟩
  · rw [add_comm k]
    exact up (add_le_pow_succ hq (mul_le_pow_add (one hN) le_rfl) (one hk) (by omega)) (by omega)
  · exact add_le_pow_succ hq (add_le_pow_succ hq le_rfl (one hlam) (by omega)) (one ht) (by omega)
  · exact up (add_le_pow_succ hq (up steps (e := (b + 3) * b + 9) (by omega)) sum (by omega)) (by omega)

/-- Bounds in terms of s on the size and the error of the final circuit. -/
theorem final_sizes {s Y a c k lam x : ℕ} (hs : 8 ≤ s) (hY : 1 ≤ Y) (hk : k < s) (hlam : lam ≤ s) (hx : x ≤ s)
    (hc : a + 9 ≤ c) :
    8 * (s ^ a + x) ≤ s ^ c ∧ 64 * (k + 1) * (Y * s ^ a + x + 2 * k * lam + (k + 8) ^ 2) ≤ Y * s ^ c := by
  have two : 2 ≤ s := by omega
  have one {y : ℕ} (hy : y ≤ s) : y ≤ s ^ 1 := hy.trans_eq (pow_one s).symm
  have up {y d e : ℕ} (hy : y ≤ s ^ d) (hd : d ≤ e) : y ≤ s ^ e := hy.trans (Nat.pow_le_pow_right (by omega) hd)
  have rest : x + 2 * k * lam + (k + 8) ^ 2 ≤ s ^ 5 := by
    have keys : 2 * k * lam ≤ s ^ 3 := mul_le_pow_add (mul_le_pow_add (one two) (one hk.le)) (one hlam)
    have count : (k + 8) ^ 2 ≤ s ^ 4 := pow_le_pow_mul (add_le_pow_succ two (one hk.le) (one hs)) 2
    rw [add_comm x]
    exact add_le_pow_succ two (add_le_pow_succ two keys (one hx)) count
  have total : s ^ a + s ^ 5 ≤ s ^ (a + 5 + 1) := add_le_pow_succ two (up le_rfl (by omega)) le_rfl (by omega)
  have factor : 64 * (k + 1) ≤ s ^ 3 := mul_le_pow_add (k := 2) (Nat.pow_le_pow_left hs 2) (one hk)
  refine ⟨up (mul_le_pow_add (one hs) (le_trans (by omega) total)) (by omega), ?_⟩
  calc _ ≤ s ^ 3 * (Y * (s ^ a + s ^ 5)) := Nat.mul_le_mul factor (by nlinarith [Nat.mul_le_mul_right (s ^ 5) hY])
    _ = Y * (s ^ 3 * (s ^ a + s ^ 5)) := mul_left_comm ..
    _ ≤ _ := Nat.mul_le_mul_left _ (up (mul_le_pow_add le_rfl total) (by omega))

/-- A sum over few bits is evaluated one term at a time. -/
theorem sumsEasy_of_le_log2 {v D s : ℕ} (hs : s ≠ 0) (hv : v ≤ s.log2) :
    Notions.SumsEasy v D (· ≤ s) (s * (s + 1)) := by
  intro k T C o small _
  have terms : 2 ^ v ≤ s := (Nat.le_log2 hs).1 hv
  exact hasCircuit_unit_iff.2 ((hasCirc_sum_polys C o).mono (Nat.mul_le_mul terms (by omega)))

theorem coreStatement : CoreStatement := by
  intro sides solver b
  obtain ⟨a, solve⟩ := solver.exists_solves
  refine ⟨(b + 4) * a + (b + 3) * b + 11 + a + b, ?_⟩
  generalize hc : (b + 4) * a + (b + 3) * b + 11 + a + b = c
  intro lam s₀ M t h ρ y g n s Z v ε sec step hint hZ hs hn hs₀ hM hε hh hρ hρv hg hy k T C o small deg
  obtain ⟨K⟩ := exists_binField hh
  obtain ⟨i, hi⟩ := K.exists_bit_one
  have := Nat.two_pow_pos h
  have := Nat.two_pow_pos ρ
  obtain ⟨P, degP, circ, value⟩ := exists_extension K C o (d := 2 ^ h) (by omega)
  -- y bounds the parameters, and y ^ c ≤ n bounds the sizes of the frames
  have steps : v = v / ρ * ρ + v % ρ := (Nat.div_add_mod' v ρ).symm
  have hN : 1 ≤ v / ρ := Nat.div_pos hρv hρ
  have hNy : v / ρ ≤ y := (Nat.div_le_self v ρ).trans (by omega)
  generalize v / ρ = N at hg steps hN hNy
  have h2 : 2 ≤ y := by omega
  have queries (j) (hj : j ≤ N) : g ^ j * 1 ≤ y := by
    rw [mul_one]
    rcases g.eq_zero_or_pos with rfl | pos
    exacts [(Nat.pow_le_pow_left zero_le_one j).trans (by rw [one_pow]; omega), (Nat.pow_le_pow_right pos hj).trans hg]
  obtain ⟨coords, keys, gates⟩ := frame_sizes (a := a) (b := b) (c := c) (k := k) (T := T) (h := h) (lam := lam)
    (t := t) h2 (by omega) hNy (by omega) (by omega) (by omega) (by omega) (by omega)
  have hyn : y ≤ n := (Nat.le_self_pow (by omega) _).trans hn
  -- both the size and the error of the solver are powers of s
  have hns : n < s := lt_of_lt_of_le (by simpa using Nat.pow_lt_pow_right (a := n) (by omega) (show 1 < 3 by omega)) hs
  have hs8 : 8 ≤ s := (Nat.pow_le_pow_left (show 2 ≤ n by omega) 3).trans hs
  have hsa : s ^ a ≤ s ^ c := Nat.pow_le_pow_right (by omega) (by omega)
  generalize cost : (y ^ (b + 2) + y) ^ b = w at gates
  have hw : w ≤ N * w := Nat.le_mul_of_pos_left _ hN
  obtain ⟨error, size⟩ := final_sizes (Y := Z ^ 3) (a := a) (c := c) (k := k) (lam := lam) (x := N * w) hs8
    (Nat.one_le_pow _ _ (by omega)) (by omega) (by omega) (by omega) (by omega)
  have hsM : s ^ c ≤ M := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans hM
  have hS : Z ^ 3 * s ^ a + N * w ≤ s₀ :=
    (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))).trans (size.trans hs₀)
  have solves := solve sec hint hZ (by omega) hs (keys.trans hn) (gates.trans hn) (by omega)
    ((Nat.mul_le_mul_left _ hsa).trans hM)
  have found := step.iterate sec.nonneg solves cost.le (by omega)
    ((Nat.pow_le_pow_right two_pos (Nat.mod_lt v hρ).le).trans (by omega)) K N v steps (Fin k)
    (by rw [Fintype.card_fin]; omega) P degP circ _ _ _ _ (Frame.small_first lam k K) Coord.hasSides_two queries coords
    (by omega) hS (.inr ((), i)) hN
  have err : 1 / 16 + (s : ℝ) ^ a * ε + N * w * ε ≤ 1 / 4 := by
    have cast : 8 * ((s : ℝ) ^ a + N * w) ≤ s ^ c := by exact_mod_cast error
    have := mul_le_mul_of_nonneg_right cast sec.nonneg
    linarith
  refine hasCircuit_unit_iff.2 (((hasCirc_of_finds (found.mono le_rfl err)).mono size).congr fun y => ?_)
  exact (value i hi y).symm.trans (congrArg (fun z => bit i (sumOut K v P z)) (Frame.point_first K y).symm)

end Pke.Kdm
