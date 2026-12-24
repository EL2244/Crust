import EKEX.Inverter.State
import EKEX.Geometry.Uniform

/-! # Finding the image of one more coordinate

For each candidate we have a coin. It almost never shows `true` for the right candidate, and it has amplitude at least `a` for the
others, except for a few bad ones. While bad candidates may exist we check all candidates and choose among those that pass. Later a
quantum search finds the one silent coin. -/

noncomputable section
namespace EKEX.Inverter
open Geometry Complexity
variable {p N : ℕ} [Modulus p] {G : GateSet} {T a : ℝ} {Y : Code p (Fin (N + 1))} {π : Equiv.Perm (Fin (N + 1))} {k : ℕ}
  {s : State p N} {coin : LongHash → State p N × Fin (N + 1) → Law Bool}

/-- The instance is `Y` with its image under `π`, and the first `k` coordinates have been moved back correctly. -/
structure At (Y : Code p (Fin (N + 1))) (π : Equiv.Perm (Fin (N + 1))) (k : ℕ) (s : State p N) : Prop where
  codes : s.1 = (Y, Y.restrict π)
  count : s.2.2.val = k
  right : ∀ i : Fin (N + 1), i.val < k → π (s.2.1 i) = i

/-- The coin does its job. `Bad Y k i` says that it may take the coordinate `i` for the coordinate `k`. -/
def Works (coin : State p N × Fin (N + 1) → Law Bool) (a : ℝ) (u : ℕ) (Bad : Code p (Fin (N + 1)) → ℕ → Fin (N + 1) → Prop) : Prop :=
  ∀ Y π k s j, u ≤ k → At Y π k s → (π (s.2.1 j) = s.2.2 → (coin (s, j)).mass true ≤ (a / 2 ^ 30) ^ 2) ∧
    (π (s.2.1 j) ≠ s.2.2 → ¬Bad Y k (π (s.2.1 j)) → a ^ 2 ≤ (coin (s, j)).mass true)

theorem At.advance (h : At Y π k s) {j : Fin (N + 1)} (right : π (s.2.1 j) = s.2.2) : At Y π (min (k + 1) N) (advance s j) := by
  refine ⟨h.codes, by simp [Inverter.advance, following, h.count], fun i lt => ?_⟩
  show π (s.2.1 (Equiv.swap s.2.2 j i)) = i
  by_cases same : i = s.2.2
  · rw [same, Equiv.swap_apply_left, right]
  have earlier := h.right i (by have := h.count; have := Fin.val_ne_of_ne same; omega)
  rwa [Equiv.swap_apply_of_ne_of_ne same fun e => same (earlier.symm.trans (e ▸ right))]

/-- The sizes for which the bounds below are stated. -/
structure Sizes (N : ℕ) (T a : ℝ) : Prop where
  short : N + 1 ≤ 2 ^ 14
  large : 2 ^ 130 ≤ T
  small : T ≤ 2 ^ 210
  audible : 1 / 2 ^ 100 ≤ a
  le_one : a ≤ 1

theorem Sizes.pos (sizes : Sizes N T a) : 0 < a := lt_of_lt_of_le (by positivity) sizes.audible

theorem Sizes.audible' (sizes : Sizes N T a) : 1 / 2 ^ 400 ≤ a :=
  le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))) sizes.audible

theorem le_two_pow_400 {x : ℝ} (le : x ≤ 2 ^ 250) : x ≤ 2 ^ 400 := le.trans (pow_le_pow_right₀ one_le_two (by omega))

theorem exists_check (runs : Quantum G coin T) (sizes : Sizes N T a) :
    ∃ check : LongHash → State p N × Fin (N + 1) → Law Bool, Quantum G check ((8.08 / a + 4) * T) ∧ ∀ H x,
      ((coin H x).mass true ≤ (a / 2 ^ 30) ^ 2 → 1 - 1 / 2 ^ 21 ≤ (check H x).mass true) ∧
      (a ^ 2 ≤ (coin H x).mass true → (check H x).mass true ≤ 1 / 2 ^ 21) := by
  obtain ⟨check, cost, spec⟩ := runs.filter (A := 8) (by linarith only [sizes.large]) (le_two_pow_400 (by linarith only [sizes.small]))
    sizes.audible' sizes.le_one (by norm_num) (by norm_num)
  refine ⟨check, cost.mono (le_of_eq (by ring)), fun H x => ⟨fun h => le_trans (by norm_num) ((spec H x).1 h),
    fun h => ((spec H x).2 h).trans ?_⟩⟩
  have : (2 : ℝ) ^ 23 ≤ Real.exp 1 ^ 16 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 16)
  rw [show -2 * 8 = -((16 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [this]

variable (u : ℕ) (Bad : Code p (Fin (N + 1)) → ℕ → Fin (N + 1) → Prop)

/-- Check all candidates, and take a random one of those that pass. -/
theorem exists_scan (runs : Quantum G coin T) (sizes : Sizes N T a) :
    ∃ scan : LongHash → State p N → Law (State p N), Quantum G scan ((N + 1) * (8.08 / a + 4.1) * T) ∧
      ∀ H, Works (coin H) a u Bad → ∀ Y π k s, u ≤ k → At Y π k s →
        (1 - (N + 1) / 2 ^ 21) / (1 + num (Bad Y k)) ≤ (scan H s).pr (At Y π (min (k + 1) N)) := by
  classical
  obtain ⟨check, cost, spec⟩ := exists_check runs sizes
  have small := smallCircuits (p := p) sizes.short
  have all := Quantum.pi fun j : Fin (N + 1) => cost.call (small.withCandidate j) small.verdict small.checkLength
  refine ⟨_, (all.bind (small.choose.quantum small.chooseLength)).mono ?_, fun H works Y π k s late h => ?_⟩
  · simp only [Fintype.card_fin, preparation]
    push_cast
    linarith only [sizes.large, mul_le_mul_of_nonneg_left sizes.large N.cast_nonneg, N.cast_nonneg (α := ℝ)]
  simp only [Law.map_id, Law.pr_bind, Law.pr_map]
  let ω : Equiv.Perm (Fin (N + 1)) := π * s.2.1
  let errs (j : Fin (N + 1)) (b : Bool) : Prop := if ω j = s.2.2 then ¬b = true else ¬Bad Y k (ω j) ∧ b = true
  have rare : ((Law.pi fun j => check H (s, j)).pr fun passes => ∃ j, errs j (passes j)) ≤ (N + 1) / 2 ^ 21 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ 21) fun j => ?_).trans_eq (by simp [div_eq_mul_inv])
    rw [Law.pr_pi_apply (A := fun _ => Bool) (fun j => check H (s, j)) j (errs j)]
    by_cases right : ω j = s.2.2
    · simp only [errs, ite_eq_left right]
      rw [Law.pr_not, ← Law.mass]
      linarith only [(spec H _).1 ((works Y π k s j late h).1 right)]
    by_cases bad : Bad Y k (ω j)
    · exact (Law.pr_eq_zero _ fun b => by simp [errs, right, bad]).trans_le (by positivity)
    · exact (Law.pr_mono _ fun b => by simp [errs, right, bad]).trans ((spec H _).2 ((works Y π k s j late h).2 right bad))
  have b0 := num_nonneg (Bad Y k)
  calc _ ≤ ((Law.pi fun j => check H (s, j)).pr fun passes => ¬∃ j, errs j (passes j)) / (1 + num (Bad Y k)) := by
        rw [Law.pr_not]; gcongr
    _ ≤ _ := by
      rw [Law.pr_eq, ← Law.ex_div_const]
      refine Law.ex_mono _ fun passes => ?_
      by_cases fine : ∃ j, errs j (passes j)
      · rw [ite_eq_right (not_not.2 fine), zero_div]; exact Law.pr_nonneg _ _
      have right : passes (ω.symm s.2.2) = true := by simpa [errs] using not_exists.1 fine (ω.symm s.2.2)
      have few : num (passes · = true) ≤ 1 + num (Bad Y k) := by
        rw [← num_equiv ω (Bad Y k), ← show num (· = ω.symm s.2.2) = 1 by simp [num]]
        refine num_le_add fun j yes other => by_contra fun good => fine ⟨j, ?_⟩
        simp [errs, mt ω.eq_symm_apply.2 other, good, yes]
      refine le_trans ?_ (Law.mass_le_pr _ (a := ω.symm s.2.2) (h.advance (ω.apply_symm_apply _)))
      rw [ite_eq_left fine, mass_uniformOn (P := (passes · = true)) right]
      exact one_div_le_one_div_of_le (num_pos ⟨_, right⟩) few

/-- Search among the next `m` candidates, and keep the result if it passes the check. -/
theorem exists_round (runs : Quantum G coin T) (sizes : Sizes N T a) {m : ℕ} (many : 256 ≤ m) (few : m ≤ 2 ^ 14) (pos : 0 < u) :
    ∃ round : LongHash → State p N → Law (State p N), Quantum G round (((2.201 * √m + 14.1) / a + 9) * T) ∧
      ∀ H, Works (coin H) a u Bad → ∀ Y π k s, u ≤ k → At Y π k s → N < k + m → (∀ i, ¬Bad Y k i) →
        0.5999 ≤ (round H s).pr (At Y π (min (k + 1) N)) ∧
        1 - 1 / 2 ^ 21 ≤ (round H s).pr fun s => At Y π (min (k + 1) N) s ∨ At Y π k s := by
  obtain ⟨check, cost, spec⟩ := exists_check runs sizes
  have small := searchCircuits (p := p) sizes.short few
  have large := sizes.large
  obtain ⟨seek, cost', finds⟩ := (runs.call small.candidate small.verdict small.length).seek
    (by simp only [preparation]; push_cast; linarith only [large])
    (le_two_pow_400 (by simp only [preparation]; push_cast; linarith only [sizes.small])) sizes.audible' sizes.le_one many few
  refine ⟨_, (cost'.bind (cost.call small.candidate small.keep small.length')).mono ?_, fun H works Y π k s late h reach good => ?_⟩
  · simp only [preparation, div_eq_mul_inv]
    push_cast
    have inv := (inv_pos.2 sizes.pos).le
    have root := mul_nonneg (Real.sqrt_nonneg m) inv
    linarith only [large, inv, root, mul_le_mul_of_nonneg_left large inv, mul_le_mul_of_nonneg_left large root]
  obtain ⟨j, right⟩ := (π * s.2.1).surjective s.2.2
  have count := h.count
  have ahead : k ≤ j := not_lt.1 fun lt => by rw [← right, Equiv.Perm.mul_apply, h.right j lt] at count; omega
  let l : Fin m := ⟨j - k, by omega⟩
  have unique (l' : Fin m) : π (s.2.1 (candidate s.2.2 l')) = s.2.2 ↔ l' = l := by
    refine (Eq.congr_right right.symm).trans ((π * s.2.1).injective.eq_iff.trans ?_)
    unfold candidate
    split_ifs <;> simp only [Fin.ext_iff, l, Fin.val_zero] <;> omega
  have silent := (works Y π k s _ late h).1 ((unique l).2 rfl)
  have loud (l' : Fin m) (ne : l' ≠ l) := (works Y π k s _ late h).2 (mt (unique l').1 ne) (good _)
  simp only [Law.map_id] at finds
  simp only [Law.pr_bind, Law.pr_map]
  constructor
  · refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg _ _) l)
    exact le_trans (by norm_num) (mul_le_mul (finds H s l silent loud)
      (((spec H _).1 silent).trans (Law.mass_le_pr _ (h.advance ((unique l).2 rfl)))) (by norm_num) (Law.mass_nonneg _ _))
  · refine Law.const_le_ex _ fun l' => ?_
    by_cases same : l' = l
    · exact ((spec H _).1 (same ▸ silent)).trans (Law.mass_le_pr _ (.inl (h.advance ((unique l').2 same))))
    · refine le_trans ?_ (Law.pr_mono _ (E := fun b => ¬b = true) fun b no => .inr (by rwa [ite_eq_right no]))
      rw [Law.pr_not, ← Law.mass]
      linarith only [(spec H _).2 (loud l' same)]

end EKEX.Inverter
