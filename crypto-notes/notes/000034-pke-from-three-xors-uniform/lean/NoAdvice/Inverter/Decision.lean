import NoAdvice.Inverter.HardParities
import NoAdvice.Inverter.Solvers

/-! # From finding the key to distinguishing

A solver that finds the key can say which of further outputs are likelier to be 1. So it agrees with them more often
than with bits that ignore the key. Each further output gives a trial: by the toss of a coin, we ask either that the
guess agrees with the output, or that it disagrees with a fresh bit that ignores the key. If the outputs ignore the key
too, exactly half of the trials succeed. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Finset NoisyPredicate Classical

variable {k : ℕ} {Die Die' : Type} [Finite Die] [Nonempty Die] [Finite Die'] [Nonempty Die'] {P : V k → Die → F2}
  (Q : Die' → F2)

/-- The trial for the guess g and the output y. -/
def Trial (g y : F2) (t : F2 × Die') : Prop := if t.1 = 0 then y = g else ¬Q t.2 = g

theorem pr_trial (g : F2) (y : Die → F2) : ((unif (Die × F2 × Die')).pr fun t => Trial Q g (y t.1) t.2) =
    F2.sign g * (((unif Die').pr fun t => Q t = 1) - (unif Die).pr fun t => y t = 1) / 2 + 1 / 2 := by
  refine (congrArg (Law.pr · id) (law_left_comm fun t : Die × F2 × Die' => Trial Q g (y t.1) t.2)).trans ?_
  rw [pr_law, pr_unif_prod, ex_unif_F2]
  simp only [Trial, id, ite_true, one_ne_zero, ite_false]
  rw [pr_unif_fst fun t => y t = g, pr_unif_snd fun t => ¬Q t = g]
  rcases F2.eq_zero_or_one g with rfl | rfl <;>
    simp only [(by decide : ∀ b : F2, b = 0 ↔ ¬b = 1), Law.pr_not, F2.sign_zero, F2.sign_one] <;> ring

/-- If the key is mixed, trials with the right guesses succeed noticeably more than half of the time. -/
theorem exists_guess (reads : Reads P) :
    ∃ (f : V k → F2) (G : ℕ), 0 < G ∧ ∀ {Edge Pos : Type} [Finite Edge] [Nonempty Edge] [Fintype Pos] [Nonempty Pos]
      {edge : Edge → Fin k → Pos} {q : ℕ} {x x' : Pos → F2}, IsEdges edge → Mixed q x → Equivalent P x' x →
      (k + 1) * q ≤ Fintype.card Pos → 1 ≤ (G * (2 * ((k + 1) * q)) ^ k : ℕ) * (((unif (Edge × Die × F2 × Die')).pr
        fun a => Trial Q (f fun j => x' (edge a.1 j)) (P (fun j => x (edge a.1 j)) a.2.1) a.2.2) - 1 / 2) := by
  obtain ⟨p, hp⟩ : ∃ p, p = (unif Die').pr fun t => Q t = 1 := ⟨_, rfl⟩
  obtain ⟨z₀, biased⟩ : ∃ z, p ≠ mean P z :=
    let ⟨z, z', ne⟩ := reads
    not_forall.1 fun all => ne ((all z).symm.trans (all z'))
  have gap := half_pos (abs_pos.2 (sub_ne_zero.2 biased))
  obtain ⟨G, hG⟩ := exists_nat_gt (1 / (|p - mean P z₀| / 2))
  refine ⟨fun z => if mean P z ≤ p then 0 else 1, G, Nat.cast_pos.1 ((one_div_pos.2 gap).trans hG), ?_⟩
  intro Edge Pos _ _ _ _ edge q x x' edges mixed same room
  rw [div_lt_iff₀ gap] at hG
  have rates (a) : (mean P fun j => x' (edge a j)) = mean P fun j => x (edge a j) := by
    rcases same with rfl | ⟨symmetric, rfl⟩
    exacts [rfl, symmetric _]
  have right (z : V k) : ((unif (Die × F2 × Die')).pr fun t => Trial Q (if mean P z ≤ p then 0 else 1) (P z t.1) t.2) =
      |p - mean P z| / 2 + 1 / 2 := by
    rw [pr_trial, ← hp]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 h), F2.sign_zero, one_mul, mean]
    · rw [abs_of_nonpos (sub_nonpos.2 (not_le.1 h).le), F2.sign_one, neg_one_mul, mean]
  have hit := edges.pr_hit _ (fun j => mixed (z₀ j)) room ∅ (by simp) (Classical.arbitrary _)
  rw [card_empty, pow_zero, one_mul] at hit
  rw [pr_unif_prod]
  simp only [rates, right]
  rw [Law.ex_add, Law.ex_const, add_sub_cancel_right, Nat.cast_mul, mul_comm (G : ℝ), mul_assoc,
    ← Law.ex_const_mul _ (G : ℝ)]
  refine hit.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [Law.pr_eq]
  refine Law.ex_mono _ fun a => ?_
  split_ifs with h
  · simp only [notMem_empty, ite_false] at h
    simpa only [h] using hG.le
  · positivity

/-- The solver makes 2L²(E + 1) + 1 trials, where 3/L is the advantage of one. -/
theorem Solver.exists_distinguisher (reads : Reads P) : ∃ G : ℕ, ∀ (S : Solver k) {q E : ℕ × ℕ → ℕ}, PTime runCode q →
    PTime runCode E → ∃ S' : Solver k, ∀ p, Nat.card (S'.I p) = Nat.card (S.I p) +
      (2 * (3 * (G * (2 * ((k + 1) * q p)) ^ k)) ^ 2 * (E p + 1) + 1) ∧ ∀ distinct, 0 < q p → (k + 1) * q p ≤
        2 ^ (p.1 + k) → (S.success P distinct p fun w x => Mixed (q p) x ∧ Equivalent P (readBits _ w) x) ≤
        (S'.success P distinct p fun w _ => w = [true]) + 1 / 2 ^ E p ∧
        (S'.success (fun _ => Q) distinct p fun w _ => w = [true]) ≤ 1 / 2 ^ E p := by
  let _ := Coded.ofFinite Die'
  obtain ⟨f, G, Gpos, better⟩ := exists_guess Q reads
  refine ⟨G, fun S q E hq hE => ?_⟩
  obtain ⟨L, hL, eL⟩ : ∃ L : ℕ × ℕ → ℕ, PTime runCode L ∧ ∀ p, L p = 3 * (G * (2 * ((k + 1) * q p)) ^ k) :=
    ⟨fun p => 3 * (G * (2 * ((k + 1) * q p)) ^ k), by ptime, fun _ => rfl⟩
  obtain ⟨J, hJ, eJ⟩ : ∃ J : ℕ × ℕ → ℕ, PTime runCode J ∧ ∀ p, J p = 2 * L p ^ 2 * (E p + 1) :=
    ⟨fun p => 2 * L p ^ 2 * (E p + 1), by ptime, fun _ => rfl⟩
  have size := ptime_runKey k
  have listed := S.listed
  have time := S.time
  let Passes (p : ℕ × ℕ) (x' : V (2 ^ (p.1 + k))) (y : Fin (J p + 1) → (Fin k → Fin (2 ^ (p.1 + k))) × F2)
      (t : Fin (J p + 1) → F2 × Die') : Prop :=
    (L p + 2) * (J p + 1) < (univ.filter fun l => Trial Q (f fun j => x' ((y l).1 j)) (y l).2 (t l)).card * (2 * L p)
  let S' : Solver k := ⟨fun p => S.I p ⊕ Fin (J p + 1), fun p => S.Ξ p × (Fin (J p + 1) → F2 × Die'),
    fun p y => [decide (Passes p (readBits _ (S.run p (y.1.1, fun i => y.2 (.inl i)))) (fun l => y.2 (.inr l)) y.1.2)],
    by ptime, S.coins.prod (by ptime), .cons (.decide (by simp only [Passes]; unfold Trial; ptime)) .nil⟩
  refine ⟨S', fun p => ⟨by simp [S', ← eL, ← eJ], fun distinct pos room => ?_⟩⟩
  have Lpos : 0 < L p := by rw [eL]; positivity
  have Lreal : (0 : ℝ) < L p := Nat.cast_pos.2 Lpos
  have passes (x' y t) : Passes p x' y t ↔
      1 / 2 + 1 / (L p : ℝ) < (unif (Fin (J p + 1))).pr fun l => Trial Q (f fun j => x' ((y l).1 j)) (y l).2 (t l) := by
    rw [pr_unif, Fintype.card_fin, show (1 / 2 + 1 / L p : ℝ) = (L p + 2 : ℕ) / (2 * L p : ℕ) by push_cast; field_simp,
      div_lt_div_iff₀ (by positivity) (by positivity), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt]
  let key {T : Type} (P : V k → T → F2)
      (ω : S.Ξ p × V (2 ^ (p.1 + k)) × (S.I p → Edges distinct (2 ^ (p.1 + k)) k × T)) :=
    readBits (2 ^ (p.1 + k)) (S.run p (ω.1, fun i => output P Subtype.val ω.2.1 (ω.2.2 i)))
  have split {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2) : (S'.success P distinct p fun w _ => w = [true]) =
      (unif (_ × (Fin (J p + 1) → Edges distinct (2 ^ (p.1 + k)) k × T × F2 × Die'))).pr fun ω => Passes p (key P ω.1)
        (fun l => output P Subtype.val ω.1.2.1 ((ω.2 l).1, (ω.2 l).2.1)) fun l => (ω.2 l).2.2 := by
    let σ : (S.Ξ p × V (2 ^ (p.1 + k)) × (S.I p → Edges distinct (2 ^ (p.1 + k)) k × T)) ×
        (Fin (J p + 1) → Edges distinct (2 ^ (p.1 + k)) k × T × F2 × Die') ≃
          S'.Ξ p × V (2 ^ (p.1 + k)) × (S'.I p → Edges distinct (2 ^ (p.1 + k)) k × T) :=
      ⟨fun ω => ((ω.1.1, fun l => (ω.2 l).2.2), ω.1.2.1, Sum.elim ω.1.2.2 fun l => ((ω.2 l).1, (ω.2 l).2.1)),
        fun ω => ((ω.1.1, ω.2.1, fun i => ω.2.2 (.inl i)), fun l => ((ω.2.2 (.inr l)).1, (ω.2.2 (.inr l)).2, ω.1.2 l)),
        fun _ => rfl, fun _ => Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl))⟩
    rw [Solver.success, ← law_bijective σ.bijective, pr_law]
    exact congrArg _ (funext fun ω => propext (List.singleton_inj.trans decide_eq_true_iff))
  have near {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2) :=
    Rare.prod fun ω => rare_lt_abs_pr_sub (K := Fin (J p + 1)) (T := E p)
      (fun a : Edges distinct (2 ^ (p.1 + k)) k × T × F2 × Die' => Trial Q (f fun j => key P ω (a.1.1 j))
        (P (fun j => ω.2.1 (a.1.1 j)) a.2.1) a.2.2) Lpos (by rw [Fintype.card_fin, eJ]; exact Nat.le_succ _)
  rw [split, split]
  constructor
  · refine le_trans ((pr_unif_fst _).ge.trans (Law.pr_mono _ fun ω found => ?_))
      ((Law.pr_or_le ..).trans (add_le_add le_rfl (near P)))
    have gain := mul_le_mul_of_nonneg_left (better (isEdges_val distinct _ k) found.1 found.2 (by simpa using room))
      (Nat.cast_nonneg 3)
    rw [← mul_assoc, ← Nat.cast_mul, ← eL, mul_comm (L p : ℝ), ← div_le_iff₀ Lreal, mul_div_assoc,
      Nat.cast_ofNat] at gain
    have above {x y ε : ℝ} (_ : 0 < ε) (_ : 3 * ε ≤ y - 1 / 2) (_ : -ε ≤ x - y) : 1 / 2 + ε < x := by linarith
    exact or_iff_not_imp_right.2 fun accurate =>
      (passes ..).2 (above (one_div_pos.2 Lreal) gain (abs_le.1 (not_lt.1 accurate)).1)
  · refine (near fun _ => Q).mono fun ω h => lt_of_lt_of_le ?_ (le_abs_self _)
    rw [pr_unif_prod (Ξ := Edges distinct _ k)]
    simp only [pr_trial, sub_self, mul_zero, zero_div, zero_add, Law.ex_const]
    exact lt_sub_iff_add_lt'.2 ((passes ..).1 h)

/-- **Whoever finds the key can distinguish.** -/
theorem Achievable.distinguishes {distinct : Bool} {d : ℕ} {T : ℕ → ℕ} (h : Achievable k d T (·.FindsKey P distinct d))
    (reads : Reads P) (two : 2 ≤ d) : Achievable k d T (·.Distinguishes P Q distinct) := fun c => by
  obtain ⟨S, K, solves⟩ := h (c + 1)
  obtain ⟨G, distinguisher⟩ := Solver.exists_distinguisher Q reads
  obtain ⟨S', decides⟩ := distinguisher S ((PTime.const 2).mulNat (ptime_runRoot d)) (ptime_runRoot d)
  obtain ⟨u₁, root⟩ := exists_linear_le_root (c + 1 + 2 * (k + 1)) (show 0 < d by omega)
  refine ⟨S', K + (36 * (G * (4 * (k + 1)) ^ k) ^ 2 + 1), fun u₀ => ?_⟩
  obtain ⟨u, large, good⟩ := solves (u₀ + u₁ + 1)
  refine ⟨u, by omega, fun B enough => ?_⟩
  obtain ⟨count, wins⟩ := good B enough
  obtain ⟨count', tests⟩ := decides (u, B)
  have big := root u (by omega)
  have square := root_mul_root_le two u k
  have pos := Nat.two_pow_pos (u / d)
  dsimp only [Solver.FindsKey] at count' tests wins
  generalize 2 ^ (u / d) = q at count count' tests big square pos wins ⊢
  rw [add_mul] at big
  constructor
  · have power {i} (h : i ≤ 2 * k + 5) : q ^ i ≤ 2 ^ u * q ^ (2 * k + 5) :=
      (Nat.pow_le_pow_right pos h).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos u))
    rw [count', show 2 * ((k + 1) * (2 * q)) = 4 * (k + 1) * q by ring, mul_pow _ q, add_mul K, add_mul (36 * _) 1,
      one_mul]
    generalize (4 * (k + 1)) ^ k = y
    exact add_le_add count (add_le_add ((Nat.mul_le_mul_left _ (show q + 1 ≤ 2 * q by omega)).trans
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (power (i := k * 2 + 1) (by omega)))))
      (power (Nat.zero_le _)))
  obtain ⟨real, fair⟩ := tests distinct (by omega) (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right q
    ((Nat.le_mul_of_pos_right (2 * (k + 1)) u.succ_pos).trans ((Nat.le_add_left ..).trans big))).trans square))
  have tiny := one_div_two_pow_le ((Nat.mul_le_mul_left (c + 1) u.le_succ).trans ((Nat.le_add_right ..).trans big))
  have half :=
    mul_one_div_two_pow_le (X := 2) (x := 1) (a := c * u) (b := (c + 1) * u) le_rfl (by rw [add_one_mul]; omega)
  have combine {a f s δ ε t : ℝ} (_ : s ≤ a + t) (_ : f ≤ t) (_ : 1 - δ ≤ s) (_ : t ≤ δ) (_ : 2 * δ ≤ ε) (_ : 0 < δ) :
      1 - ε ≤ a ∧ f ≤ ε := ⟨by linarith, by linarith⟩
  exact combine real fair wins tiny (by rwa [Nat.cast_ofNat] at half) (by positivity)

end NoAdvice
