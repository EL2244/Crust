import Vrf.Math.Edges.Main
import Vrf.Math.Streams.Weight
import Common.Tools.GaussMass
/-! # Witnesses, pins and controls for the walk by edges -/
noncomputable section
namespace Vrf.Math.Edges.Witness
open Classical Finset Common
open scoped ENNReal

/-- Triples of integers with `S = 4`. The first two entries are the coordinates. -/
def solid : Space (ℤ × ℤ × ℤ) 2 where
  S := 4
  ip x y := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2
  c := ![.fst _ _, (AddMonoidHom.fst _ _).comp (.snd _ _)]
  pos := by norm_num
  add x y z := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  symm x y := by ring
  summable := by
    have s := summable_wt (S := 4) (by norm_num) one_pos 0
    have p (n : ℤ) : 0 ≤ wt 4 1 0 n := (wt_pos n).le
    refine (s.mul_of_nonneg (s.mul_of_nonneg s p p) p fun x => mul_nonneg (p _) (p _)).congr fun x => ?_
    simp only [wt, ← Real.exp_add]; congr 1; ring
instance : Nonempty (Space (ℤ × ℤ × ℤ) 2) := ⟨solid⟩
/-- Two moves that are not orthogonal, for `s = 1` and for `s = -1`. -/
def slant (s : ℤ) : Fin 2 → ℤ × ℤ × ℤ := ![(1, 0, 1), (0, 1, s)]

/-- Two different pairs of moves meet the premises in one space. -/
theorem solid_moves : solid.Moves (slant 1) 2 (1 + 1 / 2 ^ 8) ∧ solid.Moves (slant (-1)) 2 (1 + 1 / 2 ^ 8) ∧ slant 1 ≠ slant (-1) := by
  have r := room8 (S := 4) two_pos (by norm_num)
  refine ⟨⟨two_pos, fun j => ?_, fun i j => ?_, r⟩, ⟨two_pos, fun j => ?_, fun i j => ?_, r⟩, by decide⟩
  · fin_cases j <;> norm_num [solid, slant]
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases j <;> norm_num [solid, slant]
  · fin_cases i <;> fin_cases j <;> rfl

/-- On the integers the start is note 000001's discrete Gaussian, given that it is even. -/
theorem toy_start : toy.start = Common.given (gauss √2) Even := by
  have h : √2 ≠ 0 := by positivity
  have z : (gauss √2).toOuterMeasure {x | Even x} ≠ 0 := event_ne_zero_iff.2 ⟨0, Even.zero, Gauss.mem_support_gauss h 0 0⟩
  refine Streams.eq_of_scaled (f := fun y => if Even y then .ofReal (toy.ρ y) else 0) (k := .ofReal toy.evenMass⁻¹)
    (k' := .ofReal (Gauss.theta √2 0)⁻¹ * ((gauss √2).toOuterMeasure {x | Even x})⁻¹) (fun y => ?_) fun y => ?_
  · rw [toy.start_apply, if_congr (show (∀ j, Even (toy.c j y)) ↔ Even y from ⟨fun a => a 0, fun a _ => a⟩) rfl rfl]
    split_ifs
    · rw [← ENNReal.ofReal_mul (inv_pos.2 toy.evenMass_pos).le, div_eq_inv_mul]
    · simp
  · have e : Gauss.rho √2 (y - 0) = toy.ρ y := by
      rw [Gauss.rho, Real.sq_sqrt two_pos.le, Space.ρ]; congr 2; simp [toy, sq]
    rw [given_apply z, Gauss.gauss_apply h, e]
    split_ifs
    · rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 (Gauss.theta_pos' h 0)).le]; ring
    · simp
/-- The chances of the exact step, and the parts of an attempt. -/
theorem step_pin {G : Type} [AddCommGroup G] {T : ℕ} {X : Space G T} {v N μ} (h : X.Moves v N μ) :
    (∀ I, exact X.S N μ I 1 = .ofReal (up X.S N I / μ) ∧ exact X.S N μ I (-1) = .ofReal (down X.S N I / μ)) ∧
    ∀ mask, X.attempt v N μ mask = X.start.bind fun y => (unif (Fin T → Bool)).bind fun b =>
      (X.exactWalk v N μ (fun j => xor (b j) (mask y j)) y).map (Option.map (fun j => xor (b j) (mask y j), ·)) :=
  ⟨h.exact_apply line, fun _ => rfl⟩

/-- A precise rule has a choice only near the two thresholds. -/
theorem forced {S N μ I η : ℝ} {M : ℕ} {r : Fin M → SignType} (h : Precise S N μ I η M r) (k : Fin M) :
    let u := k * μ / M; let a := awayCut S N I; let b := backCut S N I
    (u + 2 * η < a → r k = if 0 ≤ I then 1 else -1) ∧ (a + 2 * η ≤ u → u + 3 * η < a + b → r k = if 0 ≤ I then -1 else 1) ∧
    (a + 2 * η ≤ u → a + b + 3 * η ≤ u → r k = 0) := by
  obtain ⟨u, a, b, hu, ha, hb, e⟩ := h k
  rw [abs_le] at hu ha hb
  rw [e, decision]
  exact ⟨fun _ => if_pos (by linarith), fun _ _ => by rw [if_neg (by linarith), if_pos (by linarith)],
    fun _ _ => by rw [if_neg (by linarith), if_neg (by linarith)]⟩
/-- At `S = 2`, `N = 1`, `μ = 2`, `I = 0` both edges are about 1/2, and three of eight coins have each one answer. -/
theorem forced_toy {r : Fin 8 → SignType} (h : Precise 2 1 2 0 (1 / 100) 8 r) : r 1 = 1 ∧ r 3 = -1 ∧ r 5 = 0 := by
  have p := abs_le.1 ((parity 2 1 0 1.5603791612 two_pos one_pos (by norm_num) (by norm_num)).trans numbers.2)
  have e : back 2 1 0 = away 2 1 0 := by rw [back_eq, away_eq]; simp
  obtain ⟨a, b, c, -⟩ := cut 2 1 0 two_pos one_pos
  have a := abs_le.1 (a.trans (c (by norm_num)))
  have b := abs_le.1 (b.trans (c (by norm_num)))
  refine ⟨((forced h 1).1 ?_).trans (if_pos le_rfl), ((forced h 3).2.1 ?_ ?_).trans (if_pos le_rfl), (forced h 5).2.2 ?_ ?_⟩ <;>
    simp only [Fin.coe_ofNat_eq_mod] <;> norm_num at * <;> linarith
/-- The rule that rounds both sums down to a multiple of `η`. -/
def rounded (S N μ η : ℝ) (M : ℕ) (I : ℝ) (k : Fin M) : SignType :=
  decision I (k * μ / M) (⌊awayCut S N I / η⌋ * η) (⌊backCut S N I / η⌋ * η)
theorem precise_rounded (S N μ I : ℝ) {η : ℝ} (h : 0 < η) (M : ℕ) : Precise S N μ I η M (rounded S N μ η M I) := by
  have f (x : ℝ) : |⌊x / η⌋ * η - x| ≤ η := by
    have := (le_div_iff₀ h).1 (Int.floor_le (x / η))
    have := (div_lt_iff₀ h).1 (Int.lt_floor_add_one (x / η))
    rw [abs_le]; constructor <;> linarith
  exact fun _ => ⟨_, _, _, by simpa using h.le, f _, f _, rfl⟩
/-- With coins of 16 bytes and sums rounded to 2^-114, the walk in the space of triples is within 2^-110 of the exact one. -/
theorem solid_close (bits y) : statDist ((unif (Fin 2 → Fin (2 ^ 128))).map (walkOn (slant 1)
    (fun j y => rounded 4 2 (1 + 1 / 2 ^ 8) (1 / 2 ^ 114) _ (solid.ip y (slant 1 j))) bits y))
    (solid.exactWalk (slant 1) 2 (1 + 1 / 2 ^ 8) bits y) ≤ 1 / 2 ^ 110 := by
  refine (walkOn_close solid solid_moves.1 (fun _ _ => precise_rounded _ _ _ _ (by positivity) _) bits y).trans ?_
  have c := (cut 4 2 0 (by norm_num) two_pos).2.2.1 (by norm_num)
  have n : (#{j | bits j = true} : ℝ) ≤ 2 := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine (mul_le_mul_of_nonneg_right n (by positivity)).trans ?_
  change 2 * (_ + _ + 3 * Real.exp (-(575 * 2) / (2 * 4))) ≤ _
  push_cast; linarith
/-- On a narrow line one edge alone passes 1, so the premise on the variance cannot be dropped. -/
theorem needs_room : 1.7 ≤ back (1 / 2) 1 (-1) := by
  have a := tail_step (S := 1 / 2) (by norm_num) one_pos (-1)
  have b := tail_step (S := 1 / 2) (by norm_num) one_pos 0
  have c := tail_nonneg (S := 1 / 2) (I := 0 + 1) (by norm_num) one_pos (by norm_num)
  have e : wt (1 / 2) 1 (-1) 1 = Real.exp 1 := by rw [wt]; norm_num
  have e' : wt (1 / 2) 1 0 1 = (Real.exp 1)⁻¹ := by rw [wt, ← Real.exp_neg]; norm_num
  have := Real.exp_one_gt_d9
  rw [back_eq, if_pos (by norm_num), abs_neg, abs_one, a, neg_add_cancel, b, e, e', mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (by positivity)]
  linarith
end Vrf.Math.Edges.Witness
