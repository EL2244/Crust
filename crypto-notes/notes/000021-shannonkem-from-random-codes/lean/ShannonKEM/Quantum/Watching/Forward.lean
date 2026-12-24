import ShannonKEM.Quantum.Watching.Strengths
/-!
# One-way to hiding in a forward run

A general attacker cannot be run backwards. Her advantage is still at most about `ln Q` times the
square root of the probability that she is caught. Between two neighboring strengths, the squared
distance of her final states is at most 1.6% of the two probabilities of a detection.
-/
namespace ShannonKEM.KEM.Watching
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q In : Type} [Fintype Q] [DecidableEq Q] {c x X e : ℝ}

/-- If the squared distance of two states is at most `x` times what has been detected so far, then after
the factors `t` and `t'` it is at most `x + e` times what has been detected. -/
def StayClose (t t' e : ℝ) : Prop := ∀ x a b : ℝ, 361 / 23800 ≤ x →
  (t * a - t' * b) ^ 2 / (x + e) ≤ (a - b) ^ 2 / x + ((1 - t ^ 2) * a ^ 2 + (1 - t' ^ 2) * b ^ 2)

theorem Neighbors.stayClose {t t' : ℝ} (h : Neighbors t t') : StayClose t t' 0 := fun x a b hx => by
  have x0 : 0 < x := by linarith
  have removed : 0 ≤ (1 - t ^ 2) * a ^ 2 + (1 - t' ^ 2) * b ^ 2 := by linarith [h.gap a b, h.gap (-a) b]
  rw [add_zero, div_le_iff₀ x0, add_mul, div_mul_cancel₀ _ x0.ne']
  linarith [h.overlap a b, mul_le_mul_of_nonneg_left hx removed]

theorem stayClose_one {t : ℝ} (h : (0 ≤ t ∧ t ≤ 1) ∧ 1 - t ≤ e) : StayClose t 1 e := fun x a b hx => by
  have x0 : 0 < x := by linarith
  have e0 : 0 ≤ e := by linarith [h.1.2, h.2]
  have moved := mul_le_mul_of_nonneg_right (faint h) (sq_nonneg a)
  have removed := mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) h.1.1 h.1.2)) (sq_nonneg a)
  have cancel := div_mul_cancel₀ ((a - b) ^ 2) x0.ne'
  have cross := two_mul_le_of_sq_le (p := (b - a) * ((1 - t) * a)) (a := e * ((a - b) ^ 2 / x))
    (by positivity) (mul_nonneg x0.le removed) (by
      linarith [mul_le_mul_of_nonneg_left moved (sq_nonneg (a - b)),
        congrArg (· * (e * ((1 - t ^ 2) * a ^ 2))) cancel])
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem normSq_damp_sub_le {t t' : Bits Q → ℝ} (h : ∀ y, StayClose (t y) (t' y) e) (hx : 361 / 23800 ≤ x)
    (ψ φ : Ket (Bits Q)) :
    normSq (damp t ψ - damp t' φ) / (x + e) ≤ normSq (ψ - φ) / x + (detected t ψ + detected t' φ) := by
  simp only [normSq, detected, Finset.sum_div, ← Finset.sum_add_distrib, norm_sq_parts]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [damp, Pi.sub_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, add_div]
  linarith [h y x (ψ y).re (φ y).re hx, h y x (ψ y).im (φ y).im hx]

private theorem sq_sub_le_normSq (ψ φ : Ket (Bits Q)) : (‖ψ‖₂ - ‖φ‖₂) ^ 2 ≤ normSq (ψ - φ) := by
  rw [← norm₂_sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm₂_sub_le ψ φ) 2

/-- Close states give close results. -/
private theorem result_sub_le (c0 : 0 < c) (x0 : 0 < x) {f : ℝ} (hf : |f| ≤ 1 / 2) (ψ φ : Ket (Bits Q)) :
    normSq ψ * f - normSq φ * f ≤ x / (8 * c) * (normSq ψ + normSq φ) + c * (normSq (ψ - φ) / x) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sq_sub_le_normSq ψ φ) x0.le) c0.le))
  rw [← norm₂_sq ψ, ← norm₂_sq φ]
  generalize ‖ψ‖₂ = u, ‖φ‖₂ = v
  have small : f ^ 2 ≤ (1 / 2) ^ 2 := sq_abs f ▸ pow_le_pow_left₀ (abs_nonneg f) hf 2
  refine le_trans (by linarith)
    (two_mul_le_of_sq_le (p := f * (u ^ 2 - v ^ 2) / 2) (by positivity) (by positivity) ?_)
  calc _ ≤ (u ^ 2 + v ^ 2) * (u - v) ^ 2 / 8 := by
        linarith [mul_le_mul_of_nonneg_right small (sq_nonneg (u ^ 2 - v ^ 2)), sq_nonneg ((u - v) ^ 2)]
    _ = _ := by field_simp

/-- Two runs whose states stay close have close results, up to `c` times their detections. -/
theorem watched_sub_le (O : I.Oracles) {S S' : I.QuerySet} {z z' : ℝ} {f : State W → ℝ}
    (hz : 0 ≤ z ∧ z ≤ 1) (hz' : 0 ≤ z' ∧ z' ≤ 1) (e0 : 0 ≤ e)
    (close : ∀ n (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) → Q) y,
      StayClose (passing z (S I.hash) registers y) (passing z' (S' I.hash) registers y) (n * e))
    (hc : 1 ≤ c) (hX : X ≤ 1) (hf : ∀ s, |f s| ≤ 1 / 2) (l : List (Instruction I W Q)) (s : State W)
    (ψ φ : Ket (Bits Q)) (hx : 361 / 23800 ≤ x)
    (room : x + ((l.map Instruction.queryCount).sum : ℕ) * e ≤ X) :
    watched O S S z (-c) f l s ψ - watched O S' S' z' c f l s φ ≤
      X / (8 * c) * (normSq ψ + normSq φ) + c * (normSq (ψ - φ) / x) := by
  have c0 : 0 < c := by linarith
  induction l generalizing s ψ φ x with
  | nil =>
    exact (result_sub_le c0 (by linarith) (hf s) ψ φ).trans (add_le_add (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by simpa using room) (by positivity))
      (add_nonneg (normSq_nonneg ψ) (normSq_nonneg φ))) le_rfl)
  | cons i l ih =>
    have x0 : 0 < x := by linarith
    have xX : x ≤ X := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) e0)).trans room
    have weight : 0 ≤ X / (8 * c) := div_nonneg (by linarith) (by positivity)
    cases i with
      simp only [watched, List.map_cons, List.sum_cons, Instruction.queryCount, zero_add] at room ⊢
    | classical step =>
      -- If either run ends here, its detection pays for whatever the other one does.
      have up := (watched_between (prize := -c) (a := -c) (b := 1 / 2) O S l (step.run O s) ψ hz
        (fun s => ⟨by linarith [abs_le.1 (hf s)], (abs_le.1 (hf s)).2⟩) ⟨le_rfl, by linarith⟩).2
      have down := (watched_between (prize := c) (a := -(1 / 2)) (b := c) O S' l (step.run O s) φ hz'
        (fun s => ⟨(abs_le.1 (hf s)).1, by linarith [abs_le.1 (hf s)]⟩) ⟨by linarith, le_rfl⟩).1
      have scale (χ : Ket (Bits Q)) : 0 ≤ normSq χ ∧ normSq χ ≤ c * normSq χ :=
        ⟨normSq_nonneg χ, le_mul_of_one_le_left (normSq_nonneg χ) hc⟩
      have far : normSq (ψ - φ) ≤ c * (normSq (ψ - φ) / x) :=
        ((le_div_iff₀ x0).2 (mul_le_of_le_one_right (normSq_nonneg _) (xX.trans hX))).trans
          (le_mul_of_one_le_left (div_nonneg (normSq_nonneg _) x0.le) hc)
      have slack := mul_nonneg weight (add_nonneg (normSq_nonneg ψ) (normSq_nonneg φ))
      have next := ih (step.run O s) ψ φ hx room
      split_ifs <;>
        linarith [scale ψ, scale φ, normSq_nonneg (ψ - φ), sq_sub_le_normSq ψ φ, norm₂_sq ψ, norm₂_sq φ,
          sq_nonneg (2 * ‖ψ‖₂ - ‖φ‖₂), sq_nonneg (‖ψ‖₂ - 2 * ‖φ‖₂)]
    | gates layer _ =>
      have U := actsUnitarily_applyGates (Q := Q) s.wires layer
      exact (ih _ _ _ hx room).trans_eq (by rw [← U.map_sub, U.normSq_eq, U.normSq_eq, U.normSq_eq])
    | rename w a b =>
      have U := actsUnitarily_applyRename (s.wires w) a b
      exact (ih _ _ _ hx room).trans_eq (by rw [← U.map_sub, U.normSq_eq, U.normSq_eq, U.normSq_eq])
    | queries n registers =>
      have U := actsUnitarily_applyQueries (O I.hash) registers
      have next := ih (x := x + n * e) s
        (applyQueries (O I.hash) registers (damp (passing z (S I.hash) registers) ψ))
        (applyQueries (O I.hash) registers (damp (passing z' (S' I.hash) registers) φ))
        (hx.trans (le_add_of_nonneg_right (by positivity))) (by rw [Nat.cast_add] at room; linarith)
      rw [← U.map_sub, U.normSq_eq, U.normSq_eq, U.normSq_eq, normSq_damp, normSq_damp] at next
      have now := mul_le_mul_of_nonneg_left (normSq_damp_sub_le (close n registers) hx ψ φ) c0.le
      have lost := mul_nonneg weight (add_nonneg
        (detected_nonneg hz (S I.hash) registers ψ) (detected_nonneg hz' (S' I.hash) registers φ))
      linarith
    | measure n q outcomes =>
      rw [← sum_normSq_collapse q ψ, ← sum_normSq_collapse q φ, ← sum_normSq_collapse q (ψ - φ),
        Finset.sum_div]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, collapse_sub]
      exact Finset.sum_le_sum fun _ _ => ih _ _ _ hx room
    | restart =>
      refine (ih _ _ _ hx room).trans ?_
      rw [← sub_smul, ← Complex.ofReal_sub]
      simp only [normSq_restart, norm₂_sq]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sq_sub_le_normSq ψ φ) x0.le) c0.le)

/-- The advantage on one pair, in terms of the detections at all strengths. -/
theorem Pair.advantage_le_forward {E : QuantumProgram I In Unit} {r : Resources} (hE : E.Within r)
    (hc : 1 ≤ c) {J : ℕ} (weak : r.queries * (1 - strength J) ≤ 1 / 16) (w : Pair I In) :
    w.advantage E ≤ ∑ j ∈ Finset.range J,
        (4 * (361 / 23800 / (8 * c)) +
          2 * c * (w.detection E (strength j) + w.detection E (strength (j + 1)))) +
      (4 * (39 / 500 / (8 * c)) + 2 * c * w.detection E (strength J)) := by
  obtain ⟨input, O, O', S, agree⟩ := w
  let f (s : State (In ⊕ E.Wire)) : ℝ := (if s.wires ∘ E.output = fun _ => 1 then 1 else 0) + -(1 / 2)
  let result (O S z) := watched O S S z 0 f E.instructions (.start input) zeroState
  have step (O) {S S' : I.QuerySet} {z z' e X : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (hz' : 0 ≤ z' ∧ z' ≤ 1) (e0 : 0 ≤ e)
      (close : ∀ n (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) → E.Qubit) y,
        StayClose (passing z (S I.hash) registers y) (passing z' (S' I.hash) registers y) (n * e))
      (hX : X ≤ 1) (room : 361 / 23800 + r.queries * e ≤ X) :
      |result O S z - result O S' z'| ≤
        2 * (X / (8 * c)) + c * (caught E z O S S input + caught E z' O S' S' input) := by
    have side (σ : ℝ) (hσ : |σ| = 1) := watched_sub_le O (f := fun s => σ * f s) hz hz' e0 close hc hX
      (fun s => by rw [abs_mul, hσ, one_mul, abs_le]; dsimp only [f]; split_ifs <;> norm_num)
      E.instructions (.start input) zeroState zeroState le_rfl
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hE.queries e0)).trans room)
    have up := side 1 (by simp)
    have down := side (-1) (by simp)
    rw [watched_linear O S, watched_linear O S', sub_self, normSq_zero, normSq_zeroState, zero_div]
      at up down
    exact abs_sub_le_iff.2 ⟨by unfold result caught; linarith, by unfold result caught; linarith⟩
  have next (O j) := abs_le.1 <| step O (S := S) (S' := S) (X := 361 / 23800) (strength_mem j)
    (strength_mem (j + 1)) le_rfl
    (fun _ _ _ => by rw [mul_zero]; exact ((neighbors_strength j).pow _).stayClose) (by norm_num) (by simp)
  have last (O) : |result O S (strength J) - (E.accepts O input - 1 / 2)| ≤
      2 * (39 / 500 / (8 * c)) + c * caught E (strength J) O S S input := by
    have last := step O (S := S) (S' := noQuery) (X := 39 / 500) (strength_mem J) ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.2 (strength_mem J).2)
      (fun _ _ _ => by rw [passing_empty]; exact stayClose_one (passing_between (strength_mem J) ..))
      (by norm_num) (by linarith)
    have unseen : caught E 1 O noQuery noQuery input = 0 := by
      rw [caught, watched_noQuery, mean_const, mul_zero]
    have plain : result O noQuery 1 = E.accepts O input - 1 / 2 := by
      simp only [result, f, watched_noQuery, mean_add, mean_const, normSq_zeroState, one_mul,
        QuantumProgram.accepts, QuantumProgram.prob, sub_eq_add_neg]
      congr; funext s; congr
    rwa [unseen, plain, add_zero] at last
  -- The difference between the two oracles is 0 under full measurements, and grows step by step.
  let u j := result O S (strength j) - result O' S (strength j)
  have first : u 0 = 0 := sub_eq_zero.2 (by rw [strength_zero]; exact watched_zero_congr S S _ _ _ agree)
  refine le_trans ?_ (add_le_add (telescope (u := u) (fun j => ?_) J) le_rfl) <;>
    simp only [Pair.advantage, Pair.detection] <;> rw [abs_le]
  · have := abs_le.1 (le_refl |u 0 - u J|)
    constructor <;> linarith [abs_le.1 (last O), abs_le.1 (last O'), show u J = _ - _ from rfl]
  · unfold u
    constructor <;> linarith [next O j, next O' j]

/-- **One-way to hiding in a forward run.** If a program with `2 ^ y` queries is caught with probability at
most `s²`, then its advantage is at most about `ln (2 ^ y) · s`. -/
theorem one_way_to_hiding {E : QuantumProgram I In Unit} {r : Resources} (hE : E.Within r) {y : ℕ}
    (few : r.queries ≤ 2 ^ y) {μ : Law (Pair I In)} {s : ℝ} (s0 : 0 < s) (small : s ≤ 1 / 23)
    (rare : RarelyCaught E μ (s ^ 2)) : μ.ex (Pair.advantage E) ≤ (7 / 10 * y + 9 / 2) * s := by
  have weak : r.queries * (1 - strength (2 * (y + 5))) ≤ 1 / 16 :=
    (mul_le_mul few (one_sub_strength _) (sub_nonneg.2 (strength_mem _).2) (by positivity)).trans_eq
      (by rw [pow_add]; field_simp; norm_num)
  refine (μ.ex_mono (Pair.advantage_le_forward hE (c := 1 / (23 * s))
    ((one_le_div (by positivity)).2 (by linarith)) weak)).trans ?_
  have distance (X : ℝ) : 4 * (X / (8 * (1 / (23 * s)))) = 23 / 2 * X * s := by field_simp; ring
  have detection (j) : 2 * (1 / (23 * s)) * μ.ex (Pair.detection E (strength j)) ≤ 2 / 23 * s :=
    (mul_le_mul_of_nonneg_left (rare _ (strength_mem j)) (by positivity)).trans_eq (by field_simp)
  simp only [distance, Law.ex_add, Law.ex_sum, Law.ex_const_mul, Law.ex_const]
  refine (add_le_add (Finset.sum_le_sum (g := fun _ => 349 / 1000 * s) fun j _ => ?_) le_rfl).trans ?_
  · linarith [detection j, detection (j + 1)]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [detection (2 * (y + 5)), mul_nonneg (Nat.cast_nonneg y) s0.le]

end ShannonKEM.KEM.Watching
