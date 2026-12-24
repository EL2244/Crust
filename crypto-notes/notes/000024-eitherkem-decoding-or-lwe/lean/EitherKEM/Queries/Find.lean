import EitherKEM.Queries.Punctured
/-!
# One-way to hiding, with the query depth of one phase (Lemmas 11.1 and 11.2)

We compare the punctured run with the ordinary run. Within a phase, the checks move the two states apart by at most the
sum of the lengths of the parts that they remove. Across phases, squared distances add up. The paper shows this with a
tree of transcripts. Here the same calculation is one induction over the instructions.

To avoid square roots, the bound `√π ≤ √π' + √(Δ p)` is proved in the linear form `t (1 - t) π ≤ t π' + Δ p`, for all
`t ≥ 0`. That form can be averaged, and the best `t` is chosen at the very end.
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bits)
variable {I : QuantumInterface} {W Q In Ω ι : Type}

namespace Punctured

/-! ## The distance between the two runs -/

section
variable [Fintype ι] {Δ d : ℕ} {c : ℝ} {φ φ' ψ : Ket ι}

/-- The punctured run has the state `φ`. The ordinary run has the state `c ψ`, where `φ` and `ψ` were equal at the start
of this phase, `d` rounds of queries ago. For `d = Δ` this is their squared distance. The factor `Δ / d` anticipates the
remaining rounds, by the Cauchy–Schwarz inequality. -/
def gap (Δ d : ℕ) (c : ℝ) (φ ψ : Ket ι) : ℝ := (1 - c) * (normSq φ - c * normSq ψ) + c * (Δ / d * normSq (φ - ψ))

theorem sq_le_gap (hc : 0 ≤ c) (within : d ≤ Δ) (fresh : d = 0 → φ = ψ) : (‖φ‖₂ - c * ‖ψ‖₂) ^ 2 ≤ gap Δ d c φ ψ := by
  have lengths : (‖φ‖₂ - ‖ψ‖₂) ^ 2 ≤ normSq (φ - ψ) := by
    rw [← norm₂_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm₂_sub_le φ ψ) 2
  have anticipates : normSq (φ - ψ) ≤ Δ / d * normSq (φ - ψ) := by
    rcases Nat.eq_zero_or_pos d with zero | pos
    · simp [fresh zero]
    · exact le_mul_of_one_le_left (normSq_nonneg _) ((one_le_div (Nat.cast_pos.2 pos)).2 (Nat.cast_le.2 within))
  rw [gap, ← norm₂_sq φ, ← norm₂_sq ψ]
  linarith [mul_le_mul_of_nonneg_left (lengths.trans anticipates) hc]

/-- A round of checks widens the gap by at most `Δ` times the probability of a stop. -/
theorem gap_succ_le (hc : 0 ≤ c) (hc' : c ≤ 1) (fresh : d = 0 → φ = ψ) (shorter : normSq φ' ≤ normSq φ) :
    gap Δ (d + 1) c φ' ψ ≤ gap Δ d c φ ψ + Δ * normSq (φ' - φ) := by
  have cauchy_schwarz : normSq (φ' - ψ) / (d + 1) ≤ normSq (φ - ψ) / d + normSq (φ' - φ) := by
    rcases Nat.eq_zero_or_pos d with zero | pos
    · simp [zero, fresh zero]
    have pos : (0 : ℝ) < d := Nat.cast_pos.2 pos
    obtain ⟨e, mean⟩ : ∃ e : ℝ, ‖φ - ψ‖₂ = d * e := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
    have triangle := pow_le_pow_left₀ (norm₂_nonneg _) (norm₂_triangle φ' φ ψ) 2
    rw [mean] at triangle
    rw [← norm₂_sq, ← norm₂_sq, ← norm₂_sq, mean, show (d * e) ^ 2 / d = d * e ^ 2 by field_simp,
      div_le_iff₀ (by positivity)]
    linarith [mul_nonneg pos.le (sq_nonneg (e - ‖φ' - φ‖₂))]
  have Δ0 := Nat.cast_nonneg (α := ℝ) Δ
  simp only [gap, Nat.cast_succ, div_mul_eq_mul_div, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left shorter (sub_nonneg.2 hc'),
    mul_le_mul_of_nonneg_left cauchy_schwarz (mul_nonneg hc Δ0),
    mul_le_mul_of_nonneg_right hc' (mul_nonneg Δ0 (normSq_nonneg (φ' - φ)))]

/-- **The step of Lemma 11.1.** A new phase starts with the lengths `u` and `w`. We shorten the second to `min u w`,
which we write as `c u`. -/
theorem exists_shorter {u w : ℝ} (hw : 0 ≤ w) :
    ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ (c * u) ^ 2 ≤ w ^ 2 ∧ (u - c * u) ^ 2 ≤ (u - w) ^ 2 := by
  rcases le_or_gt u 0 with zero | pos
  · exact ⟨0, le_rfl, zero_le_one, by nlinarith, by nlinarith⟩
  rcases le_total u w with shorter | longer
  · exact ⟨1, zero_le_one, le_rfl, by nlinarith, by nlinarith [sq_nonneg (u - w)]⟩
  · exact ⟨w / u, by positivity, (div_le_one pos).2 longer, by simp [div_mul_cancel₀ w pos.ne']⟩

end

/-! ## The induction -/

/-- Counts the instructions that make queries in superposition. -/
abbrev rounds (i : Instruction I W Q) : ℕ := min 1 (Count.superpositions i)

theorem le_longestPhase (l : List (Instruction I W Q)) (d : ℕ) : d ≤ longestPhase rounds d l := by
  induction l generalizing d with
  | nil => exact le_rfl
  | cons i l ih =>
    cases i with
    | restart => exact le_max_left ..
    | _ => exact (Nat.le_add_right ..).trans (ih _)

/-- Counts the stops at measurements. -/
def atMeasurement (q : Stop I) : ℝ := if q.superposed then 1 else 0

theorem atMeasurement_nonneg (q : Stop I) : 0 ≤ atMeasurement q := by
  unfold atMeasurement
  split_ifs <;> norm_num

variable [Fintype Q] [DecidableEq Q] (O : I.Oracles) (Y : Stop I → Prop)

/-- A round of checks removes a part of the state, whose squared length is the probability of a stop. -/
theorem round_of_checks (s : State W) {i : Instruction I W Q} (quantum : Count.superpositions i ≠ 0)
    (φ : Ket (Bits Q)) :
    normSq (passed Y s i φ) ≤ normSq φ ∧ normSq (passed Y s i φ - φ) = caught Y atMeasurement s i φ := by
  refine ⟨normSq_le_of_norm_le fun z => ?_, Finset.sum_congr rfl fun z _ => ?_⟩ <;>
    obtain ⟨stop, -⟩ | ⟨q, mem, -, stop⟩ := check_cases Y s i z
  iterate 3 simp [passed, stop]
  simp [passed, stop, atMeasurement, (superposed_iff mem).2 quantum]

/-- The gaps of the branches add up to no more than the gap before. -/
theorem sum_gap_le {Δ d : ℕ} {c : ℝ} (hc : 0 ≤ c) (s : State W) (i : Instruction I W Q) (φ ψ : Ket (Bits Q)) :
    ∑ x, gap Δ d c (nextKet O s φ i x) (nextKet O s ψ i x) ≤ gap Δ d c φ ψ := by
  simp only [gap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_normSq_nextKet]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_normSq_nextKet_sub_le O s φ ψ i) (by positivity)) hc)

/-- **Steps 2 and 3 of Lemma 11.2.** An output is hardly more likely in the punctured run than in the ordinary one. -/
theorem punctured_le_mean {f : State W → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) {t : ℝ} (ht : 0 ≤ t) {Δ : ℕ}
    (l : List (Instruction I W Q)) (s : State W) {φ ψ : Ket (Bits Q)} {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (fresh : d = 0 → φ = ψ) (shallow : longestPhase rounds d l ≤ Δ) :
    t * (1 - t) * punctured O Y f (fun _ => 0) l s φ ≤
      t * c ^ 2 * mean O f l s ψ + gap Δ d c φ ψ + Δ * punctured O Y (fun _ => 0) atMeasurement l s φ := by
  have Δ0 := Nat.cast_nonneg (α := ℝ) Δ
  have mean0 (l : List (Instruction I W Q)) (s ψ) := mul_nonneg ht (mean_nonneg O l s ψ fun s => (hf s).1)
  induction l generalizing s φ ψ d c with
  | nil =>
    have close := sq_le_gap (d := d) hc shallow fresh
    simp only [punctured, mean_nil, ← norm₂_sq]
    have squares := add_nonneg (mul_nonneg ht (sq_nonneg (‖φ‖₂ - c * ‖ψ‖₂))) (sq_nonneg (t * ‖φ‖₂ - (‖φ‖₂ - c * ‖ψ‖₂)))
    linarith [mul_nonneg (hf s).1 squares, mul_nonneg (sub_nonneg.2 (hf s).2) (sq_nonneg (‖φ‖₂ - c * ‖ψ‖₂))]
  | cons i l ih =>
    have close := sq_le_gap hc ((le_longestPhase _ d).trans shallow) fresh
    have uncounted : caught Y (fun _ => 0) s i φ = 0 :=
      Finset.sum_eq_zero fun z _ => by cases check Y s i z <;> exact mul_zero _
    have stops := mul_nonneg Δ0 (caught_nonneg Y s φ atMeasurement_nonneg i)
    rw [punctured, punctured, uncounted, zero_add]
    by_cases restart : i = .restart
    · -- A new phase begins.
      subst restart
      obtain ⟨c', c0, c1, shorter, closer⟩ := exists_shorter (u := ‖φ‖₂) (mul_nonneg hc (norm₂_nonneg ψ))
      let φ' : Ket (Bits Q) := ((‖φ‖₂ : ℝ) : ℂ) • zeroState
      have branch (f w) : ∑ x, punctured O Y f w l (nextState O s .restart x)
          (nextKet O s (passed Y s .restart φ) .restart x) = punctured O Y f w l s φ' := sum_one_outcome _
      have next := ih s (φ := φ') (ψ := φ') (d := 0) c0 c1 (fun _ => rfl) ((le_max_right _ _).trans shallow)
      have length : normSq φ' = ‖φ‖₂ ^ 2 := by rw [normSq_smul, norm_length_sq, normSq_zeroState, mul_one, norm₂_sq]
      rw [mean_restarted, gap, sub_self, normSq_zero, length, ← norm₂_sq] at next
      rw [branch, branch, mean_restart, ← norm₂_sq]
      linarith [mul_le_mul_of_nonneg_right shorter (mean0 l s zeroState)]
    -- The phase goes on, with the part `φ'` that passes the checks.
    have shallow : longestPhase rounds (d + rounds i) l ≤ Δ := by
      cases i <;> first | exact shallow | exact (restart rfl).elim
    have next (φ') (fresh : d + rounds i = 0 → φ' = ψ) := Finset.sum_le_sum (s := .univ) fun x _ =>
      ih (nextState O s i x) (φ := nextKet O s φ' i x) (ψ := nextKet O s ψ i x) hc hc'
        (fun h => by rw [fresh h]) shallow
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← mean_cons] at next
    by_cases plain : Count.superpositions i = 0
    · rw [show rounds i = 0 by simp [rounds, plain], Nat.add_zero] at next
      rcases passed_all_or_none Y s φ plain with all | none
      · rw [all]
        linarith [next φ fresh, sum_gap_le O (Δ := Δ) (d := d) hc s i φ ψ]
      · simp only [none, nextKet_zero, punctured_zero, Finset.sum_const_zero]
        linarith [mul_nonneg (sq_nonneg c) (mean0 (i :: l) s ψ), sq_nonneg (‖φ‖₂ - c * ‖ψ‖₂)]
    · rw [show rounds i = 1 from Nat.min_eq_left (Nat.pos_of_ne_zero plain)] at next
      obtain ⟨shorter, removed⟩ := round_of_checks Y s plain φ
      have wider := gap_succ_le (Δ := Δ) hc hc' fresh shorter
      rw [removed] at wider
      linarith [next (passed Y s i φ) nofun, sum_gap_le O (Δ := Δ) (d := d + 1) hc s i (passed Y s i φ) ψ]

/-- Lemma 11.2 in its linear form, for fixed oracles. The punctured run is compared with the first oracles where it
rejects, and with the second where it accepts. -/
theorem accepts_sub_le (E : QuantumProgram I In Unit) {O O₀ O₁ : I.Oracles} {Y : QuerySet I} (x : Bits In)
    (agree₀ : ∀ k q, ¬ Y k q → O₀ k q = O k q) (agree₁ : ∀ k q, ¬ Y k q → O₁ k q = O k q) {t : ℝ} (ht : 0 ≤ t) :
    t * (E.accepts O₀ x - E.accepts O₁ x - stopsAt E O Y x fun _ => True) ≤
      t ^ 2 + 2 * (usage E).Δ * stopsAt E O Y x (·.superposed) := by
  obtain ⟨f, hf, accepts⟩ : ∃ f : State (In ⊕ E.Wire) → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧
      ∀ O, E.accepts O x = mean O f E.instructions (.start x) zeroState := by
    refine ⟨_, fun s => ?_, fun _ => rfl⟩
    split_ifs <;> norm_num
  have compare {O'} (agree : ∀ k q, ¬ Y k q → O' k q = O k q) {f} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
      t * (1 - t) * (result E O Y x).ex (f ⧺ fun _ => 0) ≤
        t * mean O' f E.instructions (.start x) zeroState + (usage E).Δ * stopsAt E O Y x (·.superposed) := by
    have bound := punctured_le_mean O' Y.Has hf ht (Δ := (usage E).Δ) E.instructions (.start x) (φ := zeroState)
      (d := 0) zero_le_one le_rfl (fun _ => rfl) le_rfl
    rw [punctured_congr _ _ _ _ _ agree, punctured_congr _ _ _ _ _ agree] at bound
    rw [stopsAt_eq]
    exact bound.trans_eq (congrArg (· + _) (by simp [gap]))
  have accept := compare agree₁ hf
  have reject := compare agree₀ (f := fun s => 1 + -1 * f s) fun s => ⟨by linarith [hf s], by linarith [hf s]⟩
  rw [mean_add, mean_const, mean_const_mul, normSq_zeroState] at reject
  have total : (result E O Y x).ex (f ⧺ fun _ => 0) + (result E O Y x).ex ((fun s => 1 + -1 * f s) ⧺ fun _ => 0) +
      stopsAt E O Y x (fun _ => True) = 1 := by
    rw [stopsAt, puncturedRun, Law.pr_map, Law.pr_eq, ← Law.ex_add, ← Law.ex_add]
    exact (Law.ex_congr _ fun o => by cases o <;> simp).trans (Law.ex_const _ 1)
  rw [accepts, accepts]
  linarith [congrArg (t * (1 - t) * ·) total, mul_nonneg (sq_nonneg t) (stopsAt_nonneg E O Y x fun _ => True)]

end Punctured

/-- **Lemma 11.2.** Let three sets of oracles agree outside `Y`, where all four are drawn jointly with the input.
If the run with `O`, punctured at `Y`, stops with probability `p`, and at a measurement with probability `pq`, then the
acceptance probabilities with `O₀` and `O₁` differ by at most `p + √(8 Δ pq)`. -/
theorem one_way_to_hiding (E : QuantumProgram I In Unit) (μ : Law Ω) (O O₀ O₁ : Ω → I.Oracles) (Y : Ω → QuerySet I)
    (x : Ω → Bits In) (agree₀ : ∀ ω k q, ¬ Y ω k q → O₀ ω k q = O ω k q)
    (agree₁ : ∀ ω k q, ¬ Y ω k q → O₁ ω k q = O ω k q) :
    |μ.ex (fun ω => E.accepts (O₀ ω) (x ω)) - μ.ex fun ω => E.accepts (O₁ ω) (x ω)| ≤
      μ.ex (fun ω => stopsAt E (O ω) (Y ω) (x ω) fun _ => True) +
        √(8 * (usage E).Δ * μ.ex fun ω => stopsAt E (O ω) (Y ω) (x ω) (·.superposed)) := by
  have best {a p Δ pq : ℝ} (linear : ∀ t, 0 ≤ t → t * (a - p) ≤ t ^ 2 + 2 * Δ * pq) : a ≤ p + √(8 * Δ * pq) := by
    rcases le_total a p with small | large
    · linarith [Real.sqrt_nonneg (8 * Δ * pq)]
    · exact sub_le_iff_le_add'.1 ((le_abs_self _).trans
        (Real.abs_le_sqrt (by linarith [linear ((a - p) / 2) (by linarith)])))
  refine abs_sub_le_iff.2 ⟨best fun t ht => ?_, best fun t ht => ?_⟩
  · simpa only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const] using
      μ.ex_mono fun ω => Punctured.accepts_sub_le E (x ω) (agree₀ ω) (agree₁ ω) ht
  · simpa only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const] using
      μ.ex_mono fun ω => Punctured.accepts_sub_le E (x ω) (agree₁ ω) (agree₀ ω) ht

end EitherKEM
