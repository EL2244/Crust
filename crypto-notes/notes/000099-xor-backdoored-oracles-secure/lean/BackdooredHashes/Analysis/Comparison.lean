import BackdooredHashes.Analysis.Ideal
import BackdooredHashes.Analysis.Real
import BackdooredHashes.Analysis.Risk
import BackdooredHashes.Analysis.Bend
import BackdooredHashes.Round.Potential
import BackdooredHashes.Information.NearlyUniform

/-!
# The two worlds are close

This file does the work of Propositions 6.1 and 6.2. Where the paper compares the probabilities of whole transcripts, we
prove one inequality for every moment of the experiment, by induction from its end:

  ideal probability of acceptance ≤ real weight of acceptance + risk + loss in this round + cost of the later rounds.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Finset Function

variable {I : Type} [Fintype I] [DecidableEq I] (P : Parameters)

/-- The inequality, for a distinguisher `d` that has `r` queries left and a simulator in the state `σ`. The risk doubles
for each bit that has been read, since we guessed it, and for each query to come. -/
def Fooled (d : BitTest I) (r : ℕ) (σ : State I) : Prop :=
  ∀ S z, S ⊆ σ.U → S.card + r ≤ P.n →
    bend P.c (ideal P d σ S z) ≤ real P d σ S z + 2 ^ (S.card + r) * σ.risk P + loss P σ S + (r * (19 * P.η) + P.ε)

variable {P} {d : BitTest I} {k : Bit → BitTest I} {r : ℕ} {σ : State I} {j : I}

theorem bend_ideal_le_one (S z) : bend P.c (ideal P d σ S z) ≤ 1 :=
  (bend_le_self P.c_pos.le (ideal_nonneg ..) (ideal_le_one ..)).trans (ideal_le_one ..)

private theorem later_nonneg (P : Parameters) (r : ℕ) : 0 ≤ r * (19 * P.η) + P.ε := by positivity

/-- We give up when the risk reaches `1`. -/
theorem fooled_of_risk (h : σ.risk P < 1 → Fooled P d r σ) : Fooled P d r σ := by
  refine (lt_or_ge _ _).elim h fun high S z _ _ => ?_
  have : 1 ≤ 2 ^ (S.card + r) * σ.risk P :=
    high.trans (le_mul_of_one_le_left (σ.risk_nonneg P) (one_le_pow₀ one_le_two))
  exact (bend_ideal_le_one S z).trans (by linarith [real_nonneg P d σ S z, loss_nonneg P σ S, later_nonneg P r])

/-! ## Within a round -/

/-- If the inequality holds after the next position is fixed, then it holds before. -/
theorem fooled_fixing (low : σ.risk P < 1) (h : σ.next P = some j) (later : ∀ s, Fooled P d r (σ.fix j s)) :
    Fooled P d r σ := by
  intro S z free few
  have ih (s z) := later s (S.erase j) z (erase_subset_erase j free) ((Nat.add_le_add_right card_erase_le r).trans few)
  have risk := State.risk_fix low h
  rw [loss_of_some h]
  rcases min_choice 1 (stepLoss P σ S j fun s => loss P (σ.fix j s) (S.erase j)) with e | e <;> rw [e]
  · have : 0 ≤ 2 ^ (S.card + r) * σ.risk P := by positivity
    exact (bend_ideal_le_one S z).trans (by linarith [real_nonneg P d σ S z, later_nonneg P r])
  rw [stepLoss]
  split_ifs with read
  · -- The distinguisher has read `zⱼ`. The worlds differ if there is an erasure, or through the bias of `xⱼ ⊕ yⱼ`.
    have close := σ.ex_choice_le P j (z j) (later_nonneg P r) (fun s => by positivity)
      (fun s => bend_ideal_le_one _ _) (ih · z)
    have guessed := (σ.meanRead_le_two_mul P j (z j) fun s => (σ.fix j s).risk_nonneg P).trans
      (mul_le_mul_of_nonneg_left risk zero_le_two)
    have either (φ) : σ.meanRead P j (z j) φ ≤ max (σ.meanRead P j 0 φ) (σ.meanRead P j 1 φ) := by
      rcases bit_cases (z j) with e | e <;> simp [e]
    rw [State.meanRead_add, State.meanRead_add, State.meanRead_const_mul] at close
    rw [ideal_fix_read d z h read, ← card_erase_add_one read, add_right_comm _ 1 r, pow_succ]
    refine ((bend_ex_le P.c_pos.le _ _).trans close).trans ?_
    linarith [real_fix_read P d z (σ := σ) read, either fun s => loss P (σ.fix j s) (S.erase j),
      mul_le_mul_of_nonneg_left guessed (pow_nonneg zero_le_two ((S.erase j).card + r))]
  · -- It has not. The worlds differ only in that `zⱼ` is uniform in one and has the bias `aⱼ bⱼ` in the other.
    rw [erase_eq_of_notMem read] at ih ⊢
    let p (b) := (σ.choice P j b).ex fun s => ideal P d (σ.fix j s) S (update z j b)
    have p0 (b) : 0 ≤ p b := Law.ex_nonneg _ _ fun _ => ideal_nonneg ..
    have p1 (b) : p b ≤ 1 := Law.ex_le_const _ fun _ => ideal_le_one ..
    have tilt : bend P.c (ideal P d σ S z) ≤ ((σ.xorAt j).ex fun b => bend P.c (p b)) + σ.xorBias j ^ 2 / P.c := by
      rw [ideal_fix_unread d z h read, ex_unif_F2, State.ex_xorAt]
      exact bend_midpoint_le P.c_pos P.c_le_one (add_nonneg (p0 0) (p0 1)) (by linarith [p1 0, p1 1]) _
    have close : ((σ.xorAt j).ex fun b => bend P.c (p b)) ≤ _ := (σ.xorAt j).ex_mono fun b =>
      (bend_ex_le P.c_pos.le _ _).trans ((σ.choice P j b).ex_mono fun s => ih s (update z j b))
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, State.choice_perfect] at close
    linarith [real_fix_unread P d z (State.mem_of_next h) read,
      mul_le_mul_of_nonneg_left risk (pow_nonneg zero_le_two (S.card + r))]

/-- So it is enough to prove the inequality between rounds. -/
theorem fooled_of_calm (between : ∀ σ : State I, σ.next P = none → σ.Calm P → Fooled P d r σ) (σ : State I) :
    Fooled P d r σ := by
  induction σ using State.chain_induction (I := I) P with
  | ended σ h =>
    exact fooled_of_risk fun low =>
      between σ h ⟨fun _ => State.of_next_eq_none h (State.budget_ne_zero low), State.deficiency_le low⟩
  | fixing σ j h ih => exact fooled_of_risk fun low => fooled_fixing low h ih

/-! ## Between rounds -/

/-- A few unpredictable bits are nearly uniform, so any readings are about as likely as in the ideal world. -/
theorem State.Calm.le_real (calm : σ.Calm P) {S : Finset I} (free : S ⊆ σ.U) (few : S.card ≤ P.n) (z : I → Bit) :
    1 - P.ε ≤ real P (.ret true) σ S z := by
  have uniform {X : Source I} (h : ∀ j ∈ S, extrinsic P.η X σ.U j ≤ P.θ) : √(deficiency X S / 2) ≤ P.ε / 2 := by
    have total : (1 - P.ε) * deficiency X S ≤ S.card * P.θ :=
      ((mul_le_mul_of_nonneg_right (P.one_sub_ε_le few) (deficiency_nonneg X S)).trans
        (deficiency_le_sum_extrinsic X P.η_nonneg P.η_le_one free)).trans (by simpa using sum_le_sum h)
    have tiny : S.card * P.η * P.η ^ 2 ≤ 1 / 30 * P.ε ^ 2 :=
      mul_le_mul ((P.mul_η_le few).trans P.ε_le) (pow_le_pow_left₀ P.η_nonneg P.η_le_ε 2) (sq_nonneg _) (by norm_num)
    rw [Parameters.θ] at total
    refine Real.sqrt_le_iff.2 ⟨by linarith [P.ε_pos], ?_⟩
    linarith [mul_le_mul_of_nonneg_right P.ε_le (deficiency_nonneg X S), sq_nonneg P.ε]
  rw [real_ret]
  refine le_trans ?_ (le_pr_xor_eq σ.X σ.Y S z)
  linarith [uniform fun j hj => (calm.unpredictable j (free hj)).1,
    uniform fun j hj => (calm.unpredictable j (free hj)).2]

/-- The distinguisher gives its verdict. -/
theorem fooled_ret (h : σ.next P = none) (calm : σ.Calm P) (b : Bool) : Fooled P (.ret b) r σ := by
  intro S z free few
  have : bend P.c (ideal P (.ret b) σ S z) ≤ real P (.ret b) σ S z + P.ε := by
    rw [ideal_ret z h]
    cases b
    · simpa [bend] using add_nonneg (real_nonneg P (.ret false) σ S z) P.ε_pos.le
    · simpa [bend] using calm.le_real free (by omega) z
  have : 0 ≤ 2 ^ (S.card + r) * σ.risk P := by positivity
  linarith [loss_nonneg P σ S, mul_nonneg (Nat.cast_nonneg r) P.η_nonneg]

/-- The distinguisher reads a bit of the construction oracle, which the simulator does not see. -/
theorem fooled_read (h : σ.next P = none) (later : ∀ b, Fooled P (k b) r σ) : Fooled P (.ask (.inl j) k) (r + 1) σ := by
  intro S z free few
  have := P.η_pos
  by_cases fresh : j ∈ σ.U \ S
  · have card : (insert j S).card = S.card + 1 := card_insert_of_notMem (mem_sdiff.1 fresh).2
    have ih (b) := later b (insert j S) (update z j b) (insert_subset (mem_sdiff.1 fresh).1 free) (by omega)
    rw [ideal_read_fresh z k h fresh]
    refine ((bend_ex_le P.c_pos.le _ _).trans (Law.ex_mono _ ih)).trans ?_
    simp only [Law.ex_add, Law.ex_const, loss_of_none h, card, Nat.cast_succ, pow_add]
    linarith [real_read_fresh P z k fresh]
  · have : 0 ≤ 2 ^ (S.card + r) * σ.risk P := by positivity
    rw [ideal_read_known z k h fresh, ← add_assoc S.card, pow_succ, Nat.cast_succ]
    linarith [later (z j) S z free (by omega), real_read_known P z k fresh]

/-- The distinguisher asks a question of either backdoor, and a new round begins. -/
theorem fooled_question (h : σ.next P = none) (calm : σ.Calm P) (later : ∀ v σ, Fooled P (k v) r σ) (f : Question I) :
    Fooled P (.ask (.inr f) k) (r + 1) σ := by
  intro S z free few
  rw [ideal_question z k h f]
  refine ((bend_ex_le P.c_pos.le _ _).trans
    (Law.ex_mono_support _ fun a ha => later a.1 a.2 S z ?_ (by omega))).trans ?_
  · cases f <;> obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 ha <;> exact free
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, real_question]
  rw [loss_of_none h, ← add_assoc S.card, pow_succ, Nat.cast_succ]
  linarith [loss_round P calm free (by omega) f,
    mul_le_mul_of_nonneg_left (σ.risk_answer P f) (pow_nonneg zero_le_two (S.card + r))]

/-! ## The whole experiment -/

variable (P)

/-- The inequality holds at every moment. -/
theorem fooled (hd : d.AtMost r) (σ : State I) : Fooled P d r σ := by
  induction d generalizing r σ with
  | ret b => exact fooled_of_calm (fun σ h calm => fooled_ret h calm b) σ
  | ask query k ih =>
    obtain _ | r := r
    · simp at hd
    have later (v) := ih v (QueryAlg.atMost_ask_succ.1 hd v)
    obtain j | f := query
    · exact fooled_of_calm (fun σ h _ => fooled_read h (later · σ)) σ
    · exact fooled_of_calm (fun σ h calm => fooled_question h calm later f) σ

/-- **Theorem 1.1, for one-bit answers.** Of the `30 ε`, the rounds take `19 ε`, bending `5 ε`, the risk `3 ε`, reading
an erased position `2 ε`, and the readings that are still free at the end `ε`. -/
theorem simulator_fools {q : ℕ} (few : q ≤ P.n) (room : 2 ^ q ≤ P.ε * 2 ^ P.n) :
    (simulator P).Fools (initial P : State I) q (30 * P.ε) := by
  intro d hd
  have start := fooled P hd (initial P) ∅ 0 (empty_subset _) (by simpa using few)
  have risk : 2 ^ q * (initial P : State I).risk P ≤ 3 * P.ε :=
    (mul_le_mul room (State.risk_initial P) (by positivity) (by positivity)).trans_eq (by field_simp)
  have bent := le_bend_add P.c_pos.le (ideal P d (initial P) ∅ 0)
  have c : P.c = 20 * P.ε := rfl
  simp only [loss_of_none (next_initial P), card_empty, zero_add, Nat.cast_zero] at start
  rw [← ideal_initial P d 0]
  linarith [real_initial P d 0 (hd.mono few), P.mul_η_le few]

end BackdooredHashes
