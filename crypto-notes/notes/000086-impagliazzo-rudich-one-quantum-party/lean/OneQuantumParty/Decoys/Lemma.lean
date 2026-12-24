import OneQuantumParty.Decoys.Covered

/-!
# The decoy lemma (Lemmas 8.2 and 8.6)

The entropy of Alice's side starts at zero and is never negative. All the learner's queries together raise it by at most
n ln(T |Σ|) + 1. Each decoy that the learner receives lowers it by exactly the information that Alice's side has about
that decoy, which is the information that it has about Bob. So at some stage that information is small. If the covered
values stay on Alice's side, the same argument gives n (n + 1) ln(2 T) + 1, whatever Σ is.

The paper bounds the sum of the information over the stages, and stops at a random one. We state the consequence that
the attack uses: there is a rule for stopping that leaves little information.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Shared.Quantum
variable {X Y B Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Q]
  [DecidableEq Q] (ν : Law (View X Y B)) (U : (X → Y) → Ket Q)

/-- The information I(v₀ : Z_h) between Bob's view and Alice's side, times the likelihood of the history. -/
def information (h : History X Y B) : ℝ := holevo ν fun v => side U (domain h.answers) (h.joint ν v)

variable {F : Finset X} {t T : ℕ} {h : History X Y B} {x : X} {L : Learner Y B F t} {S : History X Y B → ℝ} {Λ : ℝ}

/-! ## From an entropy to a rule for stopping -/

variable (L T S Λ) in
/-- `S` behaves like the entropy of Alice's side. It pays for the information about each decoy that the learner
receives, and a query raises it by little more than `Λ` times the influence of the point. -/
structure IsReserve : Prop where
  start : ∀ J, S (.start J) = 0
  information_le : ∀ h, information ν U h ≤ S h
  receive : ∀ h : History X Y B, 0 < h.hidden → (ν.ex fun d => S (h.receive d)) ≤ S h - information ν U h
  read : ∀ h x, h.Within F t → L.Wants h x → ((unif Y).ex fun y => S (h.read x y)) ≤ S h +
    Λ * (weighted (h.likelihood ν) fun G => normSq (U G - meanAt x U G)) +
    (weighted (h.likelihood ν) fun G => normSq (U G)) / T

/-- The entropy, plus all that the remaining queries could add to it. -/
def potential (S : History X Y B → ℝ) (Λ : ℝ) (F : Finset X) (T : ℕ) (h : History X Y B) : ℝ :=
  S h + Λ * (∑ x ∈ F \ domain h.answers, weighted (h.likelihood ν) fun G => normSq (U G - meanAt x U G)) +
    (T - (domain h.answers).card : ℕ) * ((weighted (h.likelihood ν) fun G => normSq (U G)) / T)

namespace IsReserve
variable {ν U} (reserve : IsReserve ν U T L S Λ)
include reserve

theorem information_le_potential (hΛ : 0 ≤ Λ) : information ν U h ≤ potential ν U S Λ F T h :=
  have nonneg := (h.isLikelihood ν).weighted_nonneg (Q := Q)
  le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (reserve.information_le h) (mul_nonneg hΛ (sum_nonneg fun _ _ => nonneg _)))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (nonneg U) T.cast_nonneg))

/-- Receiving a decoy lowers the potential by the information about Bob. -/
theorem ex_potential_receive (left : 0 < h.hidden) :
    (ν.ex fun d => potential ν U S Λ F T (h.receive d)) ≤ potential ν U S Λ F T h - information ν U h := by
  have := reserve.receive h left
  simp only [potential, History.likelihood_receive ν left, Law.ex_add]
  simp only [History.receive, Law.ex_const_mul, Law.ex_div_const, Law.ex_sum, ex_weighted] at this ⊢
  unfold History.likelihood
  linarith

/-- A query does not raise the potential. -/
theorem ex_potential_read (ht : t ≤ T) (within : h.Within F t) (wants : L.Wants h x) :
    ((unif Y).ex fun y => potential ν U S Λ F T (h.read x y)) ≤ potential ν U S Λ F T h := by
  have new := L.new wants
  have affordable := L.affordable wants
  have unread (y : Y) : F \ domain (h.read x y).answers = (F \ domain h.answers).erase x := by
    rw [History.read, domain_update, sdiff_insert]
  simp only [potential, unread, History.card_read new, Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_sum,
    ex_weighted, History.ex_likelihood_read ν new]
  rw [← add_sum_erase (F \ domain h.answers) _ (a := x) (by simpa using ⟨L.allowed wants, new⟩),
    show T - (domain h.answers).card = T - ((domain h.answers).card + 1) + 1 by omega, Nat.cast_succ]
  linarith [reserve.read h x within wants]

/-- The learner can stop as soon as Bob has no more than his share of the potential. If he has more, then so does the
next decoy, and receiving it leaves a smaller share for each of the others. -/
theorem exists_stop (hΛ : 0 ≤ Λ) (ht : t ≤ T) (h : History X Y B) (within : h.Within F t) :
    ∃ final, L.Reaches ν h final ∧ final.ex (information ν U) ≤ potential ν U S Λ F T h / (h.hidden + 1) := by
  induction steps : t - (domain h.answers).card + h.hidden using Nat.strong_induction_on generalizing h with | _ m ih =>
  by_cases curious : ∃ x, L.Wants h x
  · obtain ⟨x, wants⟩ := curious
    have affordable := L.affordable wants
    choose final reaches small using fun y =>
      ih _ (by rw [History.card_read (L.new wants)]; simp only [History.read]; omega) (h.read x y)
        (within.read wants y) rfl
    refine ⟨_, .read wants reaches, ((unif Y).ex_mono small).trans ((Law.ex_div_const _ _ (h.hidden + 1)).trans_le ?_)⟩
    gcongr
    exact reserve.ex_potential_read ht within wants
  by_cases fair : information ν U h ≤ potential ν U S Λ F T h / (h.hidden + 1)
  · exact ⟨_, .stop (not_exists.1 curious), fair⟩
  have left : 0 < h.hidden :=
    Nat.pos_of_ne_zero fun none => fair (by simpa [none] using reserve.information_le_potential hΛ)
  choose final reaches small using fun d => ih _ (by simp only [History.receive]; omega) (h.receive d) within rfl
  have others (d : View X Y B) : ((h.receive d).hidden + 1 : ℝ) = h.hidden := by exact_mod_cast Nat.sub_add_cancel left
  refine ⟨_, .receive left reaches, (ν.ex_mono small).trans ?_⟩
  simp only [others, Law.ex_div_const]
  refine (div_le_div_of_nonneg_right (reserve.ex_potential_receive left) (Nat.cast_nonneg _)).trans ?_
  rw [le_div_iff₀ (by positivity)] at fair
  rw [div_le_div_iff₀ (Nat.cast_pos.2 left) (by positivity)]
  linarith

theorem exists_final (hΛ : 0 ≤ Λ) (ht : t ≤ T) (hT : 1 ≤ T) {n : ℝ} (degree : ∑ x ∈ F, influence U x ≤ n * mass U)
    (J : ℕ) : ∃ final, L.Reaches ν (.start J) final ∧ final.ex (information ν U) ≤ (n * Λ + 1) * mass U / (J + 1) := by
  obtain ⟨final, reaches, small⟩ := reserve.exists_stop hΛ ht (.start J) (History.within_start J)
  have start : potential ν U S Λ F T (.start J) = Λ * ∑ x ∈ F, influence U x + mass U := by
    simp only [potential, reserve.start, History.likelihood_start]
    simp only [History.start, domain_empty, weighted, one_mul, card_empty, Nat.sub_zero,
      sdiff_empty, zero_add, mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.2 hT).ne', influence, mass]
  refine ⟨final, reaches, small.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  linarith [mul_le_mul_of_nonneg_left degree hΛ]

end IsReserve

/-! ## The two bounds -/

/-- The entropy of Alice's side, times the likelihood of the history, has the rate ln(T |Σ|). -/
theorem isReserve_side (L : Learner Y B F t) (hT : 1 ≤ T) : IsReserve ν U T L
    (fun h => entropy (side U (domain h.answers) (h.likelihood ν))) (Real.log (T * Fintype.card Y)) where
  start J := by simp only [History.likelihood_start]; simp only [History.start, domain_empty, entropy_side_empty]
  information_le h := by
    rw [information, holevo, averageState_side]
    exact sub_le_self _ (ν.ex_nonneg _ fun v => entropy_nonneg (posSemidef_side U (h.isLikelihood_joint ν v)))
  -- The chain rule.
  receive h left := by
    simp only [History.likelihood_receive ν left, information, holevo, averageState_side]
    exact (sub_sub_cancel _ _).ge
  -- A query raises the entropy by little, and learning the answer can only lower it.
  read h x _ wants := by
    have new := L.new wants
    have read (y : Y) : domain (h.read x y).answers = insert x (domain h.answers) := domain_update ..
    have answer := holevo_nonneg (unif Y) fun y => posSemidef_side U ((h.read x y).isLikelihood ν)
    simp only [holevo, read, averageState_side, History.ex_likelihood_read ν new, sub_nonneg] at answer
    simp only [read]
    exact answer.trans (entropy_side_insert_le U (h.isLikelihood ν) (by simpa using new) (Nat.cast_pos.2 hT))

/-- The entropy of Alice's side together with the covered values has the rate (k + 1) ln(2 T). -/
theorem isReserve_wide {R : Finset X} {k : ℕ} (degree : DegreeOutside R k U) (L : Learner Y B Rᶜ t) (ht : t ≤ T)
    (hT : 1 ≤ T) : IsReserve ν U T L (fun h => entropy (wide U ν h)) ((k + 1) * Real.log (2 * T)) where
  start := entropy_wide_start U ν
  information_le h := (holevo_side_le U ν h).trans
    (sub_le_self _ (ν.ex_nonneg _ fun v => entropy_nonneg (posSemidef_wideSide U ν h v)))
  receive h left := by
    simp only [wide_receive U ν left]
    exact (sub_sub_cancel _ _).ge.trans (sub_le_sub_left (holevo_side_le U ν h) _)
  read h x within wants := by
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have rank {h : History X Y B} (within : h.Within Rᶜ t) : ((wide U ν h).rank : ℝ) ≤ (2 * T) ^ k := by
      exact_mod_cast (rank_wide_le U ν h degree within.1).trans
        (Nat.pow_le_pow_left (by have := within.2; omega) k)
    have := ex_entropy_wide_read U ν (L.new wants) (rank within) (fun y => rank (within.read wants y))
      (one_le_pow₀ (by linarith)) (T := 2 * T) (by linarith)
    rwa [← pow_succ', Real.log_pow, mul_div_mul_left _ _ two_ne_zero, Nat.cast_succ] at this

/-- **The decoy lemma,** in place of Lemma 8.2. Every learner with `J` decoys and at most `T` queries can stop so that,
on average, the information between Bob's view and Alice's side is at most (n ln(T |Σ|) + 1) / (J + 1). Here `n` bounds
the total influence of the points that the learner may read. -/
theorem decoy_lemma (L : Learner Y B F t) (ht : t ≤ T) (hT : 1 ≤ T) {n : ℝ}
    (degree : ∑ x ∈ F, influence U x ≤ n * mass U) (J : ℕ) :
    ∃ final, L.Reaches ν (.start J) final ∧
      final.ex (information ν U) ≤ (n * Real.log (T * Fintype.card Y) + 1) * mass U / (J + 1) :=
  (isReserve_side ν U L hT).exists_final (by exact_mod_cast Real.log_natCast_nonneg _) ht hT degree J

/-- **The decoy lemma for any range,** in place of Lemma 8.6. If `U` has degree at most `n` in the points that the
learner may read, the bound (n (n + 1) ln(2 T) + 1) / (J + 1) also holds. -/
theorem decoy_lemma_any_range {R : Finset X} {n : ℕ} (degree : DegreeOutside R n U) (L : Learner Y B Rᶜ t) (ht : t ≤ T)
    (hT : 1 ≤ T) (J : ℕ) :
    ∃ final, L.Reaches ν (.start J) final ∧
      final.ex (information ν U) ≤ (n * ((n + 1) * Real.log (2 * T)) + 1) * mass U / (J + 1) :=
  (isReserve_wide ν U degree L ht hT).exists_final
    (mul_nonneg (by positivity) (by exact_mod_cast Real.log_natCast_nonneg _)) ht hT degree.sum_influence_le J

end OneQuantumParty.Decoys
