import NoAdvice.Inverter.MoreNoise
import NoAdvice.Method.Experiment

/-! # Solvers that do not know the noise rate

This is Step 3 in the proof of Theorem 6.1. The solver is run once for each guess of the rate. A distinguisher accepts
if any run accepts, since fair bits stay fair whatever is added. A solver that wants the key takes the candidate that
disagrees with the fewest of some further outputs. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Finset NoisyPredicate Classical

variable {k d : ℕ} {T : ℕ → ℕ} {D D' : Type} [Finite D] [Nonempty D] [Finite D'] [Nonempty D'] {distinct : Bool}
  {f : V k → F2} {ν' : D' → F2}

/-- The number of outputs y that disagree with the candidate x'. -/
def disagreements {Pos : Type} {J : ℕ} (f : V k → F2) (x' : Pos → F2) (y : Fin J → (Fin k → Pos) × F2) : ℕ :=
  ptNum fun l => (f fun j => x' ((y l).1 j)) + (y l).2 = 1

/-- A candidate that changes a fraction 1/L of the values has more disagreements than the key. -/
theorem rare_disagreements_le {Edge Pos : Type} [Finite Edge] [Nonempty Edge] {edge : Edge → Fin k → Pos}
    {x x' : Pos → F2} {ν : D → F2} {η : ℝ} {M L E J : ℕ} (pos : 0 ≤ η) (gap : 2 * η ≤ 1 - 2 * noiseRate ν)
    (hM : 1 ≤ M * η ^ 2) (many : M * L * E = J)
    (differ : 1 ≤ L * (unif Edge).pr fun a => (f fun j => x (edge a j)) ≠ f fun j => x' (edge a j)) :
    Rare E fun ω : Fin J → Edge × D => (disagreements f x' fun l => output (withNoise f ν) edge x (ω l)) ≤
      disagreements f x fun l => output (withNoise f ν) edge x (ω l) := by
  let Wrong (x' : Pos → F2) (o : Edge × D) :=
    (f fun j => x' (edge o.1 j)) + ((f fun j => x (edge o.1 j)) + ν o.2) = 1
  have rate (x') : (unif _).pr (Wrong x') = noiseRate ν + (1 - 2 * noiseRate ν) *
      (unif Edge).pr fun a => (f fun j => x (edge a j)) ≠ f fun j => x' (edge a j) := by
    rw [pr_unif_prod]
    simp only [Wrong, ← add_assoc, pr_add_noise]
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    simp only [(by decide : ∀ a b : F2, a + b = 1 ↔ b ≠ a)]
  refine pt_tail J E (Wrong x') (Wrong x) η
    ((unif Edge).pr fun a => (f fun j => x (edge a j)) ≠ f fun j => x' (edge a j)) pos ?_ ?_ ?_
  · rw [← pr_unif_fst (Ω := Edge) (Ξ := D)]
    exact Law.pr_mono _ fun o h same => h.2 (by simpa only [Wrong, same] using h.1)
  · rw [rate, rate x, pr_eq_zero _ (E := fun a => (f fun j => x (edge a j)) ≠ f fun j => x (edge a j)) fun _ h => h rfl,
      mul_zero, add_zero, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right gap (Law.pr_nonneg ..)
  · refine (le_mul_of_one_le_right (Nat.cast_nonneg E) (one_le_mul_of_one_le_of_one_le hM differ)).trans_eq ?_
    rw [← many]
    push_cast
    ring

/-- The best of the attempts is the key, at every lower noise rate. -/
theorem Solver.exists_best_attempt (reads : Reads (withNoise f ν')) (low : noiseRate ν' < 1 / 2) :
    ∃ M : ℕ, ∀ (S : Solver k) {G q : ℕ × ℕ → ℕ}, PTime runCode G → PTime runCode q → ∃ S' : Solver k,
      ∀ p, Nat.card (S'.I p) = Nat.card (S.I p) + M * (2 ^ (p.1 + k) * (2 * ((k + 1) * (2 * (2 * q p)))) ^ k) * q p ∧
        ∀ {D : Type} [Finite D] [Nonempty D] (ν : D → F2) distinct, noiseRate ν ≤ noiseRate ν' →
          (k + 1) * (2 * (2 * q p)) ≤ 2 ^ (p.1 + k) → (S.success (withNoise f ν') distinct p fun w x =>
            Mixed (2 * q p) x ∧ Equivalent (withNoise f ν') (readBits _ w) x) ≤ (S'.success (withNoise f ν) distinct p
              fun w x => Mixed (2 * q p) x ∧ Equivalent (withNoise f ν) (readBits _ w) x) +
          (G p + 1 : ℕ) * (1 / 2 ^ q p) + Nat.card (S.I p) * (1 / (G p + 1 : ℕ)) := by
  have gap : 0 < 1 / 2 - noiseRate ν' := sub_pos.2 low
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 / 2 - noiseRate ν') ^ 2)
  rw [div_lt_iff₀ (pow_pos gap 2)] at hM
  refine ⟨M, fun S G q hG hq => ?_⟩
  have size := ptime_runKey k
  have listed := S.listed
  have time := S.time
  obtain ⟨J, hJ, eJ⟩ :
      ∃ J : ℕ × ℕ → ℕ, PTime runCode J ∧ ∀ p, M * (2 ^ (p.1 + k) * (2 * ((k + 1) * (2 * (2 * q p)))) ^ k) * q p = J p :=
    ⟨_, ((PTime.const M).mulNat (size.mulNat (show PTime _ fun p => (2 * ((k + 1) * (2 * (2 * q p)))) ^ k by
      ptime))).mulNat hq, fun _ => rfl⟩
  -- The candidates, and the best of them.
  obtain ⟨list, hlist, same⟩ : ∃ list : ∀ y : Σ p, (S.Ξ p × (S.I p → Fin (G p + 1))) ×
      (S.I p ⊕ Fin (J p) → (Fin k → Fin (2 ^ (p.1 + k))) × F2), Fin (G y.1 + 1) → Word, PTime (ext runCode _) list ∧
      list = fun y g => S.retry y.1 (y.2.1, fun i => y.2.2 (.inl i)) g := by
    refine ⟨_, ?_, rfl⟩
    unfold Solver.retry
    ptime
  obtain ⟨best, hbest, least⟩ := exists_argmin (e := ext runCode _)
    (fun y g => disagreements f (readBits _ (list y g)) fun l => y.2.2 (.inr l)) hlist.listed
    (by unfold disagreements ptNum; ptime)
  refine ⟨⟨fun p => S.I p ⊕ Fin (J p), fun p => S.Ξ p × (S.I p → Fin (G p + 1)), fun p y => list ⟨p, y⟩ (best ⟨p, y⟩),
    by ptime, S.coins.prod (by ptime), PTime.app _ _ hlist hbest⟩, fun p => ⟨by simp [eJ], ?_⟩⟩
  intro D _ _ ν distinct le room
  subst same
  have equivalent (x' x : V (2 ^ (p.1 + k))) : Equivalent (withNoise f ν) x' x ↔ Equivalent (withNoise f ν') x' x := by
    simp only [Equivalent, mean_withNoise_eq_iff low, mean_withNoise_eq_iff (le.trans_lt low)]
  obtain ⟨g, good⟩ := S.exists_good_attempt (distinct := distinct) (G := G p) (p := p) f le low
    fun w x => Mixed (2 * q p) x ∧ Equivalent (withNoise f ν') (readBits _ w) x
  refine good.trans (add_le_add ?_ le_rfl)
  -- A wrong candidate rarely beats the key.
  let Beats (ω : S.Attempts distinct D (G p) p × (Fin (J p) → Edges distinct (2 ^ (p.1 + k)) k × D)) (g) : Prop :=
    (Mixed (2 * q p) ω.1.2.1 ∧ ¬Equivalent (withNoise f ν') (readBits _ (S.attempt (withNoise f ν) ω.1 g)) ω.1.2.1) ∧
      (disagreements f (readBits _ (S.attempt (withNoise f ν) ω.1 g))
        fun l => output (withNoise f ν) Subtype.val ω.1.2.1 (ω.2 l)) ≤
      disagreements f ω.1.2.1 fun l => output (withNoise f ν) Subtype.val ω.1.2.1 (ω.2 l)
  have rare (g) : Rare (q p) (Beats · g) := Rare.prod (Q := fun ω ω' => Beats (ω, ω') g) fun ω => by
    by_cases never : ∀ ω', ¬Beats (ω, ω') g
    · exact rare_of_forall_not _ never
    obtain ⟨_, wrong, -⟩ := Classical.not_forall_not.1 never
    have differ := pr_rates_differ reads (isEdges_val distinct _ k) wrong.1 (by simpa using room) wrong.2
    simp only [Fintype.card_fin, Ne, mean_withNoise_eq_iff low] at differ
    exact (rare_disagreements_le (ν := ν) gap.le (by linarith) hM.le (eJ p) differ).mono fun _ => And.right
  have beaten := Law.pr_exists_le_card_mul_const _ rare
  rw [Fintype.card_fin] at beaten
  let σ : S.Attempts distinct D (G p) p × (Fin (J p) → Edges distinct (2 ^ (p.1 + k)) k × D) ≃
      (S.Ξ p × (S.I p → Fin (G p + 1))) × V (2 ^ (p.1 + k)) ×
        (S.I p ⊕ Fin (J p) → Edges distinct (2 ^ (p.1 + k)) k × D) :=
    ⟨fun ω => (ω.1.1, ω.1.2.1, Sum.elim ω.1.2.2 ω.2),
      fun ω => ((ω.1, ω.2.1, fun i => ω.2.2 (.inl i)), fun l => ω.2.2 (.inr l)),
      fun _ => rfl, fun _ => Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl))⟩
  rw [Solver.success, ← law_bijective σ.bijective, pr_law]
  refine le_trans ((pr_unif_fst _).ge.trans (Law.pr_mono _ fun ω found => ?_))
    ((Law.pr_or_le ..).trans (add_le_add le_rfl beaten))
  refine or_iff_not_imp_left.2 fun fails => ⟨_, ⟨found.1, fun right => fails ⟨found.1, (equivalent ..).2 right⟩⟩,
    (least ⟨p, ω.1.1, fun i => output (withNoise f ν) Subtype.val ω.1.2.1 ((σ ω).2.2 i)⟩ g).trans_eq ?_⟩
  show disagreements f (readBits _ (S.attempt (withNoise f ν) ω.1 g)) _ = _
  rcases found.2 with eq | ⟨symmetric, eq⟩ <;> rw [eq]
  · rfl
  · simp only [disagreements, fun z => (mean_withNoise_eq_iff low _ _).1 (symmetric z)]
    rfl

variable {Die : ℕ → Type} [∀ u, Finite (Die u)] [∀ u, Nonempty (Die u)] {ν : ∀ u, Die u → F2}

/-- **Whoever finds the key at one noise rate finds it at all lower rates, without being told the rate.** -/
theorem Achievable.findsKey_of_less_noise (h : Achievable k d T (·.FindsKey (withNoise f ν') distinct d))
    (reads : Reads (withNoise f ν')) (le : ∀ u, noiseRate (ν u) ≤ noiseRate ν') (low : noiseRate ν' < 1 / 2)
    (two : 2 ≤ d) : Achievable k d T fun S p => S.FindsKey (withNoise f (ν (p.1 + k))) distinct d p := fun c => by
  obtain ⟨S, K, G, hG, solves⟩ := h.exists_guesses (by omega) c
  obtain ⟨M, best⟩ := Solver.exists_best_attempt reads low
  obtain ⟨S', finds⟩ := best S hG (ptime_runRoot d)
  obtain ⟨u₁, root⟩ := exists_linear_le_root (4 * (k + 1)) (show 0 < d by omega)
  refine ⟨S', K + M * 2 ^ k * (8 * (k + 1)) ^ k, fun u₀ => ?_⟩
  obtain ⟨u, large, good⟩ := solves (u₀ + u₁)
  refine ⟨u, by omega, fun B enough => ?_⟩
  obtain ⟨count, ε, δ, wins, -, total, small, -, close, rare⟩ := good B enough
  obtain ⟨count', found⟩ := finds (u, B)
  have big := (Nat.le_mul_of_pos_right _ u.succ_pos).trans (root u (by omega))
  have combine {s s' x y t : ℝ} (_ : 1 - ε ≤ s) (_ : s ≤ s' + x + y) (_ : x ≤ δ) (_ : y ≤ δ) (_ : 3 * δ ≤ t) :
    1 - t ≤ s' := by linarith
  refine ⟨?_, combine wins (found (ν (u + k)) distinct (le _)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right _ big).trans (root_mul_root_le two u k)))) rare close total⟩
  rw [count', add_mul K]
  refine add_le_add count (le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) (show k + 1 ≤ 2 * k + 5 by omega)))))
  dsimp only
  generalize 2 ^ (u / d) = q
  rw [show 2 * ((k + 1) * (2 * (2 * q))) = 8 * (k + 1) * q by ring, mul_pow _ q]
  generalize (8 * (k + 1)) ^ k = y
  ring

/-- **Whoever tells the outputs from fair bits at one noise rate does so at all lower rates.** -/
theorem Achievable.distinguishes_of_less_noise {Q : D → F2}
    (h : Achievable k d T (·.Distinguishes (withNoise f ν') Q distinct)) (fair : noiseRate Q = 1 / 2)
    (le : ∀ u, noiseRate (ν u) ≤ noiseRate ν') (low : noiseRate ν' < 1 / 2) (pos : 0 < d) :
    Achievable k d T fun S p => S.Distinguishes (withNoise f (ν (p.1 + k))) Q distinct p := fun c => by
  obtain ⟨S, K, G, hG, solves⟩ := h.exists_guesses pos c
  have listed := S.listed
  have time := S.time
  refine ⟨⟨S.I, fun p => S.Ξ p × (S.I p → Fin (G p + 1)), fun p y => [decide (∃ g, S.retry p y g = [true])], listed,
    S.coins.prod (by ptime), .cons (.decide (by unfold Solver.retry; ptime)) .nil⟩, K,
    fun u₀ => (solves u₀).imp fun u => And.imp_right fun good B enough => (good B enough).imp_right ?_⟩
  rintro ⟨ε, δ, ⟨accepts, rejects⟩, nonneg, total, small, each, close, -⟩
  simp only [Solver.Distinguishes, Solver.success, List.singleton_inj, decide_eq_true_iff]
  constructor
  · obtain ⟨g, good⟩ := S.exists_good_attempt (distinct := distinct) (G := G (u, B)) (p := (u, B)) f (le (u + k)) low
      fun w _ => w = [true]
    refine le_trans ?_ (Law.pr_mono _ fun ω (h : S.attempt (withNoise f (ν (u + k))) ω g = [true]) => ⟨g, h⟩)
    linarith only [accepts, good, nonneg, total, small, close]
  · refine (Law.pr_exists_le_card_mul_const _ fun g => le_trans ?_ rejects).trans ?_
    · refine sub_nonpos.1 ((le_abs_self _).trans
        ((S.attempt_close (P := fun _ => Q) (δ := 0) g (fun _ => ?_) fun w _ => w = [true]).trans_eq (mul_zero _)))
      rw [show mean (fun _ => Q) _ = 1 / 2 from fair]
      norm_num
    · rw [Fintype.card_fin]
      linarith only [each, nonneg, total]

end NoAdvice
