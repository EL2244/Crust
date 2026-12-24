import CostOfPrivacy.Sampling.MaxInfo
import CostOfPrivacy.Sampling.Paste
import CostOfPrivacy.Sampling.Spread
import Shared.Probability.Coupling

/-!
# Choosing a transcript (Lemma 6.9)

Run the protocol on uniform inputs with a careless dealer, who samples the parties' strings independently. The parties
are then independent, and stay so given a transcript. Some transcript is at least as likely in real executions as in
careless ones, and for that transcript independent records match often.
-/

noncomputable section

namespace CostOfPrivacy

open Finset

variable {k n : ℕ} {R M : Type}

/-- What we write down about one party's part in an execution. -/
@[ext] structure Record (n : ℕ) (R : Type) where
  input : Str n
  dealt : R
  output : Bit

/-- The inputs in a tuple of records. -/
def inputs (v : Fin k → Record n R) : Inputs k n := fun j => (v j).input

/-- Records match if the dealer could have dealt their strings together. -/
def Match (D : Correlation k R) (v : Fin k → Record n R) : Prop := (fun j => (v j).dealt) ∈ D.support

/-- The parties in `I` have the same records in `v'` as in `v`. So `P.pr (Agree I v)` is the paper's `P(v_I)`. -/
def Agree {V : Type} (I : Finset (Fin k)) (v v' : Fin k → V) : Prop := Set.EqOn v' v I

/-- The transcripts of all channels. -/
abbrev Transcript (k : ℕ) (M : Type) := ∀ i j : Fin k, i ≠ j → List (M × M)

namespace Protocol

variable (π : Protocol k n R M) (D : Correlation k R)

def transcript (e : π.Execution) : Transcript k M := fun i j _ => π.channel e i j

def records (e : π.Execution) (j : Fin k) : Record n R := ⟨(e j).input, (e j).dealt, π.result e j⟩

/-- A real execution on uniform inputs. -/
def real : Law π.Execution := (unif (Inputs k n)).bind (π.run D)

/-- What party `j` starts with. With the careless dealer, these are independent. -/
def careless (j : Fin k) : Law (Start n R π.Coins) :=
  ((unif (Str n)).prod ((D.map (· j)).prod (π.coins j))).map fun w => ⟨w.1, w.2.1, w.2.2⟩

/-- The paper's `P`: the records of a real execution, given its transcript. -/
def given (τ : Transcript k M) : Law (Fin k → Record n R) := ((π.real D).cond (π.transcript · = τ)).map π.records

/-- The probability, on input `x`, of the transcript `τ` together with the records `v` for the parties in `I`. -/
def likelihood (τ : Transcript k M) (I : Finset (Fin k)) (v : Fin k → Record n R) (x : Inputs k n) : ℝ :=
  (π.run D x).pr fun e => π.transcript e = τ ∧ Agree I v (π.records e)

variable {π D} {τ : Transcript k M}

/-! ## The executions with one transcript form a rectangle -/

theorem transcript_eq_iff {e : π.Execution} : π.transcript e = τ ↔ ∀ j, ∃ e', π.transcript e' = τ ∧ e' j = e j := by
  refine ⟨fun h j => ⟨e, h, rfl⟩, fun h => ?_⟩
  choose e' fits start using h
  obtain rfl : (fun j => e' j j) = e := funext start
  have pasted := view_paste e' fun i j ne => congrFun₃ ((fits i).trans (fits j).symm) i j ne
  exact funext₃ fun i j ne => ((view_eq_iff.1 (pasted j)).2 i ne).trans (congrFun₃ (fits j) i j ne)

/-- **Lemma 6.4.** The probability of a transcript and outputs is a product, with one factor for each party, which
depends on the transcript only through that party's channels. -/
theorem rectangle (π : Protocol k n R M) :
    ∃ α : ∀ j : Fin k, (∀ i, i ≠ j → List (M × M) × List (M × M)) → Str n → R → Bit → ℝ,
      (∀ j t y r b, 0 ≤ α j t y r b) ∧ ∀ (x : Inputs k n) (r : Fin k → R) (τ : Transcript k M) (s : Fin k → Bit),
        (π.run (Law.pure r) x).pr (fun e => π.transcript e = τ ∧ ∀ j, π.result e j = s j) =
          ∏ j, α j (fun i ne => (τ i j ne, τ j i ne.symm)) (x j) (r j) (s j) := by
  let Plays (j : Fin k) (t : ∀ i, i ≠ j → List (M × M) × List (M × M)) (y : Str n) (r : R) (b : Bit) (c : π.Coins) :=
    ∃ e : π.Execution, e j = ⟨y, r, c⟩ ∧ (∀ i ne, (π.channel e i j, π.channel e j i) = t i ne) ∧ π.result e j = b
  refine ⟨fun j t y r b => (π.coins j).pr (Plays j t y r b), fun _ _ _ _ _ => Law.pr_nonneg _ _, fun x r τ s => ?_⟩
  rw [run_eq, Law.pure_bind, Law.pr_map, ← Law.pr_pi_forall]
  refine Law.pr_congr _ fun c => ⟨fun ⟨fits, out⟩ j => ⟨_, rfl, fun i ne => fits ▸ rfl, out j⟩, fun h => ?_⟩
  choose e start fits out using h
  have pasted := view_paste e fun i j ne =>
    (congrArg Prod.snd (fits i j ne.symm)).trans (congrArg Prod.fst (fits j i ne)).symm
  rw [funext start] at pasted
  exact ⟨funext₃ fun i j ne => ((view_eq_iff.1 (pasted j)).2 i ne).trans (congrArg Prod.fst (fits j i ne)),
    fun j => (congrArg (π.output j) (pasted j)).trans (out j)⟩

/-- Given the transcript, a party's record depends only on what it started with. -/
theorem exists_record_of_start (π : Protocol k n R M) (τ : Transcript k M) :
    ∃ record : Fin k → Start n R π.Coins → Record n R,
      ∀ e, π.transcript e = τ → ∀ j, record j (e j) = π.records e j := by
  classical
  refine ⟨fun j s => ⟨s.input, s.dealt, if h : ∃ e, π.transcript e = τ ∧ e j = s then π.result h.choose j else 0⟩,
    fun e he j => Record.ext rfl rfl ?_⟩
  have h : ∃ e', π.transcript e' = τ ∧ e' j = e j := ⟨e, he, rfl⟩
  exact (dite_eq_left h).trans <| congrArg (π.output j) <|
    view_eq_iff.2 ⟨h.choose_spec.2, fun i ne => congrFun₃ (h.choose_spec.1.trans he.symm) i j ne⟩

/-! ## The careless dealer -/

theorem mass_real (e : π.Execution) : (π.real D).mass e =
    (∏ j, (unif (Str n)).mass (e j).input) * (D.mass (fun j => (e j).dealt) * ∏ j, (π.coins j).mass (e j).coins) := by
  have := ((unif (Inputs k n)).prod (D.prod (Law.pi π.coins))).mass_map_of_injective
    (f := fun w j => (⟨w.1 j, w.2.1 j, w.2.2 j⟩ : Start n R π.Coins))
    (Function.LeftInverse.injective (g := fun e => (fun j => (e j).input, fun j => (e j).dealt, fun j => (e j).coins))
      fun _ => rfl)
    (fun j => (e j).input, fun j => (e j).dealt, fun j => (e j).coins)
  rw [Law.mass_prod, Law.mass_prod, Law.mass_pi] at this
  exact this.trans (by rw [unif_fun, Law.mass_pi])

theorem mass_careless (j : Fin k) (s : Start n R π.Coins) :
    (π.careless D j).mass s = (unif (Str n)).mass s.input * (D.pr (· j = s.dealt) * (π.coins j).mass s.coins) := by
  refine (Law.mass_map_of_injective _ (f := fun w : _ × _ × _ => (⟨w.1, w.2.1, w.2.2⟩ : Start n R π.Coins))
    (Function.LeftInverse.injective (g := fun s => (s.input, s.dealt, s.coins)) fun _ => rfl)
    (s.input, s.dealt, s.coins)).trans ?_
  rw [Law.mass_prod, Law.mass_prod, Law.mass_map]

/-- The careless dealer gets lucky with probability `2 ^ (-maxInfo D)`. -/
theorem pr_real_le (E : π.Execution → Prop) : (π.real D).pr E ≤ 2 ^ maxInfo D * (Law.pi (π.careless D)).pr E := by
  refine Law.pr_le_mul_pr_of_mass_le (fun e => ?_) E
  simp only [mass_real, Law.mass_pi, mass_careless, prod_mul_distrib]
  rw [mul_left_comm (2 ^ maxInfo D : ℝ), ← mul_assoc (2 ^ maxInfo D : ℝ)]
  gcongr
  exact mass_le_two_rpow_maxInfo D _

variable (π D) in
/-- The conclusion of Lemma 6.9: the records of executions with transcript `τ` can be sampled independently, from
the distributions `Q j`. -/
structure Samples (τ : Transcript k M) (Q : Fin k → Law (Record n R)) : Prop where
  possible : 0 < (π.real D).pr (π.transcript · = τ)
  /-- Real records are not too rare among independent samples. -/
  plentiful : ∀ I v, (π.given D τ).pr (Agree I v) ≤ 2 ^ maxInfo D * ∏ j ∈ I, (Q j).mass (v j)
  /-- Samples that match make up a real execution. -/
  real_of_match : ∀ v, (∀ j, v j ∈ (Q j).support) → Match D v → v ∈ (π.given D τ).support

variable (π D) in
/-- **Lemma 6.9.** -/
theorem exists_samples : ∃ τ Q, π.Samples D τ Q := by
  obtain ⟨τ, possible, likelier⟩ : ∃ τ ∈ ((π.real D).map π.transcript).support,
      ((Law.pi (π.careless D)).map π.transcript).mass τ ≤ ((π.real D).map π.transcript).mass τ :=
    exists_le_of_sum_le (Law.support_nonempty _) (by rw [Law.sum_support_mass, ← Law.pr_mem]; exact Law.pr_le_one _ _)
  have real_pos : 0 < (π.real D).pr (π.transcript · = τ) := Law.mass_pos possible
  have careless_pos : 0 < (Law.pi (π.careless D)).pr (π.transcript · = τ) :=
    pos_of_mul_pos_right (real_pos.trans_le (pr_real_le _)) (by positivity)
  -- Given the transcript, the careless dealer's parties are still independent.
  obtain ⟨ν, independent⟩ : ∃ ν : Fin k → Law _, (Law.pi (π.careless D)).cond (π.transcript · = τ) = Law.pi ν := by
    obtain ⟨e, he, fits⟩ := Law.pr_pos_iff.1 careless_pos
    rw [funext fun e => propext (transcript_eq_iff (π := π) (τ := τ) (e := e))]
    exact ⟨_, Law.pi_cond (E := fun j s => ∃ e', π.transcript e' = τ ∧ e' j = s) fun j =>
      Law.pr_pos_iff.2 ⟨e j, Law.mem_support_pi.1 he j, e, fits, rfl⟩⟩
  obtain ⟨record, hrecord⟩ := π.exists_record_of_start τ
  refine ⟨τ, fun j => (ν j).map (record j), real_pos, fun I v => ?_, fun v sampled matched => ?_⟩
  · simp only [Law.mass_map]
    rw [← Law.pr_pi_forall_mem, ← independent, given, Law.pr_map, Law.pr_cond real_pos, Law.pr_cond careless_pos,
      ← mul_div_assoc]
    refine div_le_div₀ (by positivity) (le_trans ?_ (pr_real_le _)) careless_pos likelier
    exact Law.pr_mono _ fun e h => ⟨h.1, fun j hj => (hrecord e h.1 j).trans (h.2 hj)⟩
  · choose e he hv using fun j => Law.mem_support_map.1 (sampled j)
    obtain ⟨started, fits⟩ := (Law.mem_support_cond careless_pos).1 (independent ▸ Law.mem_support_pi.2 he)
    obtain rfl : π.records e = v := funext fun j => (hrecord e fits j).symm.trans (hv j)
    refine Law.mem_support_map.2 ⟨e, (Law.mem_support_cond real_pos).2 ⟨?_, fits⟩, rfl⟩
    refine Law.mem_support_bind.2 ⟨_, mem_support_unif _, mem_support_run.2 ⟨fun _ => rfl, matched, fun j => ?_⟩⟩
    have := Law.mem_support.1 (Law.mem_support_pi.1 started j)
    rw [mass_careless] at this
    exact Law.mem_support.2 (right_ne_zero_of_mul (right_ne_zero_of_mul this))

/-! ## What correctness and privacy say about the records -/

theorem exists_run_of_mem_given {v : Fin k → Record n R} (hv : v ∈ (π.given D τ).support) :
    ∃ e ∈ (π.run D (inputs v)).support, π.records e = v := by
  obtain ⟨e, he, rfl⟩ := Law.mem_support_map.1 hv
  obtain ⟨x, -, he⟩ := Law.mem_support_bind.1 (Law.support_cond_subset _ _ he)
  exact ⟨e, by rwa [show inputs (π.records e) = x from funext (mem_support_run.1 he).1], rfl⟩

theorem match_of_mem_given {v : Fin k → Record n R} (hv : v ∈ (π.given D τ).support) : Match D v := by
  obtain ⟨e, he, rfl⟩ := exists_run_of_mem_given hv
  exact (mem_support_run.1 he).2.1

variable {Q : Fin k → Law (Record n R)}

theorem Samples.mem_support (h : π.Samples D τ Q) {v : Fin k → Record n R} (hv : v ∈ (π.given D τ).support)
    (j : Fin k) : v j ∈ (Q j).support := by
  have := (Law.pr_pos_iff.2 ⟨v, hv, fun _ _ => rfl⟩).trans_le (h.plentiful {j} v)
  rw [prod_singleton] at this
  exact Law.mem_support.2 (right_ne_zero_of_mul this.ne')

/-- In a correct protocol, every match gives a true value of the function (Lemma 8.2(a)). -/
theorem Samples.correct (h : π.Samples D τ Q) {f : Fn k n}
    (correct : ∀ x, (π.run D x).pr (fun e => ∑ j, π.result e j = f x) = 1) (v : Fin k → Record n R)
    (sampled : ∀ j, v j ∈ (Q j).support) (matched : Match D v) : ∑ j, (v j).output = f (inputs v) := by
  obtain ⟨e, he, rfl⟩ := exists_run_of_mem_given (h.real_of_match v sampled matched)
  exact Law.pr_eq_one_iff.1 (correct _) e he

/-- Every channel has an end other than `j`. So what is hidden from all parties but `j` together is also hidden from
someone who knows the transcript and some of their records. -/
theorem likelihood_eq {S I : Finset (Fin k)} {j : Fin k} {x x' : Inputs k n} (same : π.viewOf D S x = π.viewOf D S x')
    (others : ∀ i ≠ j, i ∈ S) (hj : j ∉ I) (v : Fin k → Record n R) :
    π.likelihood D τ I v x = π.likelihood D τ I v x' := by
  refine pr_eq_of_determined same _ fun e e' views ⟨fits, agree⟩ => ?_
  have view (i) (ne : i ≠ j) : π.view e' i = π.view e i := (congrFun views ⟨i, others i ne⟩).symm
  refine ⟨(funext₃ fun a b ne => ?_).trans fits, fun i hi => Eq.trans ?_ (agree hi)⟩
  · by_cases hb : b = j
    · exact channel_eq_comm ((view_eq_iff.1 (view a (hb ▸ ne))).2 b ne.symm)
    · exact (view_eq_iff.1 (view b hb)).2 a ne
  · have := view i fun e => hj (e ▸ hi)
    simp only [records, result, this, (view_eq_iff.1 this).1]

/-- Records whose likelihood is spread over `N` inputs are matched with any one input at most `1 / N` of the time. -/
theorem Samples.spread (h : π.Samples D τ Q) {I : Finset (Fin k)} {v : Fin k → Record n R} {N : ℝ}
    (spread : Spread N (π.likelihood D τ I v)) (x : Inputs k n) :
    N * (π.given D τ).pr (fun v' => Agree I v v' ∧ inputs v' = x) ≤ (π.given D τ).pr (Agree I v) := by
  simp only [given, Law.pr_map, Law.pr_cond h.possible, ← mul_div_assoc, ← and_assoc]
  exact div_le_div_of_nonneg_right (Spread.pr_le spread (input := fun e => inputs (π.records e))
    (fun x e he => funext (mem_support_run.1 he).1) x) h.possible.le

end Protocol

end CostOfPrivacy
