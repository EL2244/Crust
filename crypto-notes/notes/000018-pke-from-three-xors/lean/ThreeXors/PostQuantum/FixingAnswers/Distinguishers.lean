import ThreeXors.PostQuantum.FixingAnswers.Guessing
import ThreeXors.PostQuantum.FixingAnswers.Compactness
import ThreeXors.PostQuantum.FixingAnswers.Programs
import Shared.Quantum.Circuits.Attackers
import Shared.Complexity.Bits.Strings

/-! # The table of answers, and why it distinguishes

There are uncountably many quantum circuits of each size, once gates or advice may be arbitrary, so we cannot give each
a name. But there are few *tasks*, that is, pairs of distributions with small samplers. For each task we take a nearly
optimal quantum distinguisher and make several copies of it. The table holds one answer of each copy to each input. On
average a copy distinguishes as well as the original, so almost surely one of them does nearly as well. This is a form
of Proposition 30.10(b). -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography Shared.Quantum
variable (Q : Set QGate) (advice : Advice)

/-! ## The table -/

/-- A task of size w consists of two samplers, each with w coins, w gates and w outputs. -/
abbrev SamplerPair (w : ℕ) : Type := SmallMap (Str w) (Str w) w × SmallMap (Str w) (Str w) w

/-- The signed advantage of the test D on the two distributions of a task. -/
def taskGap {w : ℕ} (θ : SamplerPair w) (D : Str w → Law F2) : ℝ := gap (law θ.1.1) (law θ.2.1) D

/-- D is nearly optimal for the task among the quantum circuits of size w + 2. The two spare gates suffice for a
constant. -/
def IsNearlyBest {w : ℕ} (θ : SamplerPair w) (D : Str w → Law F2) : Prop :=
  HasQCirc Q advice D (w + 2) ∧ ∀ D', HasQCirc Q advice D' (w + 2) → taskGap θ D' ≤ taskGap θ D + 1 / (2 * w + 1)

/-- A nearly optimal quantum distinguisher, chosen once for each task. -/
def nearlyBest {w : ℕ} (θ : SamplerPair w) : Str w → Law F2 := Classical.epsilon (IsNearlyBest Q advice θ)

/-- The number of copies of each distinguisher. -/
def copies (w : ℕ) : ℕ := 6 * w * (47 * w ^ 2)

/-- A gate is named by a size w, a task of that size and the number of a copy. It reads w bits. -/
abbrev GateName : Type := Σ w, SamplerPair w × Fin (copies w)

/-- An entry of the table is indexed by the name of a gate and an input to it. -/
abbrev Entry : Type := Query fun ν : GateName => ν.1

/-- Each entry of the table is drawn by running the distinguisher once. -/
def answers (q : Entry) : Law F2 := nearlyBest Q advice q.1.2.1 q.2

/-- The gates that look up the table τ. One that reads w bits costs 2w. -/
def gatesOf (τ : Entry → F2) : GateSet := fun w k g =>
  0 < k ∧ w = k ∧ ∃ label : SamplerPair k × Fin (copies k), g = fun y => τ ⟨⟨k, label⟩, y⟩

variable {Q advice} {w : ℕ}

/-- A form of Lemma 30.8(a): a task of size w is written in O(w²) bits. -/
theorem few_tasks (w : ℕ) : Few (SamplerPair w) (44 * w ^ 2) := by
  have width : len (Str w) = w := by simp
  have samplers : Few (SmallMap (Str w) (Str w) w) (22 * w ^ 2) := few_smallMaps (by omega) width.le
  exact (samplers.prod samplers).mono (by omega)

/-- A nearly optimal distinguisher exists, since advantages are bounded and there is at least one circuit. -/
theorem isNearlyBest_nearlyBest (hQ : toffoliHadamard ⊆ Q) (θ : SamplerPair w) :
    IsNearlyBest Q advice θ (nearlyBest Q advice θ) := by
  refine Classical.epsilon_spec (p := IsNearlyBest Q advice θ) ?_
  have constant : HasQCirc Q advice (fun _ : Str w => Law.pure (0 : F2)) (w + 2) :=
    (((IsProj.const (0 : F2)).hasCirc (s := 0)).hasQCirc hQ).mono (by rw [len_F2]; omega)
  obtain ⟨top, lub⟩ := Real.exists_isLUB (s := taskGap θ '' {D | HasQCirc Q advice D (w + 2)}) ⟨_, _, constant, rfl⟩
    ⟨1, by rintro _ ⟨D, -, rfl⟩; exact gap_le_one ..⟩
  obtain ⟨_, ⟨D, small, rfl⟩, near, -⟩ := lub.exists_between_sub_self (ε := (1 / (2 * w + 1) : ℝ)) (by positivity)
  exact ⟨D, small, fun D' small' => by linarith [lub.1 ⟨D', small', rfl⟩]⟩

/-! ## Some copy distinguishes -/

variable (Q advice) in
/-- With the answers τ, some copy of the distinguisher does nearly as well on the task as the distinguisher itself. -/
def HasGoodCopy (θ : SamplerPair w) (τ : Entry → F2) : Prop :=
  ∃ h, taskGap θ (nearlyBest Q advice θ) - 1 / (2 * w) < taskGap θ fun y => .pure (τ ⟨⟨w, θ, h⟩, y⟩)

/-- Drawing all answers in advance does not change the advantage, on average. -/
theorem ex_gap_fixed {X : Type} [Finite X] (μ ν : Law X) (D : X → Law F2) :
    ((Law.pi D).ex fun f => gap μ ν fun x => .pure (f x)) = gap μ ν D := by
  have each (μ : Law X) : ((Law.pi D).ex fun f => (μ.bind fun x => .pure (f x)).pr (· = 1)) = (μ.bind D).pr (· = 1) :=
    (Law.ex_comm (Law.pi D) μ fun f x => (Law.pure (f x)).pr (· = 1)).trans
      (Law.ex_congr μ fun x => Law.ex_pi_apply D x fun b => (Law.pure b).pr (· = 1))
  exact (Law.ex_sub ..).trans (congrArg₂ (· - ·) (each μ) (each ν))

/-- One copy loses less than 1/(2w) of the advantage with probability at least 1/(6w), by Markov's inequality. -/
theorem pr_bad_copy_le {X : Type} [Finite X] (pos : 0 < w) (μ ν : Law X) (D : X → Law F2) :
    ((Law.pi D).pr fun f => ¬gap μ ν D - 1 / (2 * w) < gap μ ν fun x => .pure (f x)) ≤ 1 - 1 / (6 * w : ℕ) := by
  have one_le : (1 : ℝ) ≤ w := by exact_mod_cast pos
  have markov := (Law.pi D).ex_sub_le_mul_pr_gt (fun f => gap_le_one μ ν fun x => .pure (f x)) (gap μ ν D - 1 / (2 * w))
  have range : 1 - (gap μ ν D - 1 / (2 * w)) ≤ 3 := by
    have : (1 : ℝ) / (2 * w) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith [gap_le_one ν μ D, gap_swap μ ν D]
  have third : (1 : ℝ) / (2 * w) = 3 * (1 / (6 * w : ℕ)) := by push_cast; field_simp; ring
  have good := markov.trans (mul_le_mul_of_nonneg_right range (Law.pr_nonneg _ _))
  rw [ex_gap_fixed] at good
  rw [Law.pr_not]
  linarith

/-- The copies are independent, so it is exponentially unlikely that all of them are bad. -/
theorem likely_hasGoodCopy (pos : 0 < w) (θ : SamplerPair w) :
    Likely (answers Q advice) (1 / 2 ^ (47 * w ^ 2)) (HasGoodCopy Q advice θ) := by
  let D := nearlyBest Q advice θ
  let bad (f : Str w → F2) : Prop := ¬taskGap θ D - 1 / (2 * w) < taskGap θ fun y => .pure (f y)
  refine .of_bad (fun i : Fin (copies w) × Str w => ⟨⟨w, θ, i.1⟩, i.2⟩) ?_ (fun ρ => ∀ h, bad fun y => ρ (h, y))
    (fun τ absent => not_exists.1 absent) ?_
  · rintro ⟨h, y⟩ ⟨h', y'⟩ same
    cases same
    rfl
  -- Distinct copies use distinct entries, so the probabilities that they are bad multiply.
  have independent : ((Law.pi fun i : Fin (copies w) × Str w => D i.2).pr fun ρ => ∀ h, bad fun y => ρ (h, y)) =
      (Law.pi D).pr bad ^ copies w := by
    rw [Law.pi_uncurry]
    exact (Law.pr_iid_forall (ι := Fin (copies w)) (Law.pi D) bad).trans (by rw [Fintype.card_fin])
  have one : (Law.pi D).pr bad ≤ 1 - 1 / (6 * w : ℕ) := pr_bad_copy_le pos _ _ D
  have nonneg : (0 : ℝ) ≤ 1 / (6 * w : ℕ) := by positivity
  have all := pow_mul_two_pow_le (n := 6 * w) (y := 1) (by omega) ((Law.pi D).pr_nonneg bad) (by nlinarith) (47 * w ^ 2)
  exact independent.trans_le ((le_div_iff₀ (by positivity)).2 (all.trans_eq (one_pow _)))

/-! ## Padding a pair of distributions to a task -/

variable {X : Type} [Bits X]

/-- The string of w bits that holds the bits of x at the positions e. -/
def padded (e : Idx X ↪ Fin w) (x : X) : Str w := Function.extend e (bits x) 0

theorem isProj_padded (e : Idx X ↪ Fin w) : IsProj (padded e) := IsProj.extend e IsProj.id.bits (IsProj.const 0)

/-- A small sampler can be given exactly w coins and w outputs. -/
theorem exists_padded_sampler (e : Idx X ↪ Fin w) {μ : Law X} (h : HasSampler μ w) :
    ∃ f : SmallMap (Str w) (Str w) w, law f.1 = μ.map (padded e) := by
  obtain ⟨-, r, few, g, small, rfl⟩ := h
  have coins : law (resize w r) = unif (Str r) :=
    law_of_surjective (resize w r).toAddMonoidHom (Function.LeftInverse.surjective (resize_resize few))
  exact ⟨⟨fun ρ => padded e (g (resize w r ρ)), (isProj_padded e).comp_circ (small.comp_proj isProj_resize)⟩,
    law_comp coins fun ρ => padded e (g ρ)⟩

/-- A quantum distinguisher can ignore the padding at no cost. -/
theorem exists_padded_distinguisher (e : Idx X ↪ Fin w) {D : X → Law F2} {s : ℕ} (h : HasQCirc Q advice D s) :
    ∃ D' : Str w → Law F2, HasQCirc Q advice D' s ∧ ∀ x, D' (padded e x) = D x := by
  obtain ⟨g, circuit, computes⟩ := h
  let read (o : Idx F2 → Bool) : F2 := if o () then 1 else 0
  have read_write (b : F2) : read (toBools b) = b := by
    obtain rfl | rfl := F2.eq_zero_or_one b <;> simp [read, toBools]
  have write_read (o : Idx F2 → Bool) : toBools (read o) = o := funext fun (() : Unit) => by
    cases value : o () <;> simp [read, toBools, value]
  -- The same circuit runs on all strings, whether or not they encode an element of X.
  let run (v : Idx X → F2) : Law F2 := (g fun i => decide (v i = 1)).map read
  have raw : @HasQCirc Q advice (Idx X → F2) F2 ⟨Idx X, fun i v => v i⟩ _ run s := by
    refine ⟨g, circuit, fun v => ?_⟩
    simp only [run, Law.map_map, write_read, Law.map_id]
    rfl
  refine ⟨fun y => run fun i => y (e i), ?_, fun x => ?_⟩
  · let _ : Bits (Idx X → F2) := ⟨Idx X, fun i v => v i⟩
    exact raw.restrict (fun (y : Str w) i => y (e i)) (fun i => ⟨e i, ()⟩)
      (fun i j same => e.injective (congrArg Sigma.fst same)) fun _ _ => rfl
  · have input : (fun i => padded e x (e i)) = bits x := funext fun i => e.injective.extend_apply ..
    refine (congrArg run input).trans ((congrArg (Law.map · read) (computes x)).trans ?_)
    simp only [Law.map_map, read_write, Law.map_id]

/-! ## The gates simulate quantum distinguishers -/

/-- If every task of size w has a good copy, then a single gate of the table comes within 1/w of any quantum
distinguisher of size w. -/
theorem gap_le_of_hasGoodCopy (hQ : toffoliHadamard ⊆ Q) {τ : Entry → F2}
    (good : ∀ θ : SamplerPair w, HasGoodCopy Q advice θ τ) (pos : 0 < w) {μ ν : Law X} (hμ : HasSampler μ w)
    (hν : HasSampler ν w) {ε : ℝ} (indist : IndistWith (gatesOf τ) (2 * w) ε μ ν) {D : X → Law F2}
    (small : HasQCirc Q advice D w) : gap μ ν D ≤ ε + 1 / w := by
  -- Pad the two distributions to a task.
  obtain ⟨e⟩ : Nonempty (Idx X ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_idx, Fintype.card_fin]; exact hμ.1)
  obtain ⟨f, left⟩ := exists_padded_sampler e hμ
  obtain ⟨f', right⟩ := exists_padded_sampler e hν
  have same (A : Str w → Law F2) : taskGap (f, f') A = gap μ ν fun x => A (padded e x) := by
    rw [taskGap, left, right]
    rfl
  -- D is no better than the chosen distinguisher, which is no better than one of its copies, which is a single gate.
  obtain ⟨D', small', agrees⟩ := exists_padded_distinguisher e small
  have best := (isNearlyBest_nearlyBest (advice := advice) hQ (f, f')).2 D' (small'.mono (Nat.le_add_right ..))
  rw [same D', funext agrees] at best
  obtain ⟨h, copy⟩ := good (f, f')
  let gate (y : Str w) : F2 := τ ⟨⟨w, (f, f'), h⟩, y⟩
  have single : HasCircWith (gatesOf τ) gate (2 * w) := by
    have circuit := AddGatesWith.extra (G := gatesOf τ) (A := inputs (Str w)) w w gate (fun i y => y i) 0 .start
      ⟨pos, rfl, _, rfl⟩ fun i => .inl ⟨⟨i, ()⟩, rfl⟩
    exact hasCircWith_F2.2
      ⟨_, by omega, _, circuit, .inl (funext fun y => congrArg gate (funext fun i => (add_zero _).symm))⟩
  have fooled : (taskGap (f, f') fun y => .pure (τ ⟨⟨w, (f, f'), h⟩, y⟩)) ≤ ε :=
    (same _).trans_le (abs_sub_le_iff.1 (indist _ (single.comp_proj (isProj_padded e)))).1
  have wpos : (0 : ℝ) < w := Nat.cast_pos.2 pos
  have smaller : (1 : ℝ) / (2 * w + 1) ≤ 1 / (2 * w) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have halves : (1 : ℝ) / (2 * w) + 1 / (2 * w) = 1 / w := by field_simp; ring
  linarith

/-- If every task has a good copy, then the gates of the table simulate quantum distinguishers. -/
theorem simulates_gatesOf (hQ : toffoliHadamard ⊆ Q) {τ : Entry → F2}
    (good : ∀ w, 0 < w → ∀ θ : SamplerPair w, HasGoodCopy Q advice θ τ) : Simulates (gatesOf τ) Q advice := by
  intro X _ μ ν w ε pos hμ hν indist D small
  exact advantage_le_of_gap_le (gap_le_of_hasGoodCopy hQ (good w pos) pos hμ hν indist small)
    (gap_le_of_hasGoodCopy hQ (good w pos) pos hν hμ (fun A hA => (abs_sub_comm ..).trans_le (indist A hA)) small)

end ThreeXors.PostQuantum.FixingAnswers
