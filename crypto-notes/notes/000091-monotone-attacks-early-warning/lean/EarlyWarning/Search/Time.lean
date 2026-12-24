import EarlyWarning.Search.Counter
import EarlyWarning.Search.Decoder

/-!
# Step 4: the running time

The total is the paper's, but it is divided differently. Preparing and counting a run takes less than `2 ^ 35` steps,
half of what the paper allows. This pays for a plainer Gaussian elimination, which takes `37 * 2 ^ 46`.
-/

noncomputable section
namespace EarlyWarning.Search
open Matrix

variable {ops : Set (ℕ → ℕ → ℕ)} {D : TopRows → Law Bool} {T : ℝ} {α ι κ : Type} [Words α] [Fintype ι] [Fintype κ]

theorem computes_keep {c : α → κ → Bool} {v : α → κ → 𝔽} (hc : IsWiring c) (hv : IsWiring v) :
    Computes (fun x => keep (c x) (v x)) (Fintype.card κ * 18) :=
  .pi fun p => ((Computes.ite (c := fun x => c x p = true) (by simpa using (hc.eval p).computes) (hv.eval p).computes
    (IsWiring.const 0).computes).mono (by norm_num)).congr fun x => (Set.indicator_apply {p | c x p} (v x) p).symm

theorem computes_keepColumns {c : α → κ → Bool} {A : α → Matrix ι κ 𝔽} (hc : IsWiring c) (hA : IsWiring A) :
    Computes (fun x => keepColumns (c x) (A x)) (Fintype.card ι * (Fintype.card κ * 18)) :=
  Computes.pi (β := κ → 𝔽) fun i => computes_keep hc (.pi (hA.entry i))

theorem isWiring_splitRows : IsWiring splitRows :=
  have input : IsWiring fun x : ParityCheck × Syndrome => x := .id
  .prodMk (.prodMk (.matrix fun _ _ => input.fst.entry _ _) (.pi fun _ => input.snd.eval _))
    (.prodMk (.matrix fun _ _ => input.fst.entry _ _) (.pi fun _ => input.snd.eval _))

theorem computes_disturb : Computes (fun p : Disturbance × TopRows × NineRows => disturb p.1 p.2.1 p.2.2) (19 * 2 ^ 30) := by
  have input : IsWiring fun p : Disturbance × TopRows × NineRows => p := .id
  have right : IsWiring fun p : Disturbance × TopRows × NineRows => p.1.toCols₂ := .matrix fun _ _ => input.fst.entry _ _
  have left : IsWiring fun p : Disturbance × TopRows × NineRows => p.1.toCols₁ := .matrix fun _ _ => input.fst.entry _ _
  have square : IsWiring fun p : Disturbance × TopRows × NineRows => p.2.1.1.toRows₁ := .matrix fun _ _ => input.snd.fst.fst.entry _ _
  have subtract : Computes (fun p : Matrix (Fin 9) (Fin k) 𝔽 × Matrix (Fin 9) (Fin k) 𝔽 => p.1 - p.2) _ :=
    .matrix fun i j => (IsWiring.id.fst.entry i j).computes.sub (IsWiring.id.snd.entry i j).computes
  refine ((input.snd.snd.fst.computes.matrixAdd
      (subtract.comp ((right.computes.matrixMul square.computes).pair left.computes))).pair
    (input.snd.snd.snd.computes.vectorAdd
      (right.computes.mulVec (IsWiring.pi fun i : Fin k => input.snd.fst.snd.eval (.inl i)).computes))).mono ?_
  simp only [Fintype.card_fin]
  norm_num [k_eq]

theorem samples_rerandomize (time : RunsIn ops D T) :
    Samples ops (fun p : TopRows × NineRows => rerandomize D p.1 p.2) (T + 21 * 2 ^ 30) := by
  have input : IsWiring fun p : (TopRows × NineRows) × Matrix TopRow (Fin 9) 𝔽 => p := .id
  have prepare := (input.fst.fst.fst.computes.matrixAdd (input.snd.computes.matrixMul input.fst.snd.fst.computes)).pair
    (input.fst.fst.snd.computes.vectorAdd (input.snd.computes.mulVec input.fst.snd.snd.computes))
  refine ((Samples.unif (Matrix TopRow (Fin 9) 𝔽)).bind
    (g := fun (p : TopRows × NineRows) R => D (p.1.1 + R * p.2.1, p.1.2 + R *ᵥ p.2.2)) (time.samples.comp prepare)).mono ?_
  simp only [size_matrix, size_zmod, size_bool, Fintype.card_sum, Fintype.card_fin]
  rewrite [k_eq, J_eq]
  push_cast
  linarith

theorem samples_reaches {f : α → Law Bool} (time : Samples ops f T) {N : ℕ} (few : N < 2 ^ 128) (c : ℝ) :
    Samples ops (fun x => reaches N c (f x)) (N * (T + 2 ^ 14)) := by
  unfold reaches
  generalize ⌈N * c ^ 2⌉₊ = m
  have count := (computes_atLeast ((Fintype.card_fin N).trans_lt few) m).comp_wiring
    (fun p : α × (Fin N → Bool) => p.2) IsWiring.id.snd
  refine Samples.mono (Samples.map (time.iid (Fin N)) (T' := Fintype.card (Fin N) * 2 ^ 14) ?_) ?_
  · exact count
  · rw [Fintype.card_fin, mul_add]

theorem computes_solveOutside :
    Computes (fun p : (ParityCheck × Syndrome) × (Interval → Bool) => solveOutside p.1 p.2) (37 * 2 ^ 46) := by
  have input : IsWiring fun p : (ParityCheck × Syndrome) × (Interval → Bool) => p := .id
  have others : Computes (fun (p : (ParityCheck × Syndrome) × (Interval → Bool)) (j : Position) => !p.2 (interval j)) _ :=
    .pi fun j => (Computes.table not).comp (input.snd.eval (interval j)).computes
  have known : IsWiring fun p : (ParityCheck × Syndrome) × (Position → Bool) => p := .id
  have solve := (computes_solveLinear.comp ((computes_keepColumns known.snd known.fst.fst).pair known.fst.snd.computes)).share
    (g := fun p v => keep p.2 v) (computes_keep IsWiring.id.fst.snd IsWiring.id.snd)
  refine (solve.comp (input.fst.computes.pair others)).mono ?_
  rewrite [card_position, card_row, size_bool, Fintype.card_bool, q_eq]
  norm_num

/-- All the runs for one interval. -/
theorem samples_test (time : RunsIn ops D T) {N : ℕ} (few : N < 2 ^ 128) (c : ℝ) (I : Interval) :
    Samples ops (fun p : (ParityCheck × Syndrome) × Disturbance => reaches N c (trial D p.1 I p.2))
      (N * (T + 2 ^ 35) + 2 ^ 35) := by
  have input : IsWiring fun p : (ParityCheck × Syndrome) × Disturbance => p := .id
  have split := isWiring_splitRows.comp input.fst
  have disturbed :=
    computes_disturb.comp ((computes_keepColumns (.const fun p => decide (interval p = I)) input.snd).pair split.computes)
  have runs := (samples_reaches (samples_rerandomize time) few c).comp (split.fst.computes.pair disturbed)
  refine (runs.mono ?_).congr fun p => by rw [trial]
  rewrite [card_position, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_ofNat]
  linarith only [N.cast_nonneg (α := ℝ)]

/-- The shape of the decoder: draw something for each index, make a test for each index, and finish with the results. -/
theorem samples_tests {β γ : Type} [Words β] [Residues β] [Finite β] [Nonempty β] [Words γ] {T' : ℝ}
    (test : α → ι → β → Law Bool) (finish : α → (ι → Bool) → γ)
    (tests : ∀ i, Samples ops (fun p : α × β => test p.1 i p.2) T)
    (finishes : Computes (fun p : α × (ι → Bool) => finish p.1 p.2) T') :
    Samples ops (fun x => ((unif β).iid ι).bind fun B => (Law.pi fun i => test x i (B i)).map (finish x))
      (Fintype.card ι * (2 * size β) + (Fintype.card ι * T + T')) := by
  refine Samples.bind ((Samples.unif β).iid ι) (Samples.map (Samples.pi fun i => ?_) ?_)
  · exact ((tests i).comp_wiring fun p : α × (ι → β) => (p.1, p.2 i) :)
  · exact (finishes.comp_wiring fun p : (α × (ι → β)) × (ι → Bool) => (p.1.1, p.2) :)

/-- An interval gets at most `17 / θ²` runs, and the counter can hold their number. -/
theorem number_of_runs {θ : ℝ} (large : 1 / 2 ^ 109 ≤ θ ^ 2) (small : θ ^ 2 ≤ 1) :
    ⌈16 / θ ^ 2⌉₊ * θ ^ 2 ≤ 17 ∧ ⌈16 / θ ^ 2⌉₊ < 2 ^ 128 := by
  have pos : 0 < θ ^ 2 := lt_of_lt_of_le (by positivity) large
  have ceiling := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos (by norm_num : (0 : ℝ) < 16) pos).le).le pos.le
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at ceiling
  generalize ⌈16 / θ ^ 2⌉₊ = N at ceiling ⊢
  refine ⟨by linarith, (Nat.cast_lt (α := ℝ)).1 ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left large N.cast_nonneg]

/-- **Step 4.** -/
theorem decoder_runsIn (time : RunsIn ops D T) (long : 2 ^ 38 ≤ T) {θ : ℝ} (large : 1 / 2 ^ 109 ≤ θ ^ 2) (small : θ ^ 2 ≤ 1) :
    RunsIn ops (decoder D θ) (0.9 * 2 ^ 15 * T / θ ^ 2) := by
  have runs := number_of_runs large small
  have total (N few c) :=
    samples_tests (fun x I B => reaches N c (trial D x I B)) solveOutside (samples_test time few c) computes_solveOutside
  refine ((total _ runs.2 (√(acceptsUniform D) + 0.57 * θ)).congr (g := decoder D θ)
    fun x => by simp only [decoder, select]).runsIn.mono ?_
  rewrite [size_matrix, size_fun, size_zmod, card_position, Fintype.card_fin, Fintype.card_fin,
    le_div_iff₀ (lt_of_lt_of_le (by positivity) large)]
  push_cast
  linarith only [long, small, mul_le_mul_of_nonneg_right runs.1 (by linarith only [long] : 0 ≤ T + 2 ^ 35)]

end EarlyWarning.Search
