import OneInstance.Scheme.Sampler

/-!
# The hybrid argument (Lemma 7.2)

The syndromes are replaced by uniform vectors one at a time. If no test sees a gap of more than `ε` between square roots,
then each replacement costs `ε`, and a factor `√ρ` for the ties in Sample. No costs are mentioned in this file.
-/

noncomputable section
namespace OneInstance.Parameters
open Matrix

variable (P : Parameters) {k J : ℕ} {O : Type} {ε : ℝ}

/-- The test has `√p₁ - √p₀ ≤ ε`. -/
def GapAtMost (D : P.Test) (ε : ℝ) : Prop := √(P.p₁ D) ≤ √(P.p₀ D) + ε

theorem gapAtMost_of_one_le (D : P.Test) (large : 1 ≤ ε) : P.GapAtMost D ε :=
  le_add_of_nonneg_of_le (Real.sqrt_nonneg _) <| le_trans
    (Real.sqrt_le_one.2 (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.mass_le_one _ _)) large

/-! ## A list of syndromes under one matrix -/

/-- The vectors of the hybrid number `i`: the first `i` are uniform, and the others are syndromes under `C`. -/
def hybrid (i : ℕ) (C : P.TestMatrix) (j : Fin k) : Law P.TestVector :=
  if j.val < i then unif _ else P.sample.map (syndrome C)

/-- The probability that `rest` accepts a uniform matrix with the vectors of the hybrid number `i`. -/
def hybridProb (rest : P.TestMatrix → (Fin k → P.TestVector) → Law Bool) (i : ℕ) : ℝ :=
  (unif P.TestMatrix).ex fun C => (Law.pi (P.hybrid i C)).ex fun v => (rest C v).mass true

/-- The test for the position `i`. -/
def positionTest (rest : P.TestMatrix → (Fin k → P.TestVector) → Law Bool) (i : Fin k) : P.Test := fun (C, y) =>
  (P.insertAt i C y).bind (rest C)

/-- Inserting a random vector at the position `i` changes the hybrid in that position only. -/
theorem ex_insertAt (i : Fin k) (C : P.TestMatrix) (ν : Law P.TestVector) (φ : (Fin k → P.TestVector) → ℝ) :
    (ν.ex fun y => (P.insertAt i C y).ex φ) = (Law.pi (Function.update (P.hybrid i C) i ν)).ex φ := by
  have inserted (y) : P.insertAt i C y = Law.pi (Function.update (P.hybrid i C) i (.pure y)) := by
    refine congrArg Law.pi (funext fun j => ?_)
    by_cases h : j = i <;> simp [h, hybrid]
  simp only [inserted, Law.pi_update, Law.ex_bind, Law.ex_map, Law.ex_pure]
  exact Law.ex_comm _ _ _

variable {P}

/-- One replacement. The test sees the hybrid `i + 1` on a uniform vector, and the hybrid `i` on the syndrome of an output
of Sample, which is within a factor `ρ` of a uniform secret vector. -/
theorem replace_one (listed : P ∈ sets) {rest : P.TestMatrix → (Fin k → P.TestVector) → Law Bool} {i : Fin k}
    (gap : P.GapAtMost (P.positionTest rest i) ε) :
    √(P.hybridProb rest i) ≤ √P.ρ * (√(P.hybridProb rest (i + 1)) + ε) := by
  have uniform : P.p₀ (P.positionTest rest i) = P.hybridProb rest (i + 1) := by
    refine Law.ex_congr _ fun C => ?_
    have next : Function.update (P.hybrid i C) i (unif _) = P.hybrid (i + 1) C := funext fun j => by
      rcases eq_or_ne j i with rfl | other
      · simp [hybrid]
      · have : j.val ≠ i.val := fun h => other (Fin.ext h)
        rw [Function.update_of_ne other]
        exact if_congr (by omega) rfl rfl
    simp only [positionTest, Law.mass_bind, ex_insertAt, next]
  have honest : P.hybridProb rest i ≤ P.ρ * P.p₁ (P.positionTest rest i) := by
    rw [p₁, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun C => le_of_eq_of_le ?_ (sample_ex_le listed fun _ => Law.mass_nonneg _ _)
    have same := P.ex_insertAt i C (P.hybrid i C i) fun v => (rest C v).mass true
    rw [Function.update_eq_self] at same
    rw [← same, hybrid, ite_eq_right (lt_irrefl _)]
    rfl
  rw [← uniform]
  calc √(P.hybridProb rest i) ≤ √P.ρ * √(P.p₁ (P.positionTest rest i)) :=
        (Real.sqrt_le_sqrt honest).trans_eq (Real.sqrt_mul (zero_le_one.trans P.one_le_ρ) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Real.sqrt_nonneg _)

/-- All `k` replacements. -/
theorem replace_all (listed : P ∈ sets) (nonneg : 0 ≤ ε) (rest : P.TestMatrix → (Fin k → P.TestVector) → Law Bool)
    (gaps : ∀ i, P.GapAtMost (P.positionTest rest i) ε) :
    √((unif _).ex fun C => ((P.sample.map (syndrome C)).iid _).ex fun v => (rest C v).mass true)
      ≤ √P.ρ ^ k * (√((unif _).ex fun C => (unif _).ex fun v => (rest C v).mass true) + k * ε) := by
  have root : 1 ≤ √P.ρ := Real.one_le_sqrt.2 P.one_le_ρ
  have upTo (i : ℕ) (le : i ≤ k) : √(P.hybridProb rest 0) ≤ √P.ρ ^ i * (√(P.hybridProb rest i) + i * ε) := by
    induction i with
    | zero => simp
    | succ i before =>
      have step := replace_one listed (gaps ⟨i, le⟩)
      have earlier : i * ε ≤ √P.ρ * (i * ε) := le_mul_of_one_le_left (by positivity) root
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      exact (before (by omega)).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have first (C) : P.hybrid (k := k) 0 C = fun _ => P.sample.map (syndrome C) := funext fun j => ite_eq_right (by omega)
  have last (C) : P.hybrid (k := k) k C = fun _ => unif _ := funext fun j => ite_eq_left j.2
  rw [unif_fun (Fin k)]
  simpa only [hybridProb, first, last] using upTo k le_rfl

/-! ## The key, and then each challenge -/

/-- The outcome when the key is uniform and the challenges are honest. -/
def uniformKey (P : Parameters) (X : P.Experiment J O) : Law O :=
  (unif P.TestMatrix).bind fun Â => (P.challenges J Â).bind (X Â)

open Classical in
theorem mass_map_decide (μ : Law O) (F : O → Prop) : (μ.map fun o => decide (F o)).mass true = μ.pr F := by
  simp only [Law.mass_map, decide_eq_true_eq]

/-- The public key is a list of `ℓA` syndromes, without their last rows. -/
theorem replace_key (listed : P ∈ sets) (nonneg : 0 ≤ ε) {X : P.Experiment J O} {F : O → Prop}
    (gaps : ∀ i, P.GapAtMost (P.keyTest X F i) ε) :
    √((P.real X).pr F) ≤ √P.ρ ^ P.ℓA * (√((P.uniformKey X).pr F) + P.ℓA * ε) := by
  have all := replace_all listed nonneg
    (fun C v => (P.withKey X (C.toRows₁, fun i => v i ∘ .inl)).map fun o => @decide (F o) (Classical.dec _)) gaps
  simp only [mass_map_decide] at all
  refine le_of_eq_of_le (congrArg _ ?_) (all.trans_eq (congrArg (fun p => √P.ρ ^ P.ℓA * (√p + P.ℓA * ε)) ?_))
  · -- The first rows of a uniform matrix are a uniform `A`.
    have top := law_of_surjective (.mk' (fun C : P.TestMatrix => C.toRows₁) fun _ _ => rfl)
      fun A => ⟨fromRows A 0, rfl⟩
    simp only [real, scheme, Law.bind_eq, Law.pure_eq, Law.pr_bind, Law.ex_bind, Law.ex_pure, Law.iid, Law.pi_map,
      Law.ex_map]
    exact (ex_unif_comp top _).symm
  · -- A uniform `A` and uniform vectors make a uniform `Â`.
    have whole := law_of_surjective
      (.mk' (fun x : P.TestMatrix × (Fin P.ℓA → P.TestVector) => P.keyMatrix (x.1.toRows₁, fun i => x.2 i ∘ .inl))
        fun _ _ => by ext (i | i) j <;> rfl)
      fun Â => ⟨(fromRows Â.toRows₁ᵀ 0, fun i => Sum.elim (Â (.inr i)) 0), by ext (i | i) j <;> rfl⟩
    rw [uniformKey, Law.pr_bind, ← ex_unif_comp whole fun Â => ((P.challenges J Â).bind (X Â)).pr F, ex_unif_pair]
    rfl

/-- A challenge is a list of `ℓB` syndromes. -/
theorem replace_challenge (listed : P ∈ sets) (nonneg : 0 ≤ ε) {X : P.Experiment J O} {F : O → Prop} {c : Fin J}
    (gaps : ∀ j, P.GapAtMost (P.challengeTest X F c j) ε) :
    √((P.uniformKey X).pr F) ≤ √P.ρ ^ ℓB * (√((P.uniformAt X c).pr F) + ℓB * ε) := by
  have all := replace_all listed nonneg
    (fun C v => (P.withChallenge X c C v).map fun o => @decide (F o) (Classical.dec _)) gaps
  simp only [mass_map_decide] at all
  simp only [uniformKey, uniformAt, Law.pr_bind]
  refine le_of_eq_of_le (congrArg _ (Law.ex_congr _ fun Â => ?_)) all
  simp only [withChallenge, Law.pr_bind]
  exact (Law.ex_pi_update _ c _).trans (Law.ex_comm _ _ _)

/-- **Lemma 7.2,** from the gaps of its tests. The key is replaced once, for the union of the events. Each challenge is
replaced for its own event, and adding up the `J` probabilities multiplies their square root by `√J`. -/
theorem hybrid_of_gaps (listed : P ∈ sets) (nonneg : 0 ≤ ε) {X : P.Experiment J O} {F : Fin J → O → Prop} {p : ℝ}
    (rare : ∀ c, (P.uniformAt X c).pr (F c) ≤ p) (keyGaps : ∀ i, P.GapAtMost (P.keyTest X (fun o => ∃ c, F c o) i) ε)
    (challengeGaps : ∀ c j, P.GapAtMost (P.challengeTest X (F c) c j) ε) :
    √((P.real X).pr fun o => ∃ c, F c o) ≤ √P.ρ ^ P.ℓ * (√(J * p) + (P.ℓA + ℓB * √J) * ε) := by
  set bound := √P.ρ ^ ℓB * (√p + ℓB * ε)
  have each (c) : (P.uniformKey X).pr (F c) ≤ bound ^ 2 :=
    (Real.sqrt_le_left (by positivity)).1 <| (replace_challenge listed nonneg (challengeGaps c)).trans <|
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt (rare c)]) (by positivity)
  have union : √((P.uniformKey X).pr fun o => ∃ c, F c o) ≤ √J * bound := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt J.cast_nonneg]
    simpa only [Fintype.card_fin] using Law.pr_exists_le_card_mul_const _ each
  have slack : P.ℓA * ε ≤ √P.ρ ^ ℓB * (P.ℓA * ε) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (Real.one_le_sqrt.2 P.one_le_ρ))
  calc _ ≤ √P.ρ ^ P.ℓA * (√J * bound + √P.ρ ^ ℓB * (P.ℓA * ε)) :=
        (replace_key listed nonneg keyGaps).trans (mul_le_mul_of_nonneg_left (add_le_add union slack) (by positivity))
    _ = _ := by rw [Real.sqrt_mul J.cast_nonneg, ℓ, pow_add]; simp only [bound]; ring

end OneInstance.Parameters
