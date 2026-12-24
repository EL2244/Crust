import EitherKEM.LWE.Experiment
import Shared.Probability.Concentration.Jensen
/-!
# The attacker learns nothing unless the experiment stops (Step 4 of Theorem 11.5)

For a given input of the attacker, the real and the random game differ only in the pre-keys at the head of the streams
of the challenges. The punctured run never reads these streams, so Lemma 11.2 applies.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum Matrix ShannonKEM.KEM
open ShannonKEM (Bits)
open OneInstance (ℓB)
variable {L : Level} (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J)

/-- The real and the random game differ by no more than Lemma 11.2 allows. Here `p false` is the probability of a stop,
and `p true` that of a stop at a measurement. -/
structure NeedsAStop (Δ : ℕ) (game p : Bool → ℝ) : Prop where
  nonneg : 0 ≤ p true
  bound : |game true - game false| ≤ p false + √(8 * Δ * p true)

/-- This survives averaging, since the square root is concave. -/
theorem NeedsAStop.ex {Ω : Type} {Δ : ℕ} (μ : Law Ω) {game p : Ω → Bool → ℝ} (h : ∀ ω, NeedsAStop Δ (game ω) (p ω)) :
    NeedsAStop Δ (fun real => μ.ex (game · real)) fun measured => μ.ex (p · measured) where
  nonneg := μ.ex_nonneg _ fun ω => (h ω).nonneg
  bound := (μ.abs_ex_sub_le fun ω => (h ω).bound).trans <| by
    rw [Law.ex_add, ← Law.ex_const_mul]
    exact add_le_add le_rfl (μ.jensen_sqrt fun ω _ => mul_nonneg (by positivity) (h ω).nonneg)

theorem NeedsAStop.le {Δ : ℕ} {game p root : Bool → ℝ} (h : NeedsAStop Δ game p) (le : ∀ b, √(p b) ≤ root b) :
    |game true - game false| ≤ root false ^ 2 + √(8 * Δ) * root true := by
  refine h.bound.trans (add_le_add (Real.sqrt_le_iff.1 (le false)).2 ?_)
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (le true) (Real.sqrt_nonneg _)

/-! ## The honest key and challenges, in the words of the companion paper (note 000059) -/

/-- The matrix `Â` for the recipient's vectors `e`. -/
def extended (A : L.SquareMatrix) (e : Fin L.ℓA → L.SecretVector) : L.lwe.TestMatrix :=
  L.lwe.keyMatrix (A, fun i => e i ∘ inl + A *ᵥ (e i ∘ inr))

/-- The syndromes of the senders' vectors, which are sampled from the bits `s`. -/
def masks (Â : L.lwe.TestMatrix) (s : Fin J → Bits (L.SamplePosition ℓB)) : Fin J → L.lwe.Challenge :=
  fun c j => OneInstance.syndrome Â (L.vectorsOf (s c) j)

/-- A body is a list of syndromes under `Â`, plus the message. -/
theorem body_eq (A : L.SquareMatrix) (e f) (μ : L.Message) :
    L.body A (L.syndromes A e) f μ = uncurry ((fun j => OneInstance.syndrome (extended A e) (f j)) + encode μ) := by
  funext (j, p)
  cases p
  · exact (add_zero _).symm
  · exact congrArg (· + _) (zero_add _).symm

theorem honest_eq (ω : Choices L J) (A e) (preKey : Fin J → Seed) (s) :
    honest A ⟨ω.seed, e, ω.ζ⟩ ω.point (fun c => preKey c ⧺ ω.tag c ⧺ s c) =
      ω.shown (extended A e) (masks (extended A e) s) := by
  refine congrArg (Shown.mk _ _) (funext fun c => congrArg (ω.point c ∘ inl ⧺ ω.tag c ⧺ pack ·) ?_)
  exact (congrArg (L.body A · _ _) (unpack_pack _)).trans (body_eq A e _ _)

variable [L.Listed]

theorem pr_real {O : Type} (experiment : L.lwe.Experiment J O) (F : O → Prop) : (L.lwe.real experiment).pr F =
    (unif L.SquareMatrix).ex fun A => (L.lwe.sample.iid (Fin L.ℓA)).ex fun e =>
      (unif (Fin J → Bits (L.SamplePosition ℓB))).ex fun s =>
        (experiment (extended A e) (masks (extended A e) s)).pr F := by
  have challenges (Â) : L.lwe.challenges J Â = law (masks Â) := by
    refine Eq.trans (congrArg (Law.iid · _) ?_)
      (law_pi_eq_pi fun (_ : Fin J) s j => OneInstance.syndrome Â (L.vectorsOf (ℓ := ℓB) s j)).symm
    exact (Law.pi_map ..).trans <|
      congrArg (Law.map · fun f j => OneInstance.syndrome Â (f j)) (law_vectorsOf L ℓB).symm
  exact Law.ex_congr (unif L.SquareMatrix) fun A => Law.ex_congr (L.lwe.sample.iid (Fin L.ℓA)) fun e =>
    congrArg (fun μ : Law _ => (μ.bind (experiment (extended A e))).pr F) (challenges (extended A e))

/-! ## The two games -/

/-- Only the queries about the points `x` see their streams. -/
theorem planted_outside {seed : Seed} {v : Shown L J} (own : v.pk ∘ inl = seed) (Γ : Pads L) (H x r) :
    ∀ k q, ¬ punctures X v Γ x k q →
      twoOracles (planted seed x r H) (answer X (fromTag Γ) v (planted seed x r H)) k q =
        twoOracles (h := hashGates) (d := L.d) H (answer X (fromTag Γ) v H) k q
  | .hash, q, outside => by
    refine Eq.trans ((coinsAt seed).write_congr H fun y ⟨k, sees⟩ => ?_) (congrFun ((coinsAt seed).write_read H) q)
    have about : y = q ∘ pointPlace := sees ▸ funext fun i => ((exists_pointPlace i).choose_spec (seed, y) k).symm
    exact extend_apply' _ _ _ (about ▸ outside)
  | .decaps, ct, outside => by
    have derive : X.derive (planted seed x r H) = X.derive H := derive_write_coins ..
    have encrypt : L.encrypt (planted seed x r H) v.pk (fromTag Γ (X.relabel v.pk ct)) =
        L.encrypt ((coinsAt seed).write H ((coinsAt seed).read H)) v.pk (fromTag Γ (X.relabel v.pk ct)) := by
      rw [planted, encrypt_write_coins own, encrypt_write_coins own,
        extend_apply' r _ (fromTag Γ (X.relabel v.pk ct)) outside]
    rw [Region.write_read] at encrypt
    simp only [twoOracles, answer, derive, encrypt]

/-- The probability that the attacker accepts, if the streams of the challenges are `r`. -/
def Choices.accepts (ω : Choices L J) (Â : L.lwe.TestMatrix) (v : Fin J → L.lwe.Challenge)
    (r : Fin J → Bits L.CoinPosition) : ℝ :=
  (unif (Pads L)).ex fun Γ => (unif L.Hash).ex fun H =>
    play X B (fromTag Γ) (ω.shown Â v) (planted ω.seed ω.point r (ω.hash Â Γ H)) (keys X (ω.shown Â v) H ω.preKey)

/-- She cannot tell what these streams are. -/
theorem Choices.needsAStop (ω : Choices L J) (Â v) (r : Bool → Fin J → Bits L.CoinPosition) :
    NeedsAStop (usage B).Δ (fun real => ω.accepts X B Â v (r real))
      fun measured => (ω.run X B measured Â v).pr fun stopped => ∃ c, c ∈ stopped := by
  have one (Γ H key) : NeedsAStop (usage B).Δ
      (fun real => play X B (fromTag Γ) (ω.shown Â v) (planted ω.seed ω.point (r real) H) key)
      fun measured => (oneRun X B (ω.shown Â v) Γ H key ω.point measured).pr fun stopped => ∃ c, c ∈ stopped := by
    have stops (measured) :
        (oneRun X B (ω.shown Â v) Γ H key ω.point measured).pr (fun stopped => ∃ c, c ∈ stopped) = _ :=
      (Law.pr_congr _ (by simp)).trans <| (pr_oneRun (S := fun _ => True) ..).trans <|
        stopsAt_congr (F' := fun q => measured → q.superposed) _ _ _ _ fun q ⟨c, here⟩ =>
          ⟨fun ⟨_, _, counts⟩ => counts.2, fun kind => ⟨c, trivial, here, kind⟩⟩
    refine ⟨Law.pr_nonneg .., ?_⟩
    simp only [stops, Bool.false_eq_true, false_imp_iff, true_imp_iff]
    exact one_way_to_hiding B (.pure ()) _ _ _ (fun _ => punctures X (ω.shown Â v) Γ ω.point)
      (fun _ => input X (ω.shown Â v) key)
      (fun _ => planted_outside X (seed := ω.seed) rfl Γ H ω.point (r true))
      fun _ => planted_outside X (seed := ω.seed) rfl Γ H ω.point (r false)
  exact .ex (unif (Pads L)) fun Γ => .ex (unif L.Hash) fun H => one Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey)

/-- In the real game, the streams begin with the pre-keys from which her keys are derived. In the random game, they
begin with other strings. -/
theorem staged_eq (seed ζ : Seed) (real : Bool) :
    (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B real ⟨seed, e, ζ⟩) =
      (unif L.SquareMatrix).ex fun A => (L.lwe.sample.iid (Fin L.ℓA)).ex fun e =>
      (unif (Fin J → Bits (L.SamplePosition ℓB))).ex fun s => (choices seed ζ).ex fun ω =>
      (unif (Fin J → Seed)).ex fun other => ω.accepts X B (extended A e) (masks (extended A e) s) fun c =>
        (if real then ω.preKey else other) c ⧺ ω.tag c ⧺ s c := by
  have same (A e s x tag T) (shown hidden : Fin J → Seed) :
      ((unif (Pads L)).ex fun Γ => (unif L.Hash).ex fun H =>
        fromTags X B ⟨seed, e, ζ⟩ x (fun c => hidden c ⧺ tag c ⧺ s c) shown Γ A (programmed seed T A H)) =
      Choices.accepts X B ⟨seed, ζ, x, tag, T, shown⟩ (extended A e) (masks (extended A e) s)
        fun c => hidden c ⧺ tag c ⧺ s c := by
    refine Law.ex_congr _ fun Γ => Law.ex_congr _ fun H => ?_
    have derive : X.derive (programmed seed T A H) = X.derive H := X.derive_write _ _ _ (by decide : 58 ≠ 52)
    unfold fromTags keys
    rw [derive, ← honest_eq ⟨seed, ζ, x, tag, T, shown⟩ A e hidden s]
    rfl
  -- Split the streams into their three parts, and make the random choices in another order.
  simp only [staged, ex_append_family (β := Fin 1856 ⊕ L.SamplePosition ℓB), ex_append_family (α := Fin 1856),
    elim_comp_inl]
  simp only [Law.ex_comm (unif (Pads L)) (unif L.SquareMatrix), Law.ex_comm (unif (Pads L)) (unif (Blocks L)), same]
  simp only [choices, Law.ex_bind, Law.ex_map]
  simp only [Law.ex_comm _ (unif (Blocks L))]
  simp only [Law.ex_comm _ (unif (Fin J → Tag))]
  simp only [Law.ex_comm _ (unif (Fin J → Bits (L.SamplePosition ℓB)))]
  simp only [Law.ex_comm _ (unif L.SquareMatrix)]
  cases real <;> simp only [ite_true, Bool.false_eq_true, ite_false, Law.ex_const]

/-- **Step 4.** Her advantage in the staged game is small unless the experiment often stops. -/
theorem advantage_needs_a_stop (seed ζ : Seed) :
    NeedsAStop (usage B).Δ (fun real => (L.lwe.sample.iid (Fin L.ℓA)).ex fun e => staged X B real ⟨seed, e, ζ⟩)
      (stopChance X B seed ζ) := by
  unfold stopChance
  simp only [staged_eq, pr_real, experiment, Law.pr_bind]
  refine .ex _ fun A => .ex _ fun e => .ex _ fun s => .ex _ fun ω => ?_
  simpa only [Law.ex_const] using NeedsAStop.ex (unif (Fin J → Seed)) fun other =>
    ω.needsAStop X B (extended A e) (masks (extended A e) s) fun real c =>
      (if real then ω.preKey else other) c ⧺ ω.tag c ⧺ s c

end EitherKEM.LWE
