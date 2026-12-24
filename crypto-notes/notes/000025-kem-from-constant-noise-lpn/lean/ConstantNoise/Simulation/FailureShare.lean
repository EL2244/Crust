import ConstantNoise.Simulation.Intermediate

/-!
# How often a fixed oracle makes an encryption fail

The attacker may have looked at the hash blocks that an encryption will use before it evaluates Slow. The paper excludes
this by a bad event. Here we show instead that looking does not help: for almost every oracle, the share of the values of
Slow that lead to a failure is close to its mean, because the 2^256 values of σ use different hash blocks.
-/

noncomputable section
namespace ConstantNoise
open Classical Parameters
variable {μ : Law Hash} {B : ℕ}

/-- With uniform randomness, an encryption fails with probability at most f(x). -/
theorem pr_fails_le (x : SecretSets) (A : Fin n → Str k) (m : Message) :
    (unif Randomness).pr (Fails x (withSyndromes A x) m) ≤ worstFailure x := by
  refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove (A, m))
  rw [pr_unif_prod, failureProbability]
  refine Law.ex_congr _ fun ℓ => ?_
  rw [pr_unif_prod]
  refine Law.ex_congr _ fun S => ?_
  rw [pr_unif_prod]
  simp only [compressed, Law.pr_bind, Law.pr_map, Fails, compressedBody]

theorem worstFailure_nonneg (x : SecretSets) : 0 ≤ worstFailure x := (Law.pr_nonneg _ _).trans (pr_fails_le x 0 0)

/-- The hash blocks of one encryption. -/
abbrev RandomBlocks : Type := CodeBlocks × Secrets × PublicString × Coins

/-- Let the strings r₀ and rnd lead to the blocks `v`. -/
def Hash.withRandomness (H : Hash) (r₀ : Str 384) (rnd : Str 256) (v : RandomBlocks) : Hash :=
  H |>.program (.coin (reread r₀) rnd) v.2.2.2
    |>.program (.offset (reread r₀)) v.2.2.1.2
    |>.program (.band (reread r₀)) v.2.2.1.1
    |>.program (.secret (reread r₀) rnd) v.2.1
    |>.program (fun p => .code r₀ p.1 p.2) v.1

theorem randomness_withRandomness (H : Hash) (r₀ : Str 384) (rnd : Str 256) (v : RandomBlocks) :
    randomness (H.withRandomness r₀ rnd v) r₀ rnd = (innerCodeOf v.1, v.2) := by
  have code (H : Hash) := H.get_program (u := fun p : Fin 6 × Fin 5267 => .code r₀ p.1 p.2)
    (fun p q e => Prod.ext (Use.code.inj e).2.1 (Use.code.inj e).2.2) v.1
  have secret (H : Hash) := H.get_program (u := .secret (reread r₀) rnd) (fun _ _ e => (Use.secret.inj e).2.2) v.2.1
  have band (H : Hash) := H.get_program (u := .band (reread r₀)) (fun _ _ e => (Use.band.inj e).2) v.2.2.1.1
  have offset (H : Hash) := H.get_program (u := .offset (reread r₀)) (fun _ _ e => (Use.offset.inj e).2) v.2.2.1.2
  have coin (H : Hash) := H.get_program (u := .coin (reread r₀) rnd) (fun _ _ e => (Use.coin.inj e).2.2) v.2.2.2
  simp only [Hash.get] at code secret band offset coin
  simp (disch := simp) only [randomness, innerCode_eq, senderSecrets_eq, publicString_eq, senderCoins_eq, Hash.get,
    Hash.withRandomness, Hash.output_program, code, secret, band, offset, coin]

/-- The randomness of an encryption is uniform, and independent of the rest of the oracle. -/
theorem IsRandom.fresh_randomness (random : IsRandom μ B) (r₀ : Str 384) (rnd : Str 256) (φ : Hash → Randomness → ℝ)
    (blind : ∀ H H' : Hash, H'.DiffersOnly H (Use.OfRandomness r₀ rnd) → φ H' = φ H) :
    (μ.ex fun H => φ H (randomness H r₀ rnd)) = μ.ex fun H => (unif Randomness).ex (φ H) := by
  have keeps : Keeps μ fun v H => H.withRandomness r₀ rnd v :=
    (random.program (β := Fin 42 → Str 32) (random.fits (by simp)) fun p : Fin 6 × Fin 5267 => .code r₀ p.1 p.2).comp fun _ =>
    (random.program (β := Str k) (random.fits (by simp [k_eq])) (.secret (reread r₀) rnd)).comp fun _ =>
    ((random.program (β := Str 1344) (random.fits (by simp)) (.band (reread r₀))).comp fun _ =>
      random.program (β := Str 1344) (random.fits (by simp)) (.offset (reread r₀))).comp fun _ =>
    random.program (β := Str 1088) (random.fits (by simp)) (.coin (reread r₀) rnd)
  have differs (H : Hash) (v) : (H.withRandomness r₀ rnd v).DiffersOnly H (Use.OfRandomness r₀ rnd) := by
    refine .program (.program (.program (.program (.program .refl ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
      simp [Use.OfRandomness]
  rw [keeps, Law.ex_comm]
  refine Law.ex_congr _ fun H => ?_
  simp only [randomness_withRandomness, blind _ _ (differs H _)]
  rw [ex_unif_pair, ex_unif_pair (φ H), ← ex_unif_comp law_innerCodeOf]

/-- Two encryptions share a hash block only if they have the same σ. -/
theorem Use.OfRandomness.same_start {r₀ r₀' : Str 384} {rnd rnd' : Str 256} {u : Use} (h : u.OfRandomness r₀ rnd)
    (h' : u.OfRandomness r₀' rnd') : (reread r₀ : Str 256) = reread r₀' := by
  cases u with
  | code => exact congrArg reread (Eq.trans (Eq.symm h) h')
  | band | offset => exact Eq.trans (Eq.symm h) h'
  | secret | coin => exact h.1.symm.trans h'.1
  | _ => exact False.elim h

/-- **The second moment.** Let `F` be a rare event of one encryption. Its frequency over all values of Slow is very close to its
probability, because two encryptions with different strings σ are independent. -/
theorem IsRandom.frequency_variance (random : IsRandom μ B) {F : Hash → Randomness → ℝ} {p : ℝ} (lo : ∀ H ρ, 0 ≤ F H ρ)
    (hi : ∀ H ρ, F H ρ ≤ 1) (rare : ∀ H, (unif _).ex (F H) ≤ p)
    (blind : ∀ {r₀ rnd} {H H' : Hash}, H'.DiffersOnly H (Use.OfRandomness r₀ rnd) → F H' = F H) :
    (μ.ex fun H => (((unif SlowParts).ex fun s => F H (randomness H s.1 s.2.2.1)) - (unif _).ex (F H)) ^ 2) ≤
      2 * p / 2 ^ 256 := by
  let deviation (H : Hash) (s : SlowParts) : ℝ := F H (randomness H s.1 s.2.2.1) - (unif _).ex (F H)
  have small (s' s : SlowParts) : (μ.ex fun H => deviation H s' * deviation H s) ≤ 2 * p :=
    calc _ ≤ μ.ex fun H => F H (randomness H s.1 s.2.2.1) + (unif _).ex (F H) := Law.ex_mono _ fun H => by
            simp only [deviation]
            nlinarith [lo H (randomness H s.1 s.2.2.1), lo H (randomness H s'.1 s'.2.2.1),
              hi H (randomness H s'.1 s'.2.2.1), (unif _).const_le_ex (lo H), (unif _).ex_le_const (hi H)]
      _ ≤ _ := by
        rw [Law.ex_add, random.fresh_randomness _ _ F fun _ _ => blind]
        linarith [μ.ex_le_const rare]
  have independent (s' s : SlowParts) (ne : (reread s.1 : Str 256) ≠ reread s'.1) :
      (μ.ex fun H => deviation H s' * deviation H s) = 0 := by
    rw [random.fresh_randomness s.1 s.2.2.1 fun H ρ => deviation H s' * (F H ρ - (unif _).ex (F H))]
    · simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_const, sub_self, mul_zero]
    · intro H H' differs
      have apart : randomness H' s'.1 s'.2.2.1 = randomness H s'.1 s'.2.2.1 :=
        differs.randomness fun u used' used => ne (used.same_start used')
      simp only [deviation, blind differs, apart]
  have covariance (s' s : SlowParts) : (μ.ex fun H => deviation H s' * deviation H s) ≤
      if (reread s.1 : Str 256) = reread s'.1 then 2 * p else 0 := by
    split_ifs with same
    exacts [small s' s, (independent s' s same).le]
  calc _ = μ.ex fun H => (unif _).ex fun s' => (unif _).ex fun s => deviation H s' * deviation H s := by
          simp only [Law.ex_const_mul, Law.ex_mul_const, deviation, Law.ex_sub, Law.ex_const, sq]
    _ ≤ _ := by
      rw [Law.ex_comm]
      refine Law.ex_le_const _ fun s' => ?_
      rw [Law.ex_comm]
      refine (Law.ex_mono _ (covariance s')).trans ?_
      rw [Law.ex_ite, pr_unif_fst fun r₀ : Str 384 => (reread r₀ : Str 256) = reread s'.1,
        pr_unif_comp (law_reread (α := Str 384) (β := Str 256) (by simp)) (· = reread s'.1), pr_string_eq]
      exact le_of_eq (by ring)

/-- The share of the values of Slow for which the encryption of `m` fails. -/
def failureShare (H : Hash) (seedA : Str 256) (x : SecretSets) (m : Message) : ℝ :=
  (unif SlowParts).pr fun s => Fails x (idealMatrix H seedA x) m (randomness H s.1 s.2.2.1)

theorem IsRandom.failureShare_variance (random : IsRandom μ B) (seedA : Str 256) (x : SecretSets) (m : Message) :
    (μ.ex fun H => (failureShare H seedA x m - (unif _).pr (Fails x (idealMatrix H seedA x) m)) ^ 2) ≤
      2 * worstFailure x / 2 ^ 256 := by
  simp only [failureShare, pr_eq_ex]
  refine random.frequency_variance (F := fun H ρ => oneIf (Fails x (idealMatrix H seedA x) m ρ)) (fun _ _ => oneIf_nonneg _)
    (fun _ _ => oneIf_le_one _) (fun H => ?rare) fun differs => ?blind
  case rare =>
    rw [← pr_eq_ex, idealMatrix]
    exact pr_fails_le x (matrixA H seedA) m
  case blind => simp only [idealMatrix, differs.matrixA (seedA := seedA) fun _ => id]

/-- So one bound holds for all 2^130 messages, and its mean is hardly above f(x). -/
theorem IsRandom.failureShare_le (random : IsRandom μ B) (seedA : Str 256) (x : SecretSets) :
    ∃ p : Hash → ℝ, (∀ H m, failureShare H seedA x m ≤ p H) ∧ μ.ex p ≤ 33 / 32 * worstFailure x + 1 / 2 ^ 122 := by
  obtain ⟨all, mem, card⟩ : ∃ all : Finset Message, (∀ m, m ∈ all) ∧ all.card = 2 ^ 130 :=
    ⟨.univ, Finset.mem_univ, card_messages⟩
  let square (m H) := (failureShare H seedA x m - (unif _).pr (Fails x (idealMatrix H seedA x) m)) ^ 2
  refine ⟨fun H => worstFailure x + 1 / 2 ^ 122 + 2 ^ 120 * ∑ m ∈ all, square m H, fun H m => ?_, ?_⟩
  · have one : square m H ≤ ∑ m ∈ all, square m H := Finset.single_le_sum (f := (square · H)) (fun _ _ => sq_nonneg _) (mem m)
    have mean : (unif _).pr (Fails x (idealMatrix H seedA x) m) ≤ _ := pr_fails_le x (matrixA H seedA) m
    have tangent (d : ℝ) : d ≤ 1 / 2 ^ 122 + 2 ^ 120 * d ^ 2 := by nlinarith [sq_nonneg (d - 1 / 2 ^ 121)]
    have : _ ≤ _ + _ * square m H := tangent _
    linarith
  · have := Finset.sum_le_sum fun m (_ : m ∈ all) => show μ.ex (square m) ≤ _ from random.failureShare_variance seedA x m
    rw [Finset.sum_const, card, nsmul_eq_mul] at this
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sum]
    push_cast at this
    linarith

end ConstantNoise
