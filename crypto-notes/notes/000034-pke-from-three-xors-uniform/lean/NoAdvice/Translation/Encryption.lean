import NoAdvice.Definitions
import NoAdvice.PublicKeys.Games
import NoAdvice.Translation.Libraries

/-! # Encryption, in the terms of the statements -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography
open NoAdvice.Encryption (Scheme Attacker)

section
variable {t s p r c T : ℕ} (F : Scheme t s p r c)

/-- The same scheme, with laws in place of coins. -/
def toEncryption : Encryption (Str p) (Str s) (Str t) (Str c) where
  gen := law fun ρ => (F.key ρ, ρ)
  enc key m := law fun coins => F.encrypt ((key, m), coins)
  dec ρ q := F.decrypt (ρ, q)

theorem correctForMostKeys {δ : ℝ} (rare : (Pke.unif _).pr F.Errs ≤ δ) : (toEncryption F).CorrectForMostKeys δ := by
  refine le_trans (Law.pr_mono (unif (Str s)) fun ρ ⟨m, errs⟩ => ?_) ((pr_unif_same _).ge.trans rare)
  by_contra right
  refine errs (Law.pr_eq_zero_iff.2 fun q possible wrong => ?_)
  obtain ⟨coins, rfl⟩ := mem_support_law.1 possible
  exact right ⟨m, coins, wrong⟩

/-- The two chosen-ciphertext games are the same. -/
theorem game_eq (A : Attacker (Str T × Str p) (Str c) (Str t) (Str T)) (b : F2) :
    F.game A b = (unif (Str T)).ex fun coins =>
      ((toEncryption F).ccaGame (fun oracle key => A.choose.run oracle (coins, key)) A.guess.run b).pr (· = 1) := by
  rw [Scheme.game, Pke.pr_unif_prod, ex_unif_eq]
  refine congrArg _ (funext fun coins => ?_)
  rw [Pke.pr_unif_prod, ex_unif_eq]
  refine congrArg (unif (Str s)).ex (funext fun ρ => (pr_unif_same _).trans (Law.pr_congr (unif (Str r)) fun _ => ?_))
  exact iff_of_eq (congrArg (A.guess.run · _ = 1) (funext fun q => by congr))

end

theorem isEfficient_toEncryption {s p r c : ℕ → ℕ} {F : ∀ t, Scheme t (s t) (p t) (r t) (c t)}
    (h : Scheme.Runs Pke.Unif.enc F) : Encryption.IsEfficient fun t => toEncryption (F t) where
  gen := ⟨s, fun t ρ => ((F t).key ρ, ρ), polyTime_iff.2 h.secret, efficient_iff.2 (h.key.pair .var), fun _ => rfl⟩
  enc := by
    have all : Pke.Unif.PTree Pke.Unif.enc (Pke.Unif.enc (β := Σ x : Σ t, Str (p t) × Str t, Str (r x.1))) := .self
    have time := h.encrypt.pull (fun x : Σ x : Σ t, Str (p t) × Str t, Str (r x.1) => ⟨x.1.1, x.1.2, x.2⟩)
      (all.fst.fst.node (all.fst.snd.node all.snd))
    exact ⟨fun x => r x.1, fun x coins => (F x.1).encrypt (x.2, coins),
      polyTime_iff.2 (h.coins.weaken (ι := fun t => Str (p t) × Str t)), efficient_iff.2 time, fun _ => rfl⟩
  dec := efficient_iff.2 h.decrypt

theorem IsUniform.runs {X Q R Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Q t)] [∀ t, Coded (R t)] [∀ t, Coded (Y t)]
    [∀ t, Pke.Unif.Coded (X t)] [∀ t, Pke.Unif.Coded (Q t)] [∀ t, Pke.Unif.Coded (R t)] [∀ t, Pke.Unif.Coded (Y t)]
    [∀ t, SameCodes (X t)] [∀ t, SameCodes (Q t)] [∀ t, SameCodes (R t)] [∀ t, SameCodes (Y t)]
    {M : ∀ t, OracleAlgorithm (X t) (Q t) (R t) (Y t)} (h : IsUniform M) : RunsWithOracle Pke.Unif.enc M :=
  ⟨efficient_iff.1 h.rounds, efficient_iff.1 h.query, efficient_iff.1 h.output⟩

theorem SecureEncryptionExists.of_working {T : ℕ → ℕ → ℕ} (h : NoAdvice.EncryptionExists T) :
    SecureEncryptionExists T := by
  obtain ⟨s, p, r, c, F, runs, works⟩ := h
  refine ⟨p, s, c, fun t => toEncryption (F t), isEfficient_toEncryption runs, fun j =>
    ⟨(works j).1.mono fun t => correctForMostKeys (F t), fun choose guess first second => ?_⟩⟩
  filter_upwards [(works j).2 (fun t => ⟨choose t, guess t⟩) first.runs second.runs] with t close
  rwa [game_eq, game_eq] at close

end NoAdvice.Paper
