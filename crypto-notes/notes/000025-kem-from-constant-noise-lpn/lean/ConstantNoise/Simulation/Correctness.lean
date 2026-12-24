import ConstantNoise.Simulation.Agreement
import ConstantNoise.Simulation.FailureShare
import ConstantNoise.Statements

/-!
# A whole exchange

An honest exchange is the game with one key and one challenge. It goes wrong only if there is a failure or if another
message has the same tag.
-/

noncomputable section
namespace ConstantNoise
open Function Classical Parameters
variable {μ : Law Hash} {B : ℕ} {decaps : Hash → SecretKey → Ciphertext → Option SharedKey}

/-- The encryption of the only challenge is a failure. -/
def World.ChallengeFails (W : World 1 1) : Prop := Fails (W.x 0) (W.M 0) (W.message (0, 0)) (W.ρ (0, 0))

/-- Its string τ is already the tag of some message. -/
def World.TagIsTaken (W : World 1 1) : Prop :=
  ∃ m, (W.header (0, 0)).τ = tag W.H (messageInput (W.h 0) (W.header (0, 0)).salt m)

/-- Both sides end with the same key. -/
def Delivers (decaps : Hash → SecretKey → Ciphertext → Option SharedKey) (H : Hash) (sk : SecretKey) (z : Str 512) : Prop :=
  ∃ ct K, encaps H (publicKey H sk) z = some (ct, K) ∧ decaps H sk ct = some K

theorem World.Planted.delivers {W : World 1 1} {s K G} (planted : W.Planted s K G) (isDecaps : IsDecaps decaps)
    (works : ¬ W.ChallengeFails) (free : ¬ W.TagIsTaken) : Delivers decaps G (s.sk 0) (s.z (0, 0)) := by
  obtain ⟨y, body, -⟩ := not_not.1 works
  obtain ⟨ct, sent⟩ : ∃ ct, ((W.challenge (0, 0)).map fun e => (e.1, K (0, 0))) = some (ct, K (0, 0)) :=
    ⟨((W.header (0, 0)).attach y).1, by rw [World.challenge, body]; rfl⟩
  have e : encryptWith G (W.M 0) (W.h 0) (W.header (0, 0)).salt (W.message (0, 0)) = some (ct, K (0, 0)) :=
    (planted.encrypt_challenge (0, 0)).trans sent
  have input : messageInput (W.h 0) (W.header (0, 0)).salt (W.message (0, 0)) = W.ξ (0, 0) := by simp only [World.ξ]
  obtain ⟨salt, τ, -⟩ := of_encryptWith e
  rw [input, planted.tag] at τ
  rw [← salt] at e input
  refine ⟨ct, K (0, 0), by rw [planted.publicKey_eq, planted.encaps_eq (0, 0), sent],
    planted.decaps_eq isDecaps e ?_ fun m same => not_not.1 fun ne => ?_⟩
  · rw [input, planted.slow]
    simp only [planted.randomness_challenge]
    exact works
  · have other (t) : W.ξ t ≠ messageInput (W.h 0) ct.1 m := by
      rw [Subsingleton.elim t (0, 0), ← input]
      exact fun e => ne (messageInput_inj.1 e).2.2.symm
    exact free ⟨m, by rw [← salt, ← τ, ← same, (planted.other_input other).1]⟩

theorem pr_challengeFails (random : IsRandom μ B) (x : Fin 1 → SecretSets) :
    (worlds 1 μ x).pr World.ChallengeFails ≤ worstFailure (x 0) := by
  simp only [worlds, Law.pr_bind, Law.pr_map, World.ChallengeFails, World.ρ, World.M, World.message, World.header]
  refine Law.ex_le_const _ fun seedA => ?_
  rw [ex_unif_comp (law_apply (K := fun _ : Fin 1 × Fin 1 => Drawn) (0, 0)) fun d : Drawn => μ.pr fun H =>
    Fails (x 0) (idealMatrix H (seedA 0) (x 0)) (messageOf d.2.1) (innerCode H d.1.r₀, d.2.2.1, publicString H d.1.σ, d.2.2.2),
    ex_unif_pair]
  refine Law.ex_le_const _ fun header => ?_
  rw [ex_unif_pair]
  refine Law.ex_le_const _ fun bytes => ?_
  have fresh (secret : Secrets × Coins) := random.fresh_randomness header.r₀ 0
    (fun H ρ => oneIf (Fails (x 0) (idealMatrix H (seedA 0) (x 0)) (messageOf bytes) (ρ.1, secret.1, ρ.2.2.1, secret.2)))
    fun H H' differs => by simp only [idealMatrix, differs.matrixA (seedA := seedA 0) fun _ => id]
  simp only [randomness] at fresh
  simp only [pr_eq_ex, Header.σ, fresh]
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun H => le_trans (le_of_eq ?_) (pr_fails_le (x 0) (matrixA H (seedA 0)) (messageOf bytes))
  simp only [pr_eq_ex, idealMatrix, ex_unif_pair, Law.ex_const, Law.ex_comm (unif Coins)]
  rw [Law.ex_comm]

/-- The string τ has 384 bits, and there are 2^130 messages. -/
theorem pr_tagIsTaken (x : Fin 1 → SecretSets) : (worlds 1 μ x).pr World.TagIsTaken ≤ 1 / 2 ^ 254 := by
  have one (tags : Salt → Message → Str 384) : ((unif Drawn).pr fun d => ∃ m, d.1.τ = tags d.1.salt m) ≤ 1 / 2 ^ 254 := by
    rw [pr_unif_fst fun a : Header => ∃ m, a.τ = tags a.salt m, pr_unif_prod]
    refine Law.ex_le_const _ fun salt => (Law.pr_exists_le_card_mul_const _ fun m =>
      ((pr_unif_fst (· = tags salt m)).trans (pr_string_eq _)).le).trans ?_
    rw [card_messages]
    norm_num
  simp only [worlds, Law.pr_bind, Law.pr_map, World.TagIsTaken, World.h, World.pk, World.header]
  refine Law.ex_le_const _ fun seedA => (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun H => ?_)
  exact (pr_unif_comp (law_apply (K := fun _ : Fin 1 × Fin 1 => Drawn) (0, 0)) _).trans_le
    (one fun salt m => tag H (messageInput (keyHash H (idealKey H (seedA 0) (x 0))) salt m))

/-- An exchange has the random choices of the game with one key and one challenge. -/
theorem exchangeError_eq : exchangeError decaps μ =
    μ.ex fun H => (unif (Fin 1 → SecretKey)).ex fun sk => (unif (Fin 1 → Fin 1 → Str 512)).ex fun z =>
      (unif (Fin 1 → Fin 1 → SharedKey)).ex fun _ => oneIf (¬ Delivers decaps H (sk 0) (z 0 0)) := by
  have single {α : Type} [Finite α] [Nonempty α] (φ : α → ℝ) : (unif α).ex φ = (unif (Fin 1 → α)).ex fun a => φ (a 0) :=
    (ex_unif_comp (law_apply (K := fun _ : Fin 1 => α) 0) φ).symm
  simp only [exchangeError, pr_eq_ex, Delivers, Law.ex_const]
  exact Law.ex_congr _ fun H => (single _).trans (Law.ex_congr _ fun sk => (single _).trans (single _))

/-- **Correctness** follows from the bound on failures, if this has a little room to spare. -/
theorem correctness_of (failure : uniformSets.ex worstFailure ≤ 2 ^ (-117.7 : ℝ) - 1 / 2 ^ 200) : Correctness := by
  intro decaps isDecaps
  obtain ⟨C, uniform⟩ := sets_are_uniform (Fin 1) (δ := 1 / 2 ^ 254) (by positivity)
  refine ⟨2 ^ 27 + 32 * C, fun B large => ?_⟩
  have random := isRandom_randomOracle (B := B) (by omega)
  have in_world (W : World 1 1) (streams : SetStreams 1 C) (yields : Yields streams W.x) (s K) :
      oneIf (¬ Delivers decaps (W.plant s K streams) (s.sk 0) (s.z (0, 0))) ≤ oneIf (W.ChallengeFails ∨ W.TagIsTaken) := by
    have planted := W.planted (s := s) K yields (by simp only [Hidden.Distinct, injective_of_subsingleton, and_self])
      (injective_of_subsingleton _)
    by_cases bad : W.ChallengeFails ∨ W.TagIsTaken
    · exact (oneIf_le_one _).trans (oneIf_pos bad).ge
    · rw [oneIf_neg bad, oneIf_neg (not_not.2 (planted.delivers isDecaps (not_or.1 bad).1 (not_or.1 bad).2))]
  calc exchangeError decaps (randomOracle B)
      ≤ ((uniformSets.iid (Fin 1)).ex fun x => worstFailure (x 0) + 1 / 2 ^ 254) + 1 / 2 ^ 254 := by
        rw [exchangeError_eq, random.ex_plant (C := C) (by omega) true]
        refine uniform _ _
          (fun _ => Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => oneIf_nonneg _)
          (fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => oneIf_le_one _)
          fun streams x yields => ?_
        refine le_trans ?_ ((Law.pr_or_le _ _ _).trans (add_le_add (pr_challengeFails random x) (pr_tagIsTaken x)))
        rw [yields.setsOf_eq, pr_eq_ex]
        exact Law.ex_mono_support _ fun W mem => Law.ex_le_const _ fun s => Law.ex_le_const _ fun other =>
          in_world W streams (by rwa [sets_of_mem_worlds mem]) s _
    _ < _ := by
        rw [Law.ex_add, Law.ex_const, Law.ex_pi_apply (fun _ : Fin 1 => uniformSets) 0 worstFailure]
        linarith

end ConstantNoise
