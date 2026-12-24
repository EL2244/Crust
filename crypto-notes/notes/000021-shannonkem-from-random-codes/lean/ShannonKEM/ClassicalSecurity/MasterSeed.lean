import ShannonKEM.Correctness.Exchange
/-!
# The master seed

The key seed and ζ are the hash of the master seed. They may as well be drawn independently of the
hash function, unless the attacker hashes the master seed, about which she then knows nothing. And
since some candidate almost always passes the overlap test, it hardly matters what happens if none
does.
-/
noncomputable section
namespace ShannonKEM.KEM.MasterSeedStep
open Classical Params Correctness

/-- If each query is unlikely to get another answer, then the run is unlikely to change. -/
theorem pr_run_changes {I : Interface} {W Ω : Type} (μ : Law Ω) (O : I.Oracles)
    (O' : Ω → I.Oracles) {p : ℝ} (hp : 0 ≤ p) (rare : ∀ k q, μ.pr (O' · k q ≠ O k q) ≤ p * I.cost k)
    (steps : List (Step I W)) (s : State W) : μ.pr (fun ω => steps.foldl
    (Step.run (O' ω)) s ≠ steps.foldl (Step.run O) s) ≤ p * (steps.map Step.cost).sum := by
  induction steps generalizing s with
  | nil => simp
  | cons step steps ih =>
    have first : μ.pr (fun ω => step.run (O' ω) s ≠ step.run O s) ≤ p * step.cost := by
      cases step with
      | ask k query answer =>
        exact (μ.pr_mono fun _ => mt (congrArg (s.write answer))).trans (rare k _)
      | _ => exact (μ.pr_eq_zero fun _ h => h rfl).trans_le (by positivity)
    rw [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    refine (μ.pr_le_add fun ω changes => ?_).trans (add_le_add first (ih (step.run O s)))
    refine (Classical.em (step.run (O' ω) s = step.run O s)).symm.imp_right fun same => ?_
    rwa [List.foldl_cons, same] at changes

variable {P : Params} (X : P.Implementation) {S h d : ℕ}
  (E : ClassicalProgram (P.attackerQueries h d) (P.Challenge S) Unit) (real : Bool)

/-- The attacker's input. -/
def challenge (H : P.Hash) (sk : P.SecretKey) (x : Fin S → P.Point)
    (random : Fin S → Bits (Fin P.keyLength)) : Bits (P.Challenge S) :=
  publicKey H sk ⧺ sk.ζ ⧺ fun p => ((X.encaps H (publicKey H sk) (x p.1)).1 ⧺
    if real then (X.encaps H (publicKey H sk) (x p.1)).2 else random p.1) p.2

/-- The game, once the hash function and the key are fixed. -/
def keyedGame (H : P.Hash) (sk : P.SecretKey) : ℝ :=
  (unif (Fin S → P.Point)).ex fun x => (unif (Fin S → Bits (Fin P.keyLength))).ex fun random =>
    E.accepts (X.oracles H sk fun s => (X.encaps H (publicKey H sk) (x s)).1)
    (challenge X real H sk x random)

/-- The game without a master seed, and without errors in key generation. -/
def expandedGame : ℝ :=
  (unif (Bits (Fin 1088))).ex fun master => (unif P.Hash).ex fun H =>
    keyedGame X E real H (expand H master)

theorem abs_keyedGame_le (H : P.Hash) (sk : P.SecretKey) : |keyedGame X E real H sk| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => by
    unfold ClassicalProgram.accepts
    split <;> simp

/-- The attacker hardly notices a change of the hash function at a random master seed. -/
theorem master_seed_is_hidden (hh : 1 ≤ h) (H : P.Hash) (sk : P.SecretKey)
    (master : Bits (Fin 1088)) :
    |((unif MasterSeed).ex fun s₀ =>
        keyedGame X E real (Function.update H (masterInput s₀) master) sk) -
      keyedGame X E real H sk| ≤ 1 / 2 ^ 384 * E.cost := by
  have agree (s₀) (use : ℕ) (other : use ≠ 3) :
      Agree use (Function.update H (masterInput s₀) master) H :=
    fun q hq => Function.update_of_ne (by rintro rfl; exact other (hq ▸ useOf_masterInput s₀)) _ _
  have pk (s₀) := publicKey_congr (agree s₀ 1 (by decide))
  have derive (s₀) := X.derive_congr (agree s₀ 20 (by decide))
  have recover (s₀) := X.recover_congr (agree s₀ 1 (by decide)) (agree s₀ 2 (by decide))
    (agree s₀ 5 (by decide)) (agree s₀ 6 (by decide))
  have encaps (s₀) : X.encaps (Function.update H (masterInput s₀) master) = X.encaps H := by
    unfold Implementation.encaps
    rw [derive, preKey_congr (agree s₀ 5 (by decide)) (agree s₀ 6 (by decide)),
      encrypt_congr (agree s₀ 1 (by decide)) (agree s₀ 2 (by decide))
        (agree s₀ 5 (by decide)) (agree s₀ 6 (by decide))]
  have guess (q) : (unif MasterSeed).pr
      (fun s₀ => Function.update H (masterInput s₀) master q ≠ H q) ≤ 1 / 2 ^ 384 := by
    refine le_trans (Law.pr_mono _ fun s₀ changed => ?_)
      (le_of_eq ((pr_unif_eq (Function.invFun masterInput q)).trans ?_))
    · obtain rfl : q = masterInput s₀ := by
        by_contra other
        exact changed (Function.update_of_ne other _ _)
      exact (Function.leftInverse_invFun masterInput_injective s₀).symm
    · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  simp only [keyedGame, challenge, pk, encaps]
  rw [Law.ex_comm]
  refine Law.abs_ex_sub_le_const _ fun x => ?_
  rw [Law.ex_comm]
  refine Law.abs_ex_sub_le_const _ fun random => ?_
  have changes (O) (O' : MasterSeed → _) (y) :
      |((unif MasterSeed).ex fun s₀ => E.accepts (O' s₀) y) - E.accepts O y| ≤
      (unif MasterSeed).pr fun s₀ =>
        E.steps.foldl (Step.run (O' s₀)) (.start y) ≠ E.steps.foldl (Step.run O) (.start y) := by
    rw [← (unif MasterSeed).ex_const (E.accepts O y), Law.pr_eq]
    refine Law.abs_ex_sub_le _ fun s₀ => ?_
    by_cases same : E.steps.foldl (Step.run (O' s₀)) (.start y) =
      E.steps.foldl (Step.run O) (.start y)
    · rw [ite_eq_right (not_not.2 same), show E.accepts (O' s₀) y = E.accepts O y by
        unfold ClassicalProgram.accepts ClassicalProgram.run; rw [same], sub_self, abs_zero]
    · rw [ite_eq_left same]
      unfold ClassicalProgram.accepts
      split <;> split <;> simp
  refine (changes _ _ _).trans (pr_run_changes _ _ _ (by positivity) (fun k q => ?_) _ _)
  cases k with
  | hash => exact (guess q).trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 hh))
  | decaps =>
    refine (Law.pr_eq_zero _ fun s₀ => not_not.2 ?_).trans_le (by positivity)
    simp only [Implementation.oracles, Implementation.decaps, pk, derive, recover]

theorem game_near_expandedGame {δ δ' : ℝ} (fits : Fits P) (rates : KeyRates P δ δ') (hh : 1 ≤ h) :
    |X.game E.accepts real - expandedGame X E real| ≤ 1 / 2 ^ 384 + 1 / 2 ^ 384 * E.cost := by
  let withoutErrors := (unif MasterSeed).ex fun s₀ => (unif P.Hash).ex fun H =>
    keyedGame X E real H (expand H (H (masterInput s₀)))
  refine (abs_sub_le _ withoutErrors _).trans (add_le_add ?_ ?_)
  · rw [show X.game E.accepts real = (unif P.Hash).ex fun H => (unif MasterSeed).ex fun s₀ =>
      (keyGen H s₀).elim 0 (keyedGame X E real H) from rfl, Law.ex_comm]
    refine Law.abs_ex_sub_le_const _ fun s₀ => le_trans ?_ rates.rejection
    rw [Law.pr_eq, ← ex_keyVectors fits s₀
      fun e => if ¬ Slots.PassesOverlapTest P.overlap e then 1 else 0]
    refine Law.abs_ex_sub_le _ fun H => ?_
    rw [keyGen_eq]
    split <;> simp [*, abs_keyedGame_le]
  · have drawn : withoutErrors = (unif (Bits (Fin 1088))).ex fun master => (unif P.Hash).ex fun H =>
        (unif MasterSeed).ex fun s₀ =>
          keyedGame X E real (Function.update H (masterInput s₀) master) (expand H master) := by
      simp only [Law.ex_comm _ (unif MasterSeed)]
      refine Law.ex_congr _ fun s₀ => ?_
      rw [Law.ex_comm, unif_pi fun _ : Bits P.HashInput => Bits (Fin 1088),
        Law.ex_pi_update _ (masterInput s₀)]
      refine Law.ex_congr _ fun H => Law.ex_congr _ fun master => ?_
      rw [Function.update_self, expand_congr (H' := H) fun q hq =>
        Function.update_of_ne (by rintro rfl; simp at hq) _ _]
    rw [drawn]
    exact Law.abs_ex_sub_le_const _ fun master => Law.abs_ex_sub_le_const _ fun H =>
      master_seed_is_hidden X E real hh H _ master

end ShannonKEM.KEM.MasterSeedStep
