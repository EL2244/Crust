import EitherKEM.Combiner
import EitherKEM.Statements.Sanity
/-!
# The game can be won

An attacker who is told both messages repeats the encapsulation, and compares its shared key with the one that she was
given. She is a circuit with hash queries, so this also tests that programs can compute the scheme.
-/
noncomputable section
namespace EitherKEM.Sanity
open Classical Sum ShannonKEM.KEM Circuits
open ShannonKEM (Bits)
open Complexity (IsProj)
set_option exponentiation.threshold 400
variable {P : Params} {CT V : Type} {h d : ℕ}

/-- An attacker who recognizes the real key loses only if key generation fails or the random string is that key. -/
theorem le_advantage {SecretKey Coins PK Hint : Type} [Finite SecretKey] [Nonempty SecretKey] [Finite Coins]
    [Nonempty Coins] (K : KEM P SecretKey Coins PK CT V) (hint : P.Hash → SecretKey → (Fin 1 → Coins) → Bits Hint)
    {accepts : (queries P CT V h d).Oracles → Bits (Input P PK Hint CT 1) → ℝ} {δ : ℝ}
    (recognizes : ∀ O σ x pk challenge, accepts O (pk ⧺ hint (O .hash) σ x ⧺ challenge) =
      if (fun i => challenge (0, inr i)) = (K.encaps (O .hash) pk (x 0)).2 then 1 else 0)
    (rare : ∀ σ, (unif P.Hash).pr (K.keyPair · σ = none) ≤ δ) :
    1 - δ - 1 / 2 ^ P.keyLength ≤ K.advantage hint accepts := by
  have real : 1 - δ ≤ K.game hint accepts true := by
    rw [KEM.game, Law.ex_comm]
    refine Law.const_le_ex _ fun σ => (sub_le_sub_left (rare σ) 1).trans ?_
    rw [← Law.pr_not, Law.pr_eq]
    refine Law.ex_mono _ fun H => ?_
    cases K.keyPair H σ
    · simp
    exact Law.const_le_ex _ fun x => Law.const_le_ex _ fun _ =>
      (ite_eq_left nofun).trans_le ((recognizes (K.oracles H σ _) σ x _ _).trans (ite_eq_left rfl)).ge
  have random : K.game hint accepts false ≤ 1 / 2 ^ P.keyLength := by
    refine Law.ex_le_const _ fun H => Law.ex_le_const _ fun σ => ?_
    rcases K.keyPair H σ with _ | pk
    · exact one_div_nonneg.2 (by positivity)
    refine Law.ex_le_const _ fun x => le_of_eq ?_
    calc _ = (unif (Fin 1 → Key P)).pr (· 0 = (K.encaps H pk (x 0)).2) := by
          rw [Law.pr_eq]
          exact Law.ex_congr _ fun _ => (recognizes (K.oracles H σ _) σ x _ _).trans (if_congr .rfl rfl rfl)
      _ = (unif (Key P)).mass (K.encaps H pk (x 0)).2 := pr_unif_comp (law_apply (K := fun _ => Key P) 0) (· = _)
      _ = _ := by simp [mass_unif]
  exact le_trans (by linarith) (le_abs_self _)

theorem cost_eq {W : Type} (l : Steps (queries P CT V h d) W) :
    (l.map Step.cost).sum = (stepsCost l).steps + h * (stepsCost l).hashes + d * (stepsCost l).decaps := by
  induction l with
  | nil => rfl
  | cons step l rest => rcases step with _ | _ | _ | ⟨_ | _⟩ <;> simp [stepsCost, Cost.query, Step.cost, rest] <;> ring

/-- A circuit with hash queries is a program. -/
theorem exists_program {In : Type} [Finite In] {f : P.Hash → Bits In → Bits Unit} {gates calls : ℕ}
    (circuit : HashCircuit f gates calls) (CT V : Type) (h d : ℕ) :
    ∃ E : ClassicalProgram (queries P CT V h d).toInterface In Unit,
      E.cost ≤ gates + 9 + h * calls ∧ ∀ O y, E.run O y = f (O .hash) y := by
  have routine := circuit.routine (I := queries P CT V h d) (S := Unit) .hash
  obtain ⟨l, cost, runs⟩ := exists_setup Empty routine (by simp) .id []
  refine ⟨⟨_, l, fun i => guestWire (inl i)⟩, (cost_eq l).trans_le ?_,
    fun O y => congrArg (State.wires · ∘ inl) (runs O y).2⟩
  obtain ⟨steps, hashes, decaps, -⟩ : (stepsCost l).steps ≤ gates + 9 ∧ (stepsCost l).hashes ≤ calls ∧
    (stepsCost l).decaps = 0 ∧ (stepsCost l).stored = 0 := by simpa using cost
  rw [decaps, mul_zero, add_zero]
  exact Nat.add_le_add steps (Nat.mul_le_mul_left h hashes)

/-- The shared key has a small circuit, whose inputs are the public key and the coins. -/
theorem hashCircuit_sharedKey {L : Level} (listed : L ∈ levels) (X : L.Implementation) :
    HashCircuit (fun H (p : Bits L.KeyPosition × L.code.Point × L.Point) => (X.eitherKEM.encaps H p.1 p.2).2)
      (2 ^ 44) (2 ^ 26) := by
  have : L.Listed := ⟨listed⟩
  have encaps {PK CT Coins : Type} [Wired PK] [Wired CT] [Wired Coins] {s m r t n : ℕ}
      {encrypt : L.Hash → PK × Coins → Seed × CT} {relabel : PK × CT → CT} {derive : L.Hash → _ → Key L.code}
      (encrypts : HashCircuit encrypt s m) (relabels : Complexity.HasCirc relabel r)
      (derives : HashCircuit derive t n) :=
    encrypts.share ((HashCircuit.circuit (relabels.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd.snd))).prodMk
      (derives.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)))
  have given := IsProj.id (α := Bits L.KeyPosition × L.code.Point × L.Point)
  have first := (encaps (Shannon.hashCircuit_encrypt listed) (Shannon.hasCirc_relabel X.shannon)
    (Shannon.hashCircuit_derive X.shannon)).comp_proj ((isProj_comp given.fst inl).prodMk given.snd.fst)
  have second := (encaps (hashCircuit_encrypt listed) (hasCirc_relabel listed X)
    (hashCircuit_derive listed X)).comp_proj ((isProj_comp given.fst inr).prodMk given.snd.snd)
  refine (((first.prodMk second).share ((Combiner.circuit_for_final X).comp_proj <|
    IsProj.id.snd.fst.snd.prodMk <| IsProj.id.snd.snd.snd.prodMk <|
      IsProj.id.fst.fst.prodMk (IsProj.id.snd.fst.fst.sumElim IsProj.id.snd.snd.fst))).mono ?_ ?_).congr fun H p => ?_
  · count_at listed
  · count_at listed
  · simp only [Level.Implementation.eitherKEM, hybrid, X.combine_eq, X.encaps_eq]
    rfl

theorem game_can_be_won : GameCanBeWon := by
  intro L listed X
  have read {ι : Type} [Finite ι] (σ : ι → L.Input 1) : IsProj fun y : Bits (L.Input 1) => y ∘ σ := isProj_comp .id σ
  have key := (hashCircuit_sharedKey listed X).comp_proj <| (read inl).prodMk <|
    (read fun i => inr (inl (inr (inl (inr (0, i)))))).prodMk (read fun i => inr (inl (inr (inr (inr (0, i))))))
  obtain ⟨E, cost, runs⟩ := exists_program (key.andThen <|
    (Decides.eq ((read fun i => inr (inr (0, inr i))).comp IsProj.id.fst) IsProj.id.snd).ite
      ((IsProj.const (1 : Bits Unit)).hasCirc (s := 0)) ((IsProj.const 0).hasCirc (s := 0)))
    L.CiphertextPosition (Unit ⊕ Unit) hashGates L.d
  refine ⟨E, cost.trans (by count_at listed), le_trans ?_ (le_advantage (δ := L.δ₁) _ _ (fun O σ x pk challenge => ?_)
    fun σ => (Law.pr_mono _ fun H fails ⟨pk, found, _⟩ => ?_).trans (shannon_rarely_fails listed X σ.1 0))⟩
  · rcases @Level.cases L ⟨listed⟩ with rfl | rfl | rfl <;>
      norm_num [level1, level3, level5, Level.code, quantumLevel1, quantumLevel3, quantumLevel5, shannonKEM1,
        shannonKEM3, shannonKEM5]
  · have bit (p : Prop) {_ : Decidable p} : (if p then (1 : Bits Unit) else 0) () = 1 ↔ p := by split_ifs <;> simpa
    rw [ClassicalProgram.accepts, runs]
    simp only [bit, Level.Implementation.hint, Set.mem_univ, ite_true]
    exact if_congr .rfl rfl rfl
  · simp [Level.Implementation.eitherKEM, hybrid, found, Level.Implementation.lweKEM] at fails

end EitherKEM.Sanity
