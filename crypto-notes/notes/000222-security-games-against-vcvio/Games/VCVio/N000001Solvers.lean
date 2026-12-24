import Games.N000001.Solvers
import Games.VCVio.N000001
/-! The bound of note 000001 for ML-DSA-65 on ideal draws, with VCVio's experiments on both sides. -/
open Common hiding laws
open OracleComp OracleSpec Sylvanite References.Oracle Common.Ladder Classical
namespace Games.VCVio.N000001
open Games.N000001
variable {Q M S α : Type} {R : Q → Type}

/-- A program with dice is a program of VCVio, so the hypotheses of the form `Same` in `N000001.lean` hold for solvers with dice. -/
theorem exists_comp {c : Comp Q R α} (h : Rolls c) : ∃ B : OracleComp (unifSpec + hs R) α, Same (comp fair B) c :=
  let ⟨d, h⟩ := h; ⟨ofDice d, comp_ofDice d ▸ h⟩

theorem exists_caller {c : Comp (Q ⊕ M) (SumR R fun _ => S) α} (h : Rolls c) :
    ∃ B : OracleComp (unifSpec + hs R + (M →ₒ S)) α, Same (caller fair B) c :=
  let ⟨d, h⟩ := h; ⟨ofForger d, by rw [← dice_forger, forger_ofForger]; exact h⟩

/-- Those on laws hold for solvers with dice under random oracles whose answers dice can draw. -/
theorem exists_solver {ν : ∀ q, PMF (R q)} (hν : ∀ q, Rolled (ν q)) {c : Comp Q R α} (h : Rolls c) :
    ∃ B : ProbComp α, lawOf B = law (.random ν) c :=
  Games.N000001.law_random (i := fun _ _ => propDecidable _) ν c ▸ exists_law (Rolls.rom (inst := fun _ _ => propDecidable _) h hν)

/-- A distinguisher for a PRF rolls dice with its environment inside, if the environment does. -/
theorem inside_rolls {X Y : Type} (E : Env Q R) (hs : Rolled E.start) (ha : ∀ q s, Rolled (E.answer q s)) {D} (h : Rolls (up₂ D)) :
    Rolls (inside (X := X) (Y := Y) E D) :=
  .sample hs fun _ => (h.sim (by rintro (q | x) s; exacts [ha q s _ _, .query x fun _ => .pure _]) _).bind fun _ => .pure _

instance : Nonempty Ball := ⟨⟨fun i => if i < 49 then 1 else 0, by
  rw [Ball, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun i => by split <;> simp, (congrArg Finset.card (a₂ := Finset.Iio 49) (by ext; simp)).trans (by simp)⟩⟩⟩
noncomputable instance : SampleableType Ball :=
  haveI : NeZero (Fintype.card Ball) := ⟨Fintype.card_ne_zero⟩
  SampleableType.ofEquiv (Fintype.equivFin Ball).symm

/-- A sampler for coefficients uniform on `[-4, 4]`. -/
noncomputable def short (n : ℕ) : ProbComp (Vec n ℤ) := (fun v i => -4 + (v i).val) <$> anyOf (Vec n (Fin 9))
theorem law_short (n) : lawOf (short n) = boxInt n (-4) 8 := by rw [short, law_map, law_uniform]; rfl

/-- The three problems under ML-DSA-65. -/
noncomputable def mlwe65 : NoisyLearning.Problem (Rho × Mat) (Vec 5 ℤ) (Vec 6 Fq) :=
  ⟨anyOf _, short 5, modq <$> short 6, fun s a => a.2.app (modq s), anyOf _⟩
noncomputable def stmsis65 : SelfTargetMSIS.Problem Mat (Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)) (Vec 6 Fq) (Bytes × Vec 6 Fq) Ball :=
  ⟨anyOf _, fun A t h y r => fits 724481 A t h y r⟩
noncomputable def msis65 : SIS.Problem (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) :=
  ⟨anyOf _, fun a y => decide (y ≠ 0 ∧ a.2.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048184 ∧ size (centred y.2) ≤ 1048184)⟩

variable {Z : Type} {V : Z → Type} [∀ q, Fintype (Two (fun _ : Bytes => Out) V q)] [∀ q, Nonempty (Two (fun _ : Bytes => Out) V q)]
  (full : Bool) (L qh qs : ℕ) (F : Forger (Bytes ⊕ Z) (Two (fun _ => Out) V) Bytes ((Rho × Mat) × Vec 6 Fq) (Option Sig))

/-- Adversaries of VCVio that act as the note's solvers. The first and the last keep the table of the hash themselves, and the second
asks for its own input at the end. -/
structure Solvers where
  lwe : NoisyLearning.Adversary mlwe65
  target : SelfTargetMSIS.Adversary stmsis65
  sis : SIS.Adversary msis65
  lwe_acts : ∀ a t, lawOf (lwe (a, t)) = law World.rom.env (bit (up (lweSolver ν full L F a t)))
  target_acts : ∀ a, Same (comp (R := fun _ => Ball) fair (target.run a))
    (((named (targetSolver ν full L F) a).subst fun q => .query q fun y => .pure y.1).bind fun o => .query o.1 fun _ => .pure o)
  sis_acts : ∀ a, lawOf (sis a) = law World.rom.env (up (sisSolver ν full L F a))

/-- Each forger with dice has them. -/
theorem solvers_exist (h : ∀ k, Rolls (F k)) : Nonempty (Solvers full L F) := by
  obtain ⟨a, b, c⟩ := solvers_roll ν full L F (fun z => .unif (Two (fun _ : Bytes => Out) V (.inr z))) h
  choose A hA using fun x : (Rho × Mat) × Vec 6 Fq => exists_solver (fun _ => .unif Out) ((a x.1 x.2).bind fun P => .pure (decide P))
  choose B hB using fun x : Mat × Vec 6 Fq => exists_comp (R := fun _ => Ball) (Rolls.bind (Rolls.subst (c := named (targetSolver ν full L F) x)
    ((b x.1 x.2).bind fun _ => .pure _) fun q => .query q fun y : Ball => .pure y.1) fun o => .query o.1 fun _ => .pure o)
  choose C hC using fun x => exists_solver (fun _ => .unif Out) (c x)
  exact ⟨A, ⟨B⟩, C, fun a t => hA (a, t), hB, hC⟩

variable {full L F} in
theorem Solvers.terms (B : Solvers full L F) : lweTerm ν full L F = NoisyLearning.advantage mlwe65 B.lwe ∧
    targetTerm ν full L F = (SelfTargetMSIS.advantage B.target).toReal ∧ sisTerm ν full L F = (SIS.advantage msis65 B.sis).toReal := by
  have m : Same (up World.rom.matrix) (.sample (lawOf (anyOf (Rho × Mat))) .pure) := law_uniform (Rho × Mat) ▸ .refl _
  refine ⟨.trans ?_ (mlwe_eq .rom m (law_short 5) (law_short 6) (law_uniform _) _ _ B.lwe_acts),
    .trans ?_ (stmsis_eq (law_uniform _) _ _ B.target B.target_acts), .trans ?_ (msis_eq .rom m _ _ _ _ B.sis_acts)⟩
  · have := Games.N000001.mlwe_eq .rom _ (.refl _) (lweSolver ν full L F)
    simp only [World.rom, Games.N000001.law_random] at this
    exact this.symm
  · rw [Games.N000001.stmsis_eq, ← selfTarget_ask]; rfl
  · have := Games.N000001.msis_eq .rom _ (.refl _) 1048184 1048184 (sisSolver ν full L F)
    simp only [World.rom, Games.N000001.law_random] at this
    exact this.symm

variable [∀ t : (hs (Two (fun _ : Bytes => Out) V)).Domain, SampleableType ((hs (Two (fun _ : Bytes => Out) V)).Range t)]
  {X} (hX : (VCVio.scheme fair X).Same (mldsa (V := V) ν full L))
include hX

/-- EUF-CMA from MLWE and SelfTargetMSIS. -/
theorem mldsa_ends (A : X.unforgeableAdv)
    (h : ∀ k, (A.main k).IsQueryBoundP (· matches .inr _) qs ∧ (A.main k).IsQueryBoundP (· matches .inl (.inr (.inl _))) qh)
    (B : Solvers full L fun k => dice (forger (A.main k))) : (A.advantage (stateful (hs _).randomOracle ∅)).toReal ≤
      NoisyLearning.advantage mlwe65 B.lwe + (SelfTargetMSIS.advantage B.target).toReal + stockLoss L qh qs +
        oracleLoss (qh + (L + 2) * qs + 3) := by
  rw [← B.terms.1, ← B.terms.2.1]; exact mldsa_bound full L qh qs hX A h

/-- SUF-CMA, with MSIS. -/
theorem strong_ends (A : X.strongUnforgeableAdv)
    (h : ∀ k, (A.main k).IsQueryBoundP (· matches .inr _) qs ∧ (A.main k).IsQueryBoundP (· matches .inl (.inr (.inl _))) qh)
    (B : Solvers full L fun k => dice (forger (A.main k))) : (A.advantage (stateful (hs _).randomOracle ∅)).toReal ≤
      NoisyLearning.advantage mlwe65 B.lwe + (SelfTargetMSIS.advantage B.target).toReal + stockLoss L qh qs +
        oracleLoss (qh + (L + 2) * qs + 3) + (SIS.advantage msis65 B.sis).toReal := by
  rw [← B.terms.1, ← B.terms.2.1, ← B.terms.2.2]; exact mldsa_strong full L qh qs hX A h

end Games.VCVio.N000001
