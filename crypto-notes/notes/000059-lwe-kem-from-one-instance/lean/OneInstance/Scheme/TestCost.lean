import OneInstance.Scheme.Game
import OneInstance.Cost.BlackBox
import OneInstance.Gates.Matrices

/-!
# From an eavesdropper to a test: the cost

The test for a position computes the other syndromes, adds the message, runs the eavesdropper once and compares her `N`
guesses with the message. Its own work is at most `2mN + 2⁴²` gates.
-/

noncomputable section
namespace OneInstance.Parameters
open Matrix Complexity Cryptography

variable (P : Parameters) {N : ℕ} {Q R : Type} [Bits Q] [Bits R]

/-! ## The pieces -/

/-- The gates for one syndrome: a multiplication and an addition for each entry of the matrix. -/
def syndromeGates : ℕ := (P.n + P.ℓA) * (P.n * 2 ^ 11)

theorem blackBox_syndrome :
    BlackBox (fun (_ : Q → Law R) (C : P.TestMatrix) => P.sample.map (syndrome C)) 0 P.syndromeGates := by
  refine .draw P.sample fun e => .output ?_
  have entry (i) : HasCirc (fun C : P.TestMatrix => syndrome C e i) (P.n * 2 ^ 11) :=
    (hasCirc_add_dotProduct.comp_proj (f := fun C : P.TestMatrix => (Sum.elim (e ∘ .inl) 0 i, C i, e ∘ .inr))
      ((IsProj.const _).prodMk ((IsProj.apply i).prodMk (.const _)))).mono (by simp)
  exact (HasCirc.pi_const entry).mono (by simp [syndromeGates])

theorem blackBox_challenges : BlackBox (fun (_ : Q → Law R) => P.challenges 1) 0 (ℓB * P.syndromeGates) :=
  (BlackBox.pi fun _ : Fin 1 => .pi fun _ : Fin ℓB => P.blackBox_syndrome).mono (by simp) (by simp)

theorem blackBox_insertAt {k : ℕ} (i : Fin k) :
    BlackBox (fun (_ : Q → Law R) (x : P.TestMatrix × P.TestVector) => P.insertAt i x.1 x.2) 0 (k * P.syndromeGates) := by
  refine (BlackBox.pi (r := 0) (s := P.syndromeGates) fun j => ?_).mono (by simp) (by simp)
  split_ifs
  · exact (BlackBox.draw (unif _) fun y => .output (IsProj.const y).hasCirc).congr fun _ _ => (Law.bind_pure _).symm
  · exact .output IsProj.id.snd.hasCirc
  · exact P.blackBox_syndrome.comp (s' := 0) IsProj.id.fst.hasCirc

/-- Comparing `N` guesses with a hard-wired message. -/
theorem hasCirc_compare (μ : P.Message) :
    HasCirc (fun guess : Fin N → P.Message => decide (∃ k, guess k = μ)) (N * (P.m + 1) + 1) := by
  have allWrong := HasCirc.prod_unary Finset.univ (fun _ right => 1 - right)
    fun (k : Fin N) _ => (hasCirc_eq_const μ).comp_proj (IsProj.apply (δ := fun _ => P.Message) k)
  refine (HasCirc.of_bits fun j =>
    (HasCirc.op (· - ·) (IsProj.const 1).hasCirc (s := 0) allWrong).congr fun guess => ?_).mono ?_
  · by_cases found : ∃ k, guess k = μ
    · rw [Finset.prod_eq_zero (Finset.mem_univ found.choose) (by simp [found.choose_spec])]
      simp [found]
    · rw [Finset.prod_eq_one fun k _ => by simp [not_exists.1 found k]]
      simp [found]
  · simp [len_fun, m, mul_comm]

/-- Adding a hard-wired message to the syndromes. -/
theorem hasCirc_mask (encoded : P.Challenge) :
    HasCirc (fun v : P.Challenge => P.ciphertextOf (v + encoded)) (ℓB * ((P.n + P.ℓA) * 130)) := by
  have entry (j i) : IsProj fun v : P.Challenge => v j i := by fun_prop
  have split : IsProj P.ciphertextOf :=
    .pi fun j => (IsProj.pi fun i => entry j (.inl i)).prodMk (.pi fun i => entry j (.inr i))
  have sum (j i) : HasCirc (fun v : P.Challenge => v j i + encoded j i) 130 :=
    hasCirc_add.comp_proj (f := fun v : P.Challenge => (v j i, encoded j i)) ((entry j i).prodMk (.const _))
  exact (split.comp_circ (f := (· + encoded)) (.pi_const fun j => .pi_const (sum j))).mono (by simp)

theorem isProj_keyOf : IsProj P.keyOf :=
  have entry (i j) : IsProj fun Â : P.TestMatrix => Â i j := (IsProj.apply j).comp (IsProj.apply i)
  (IsProj.pi fun i => .pi fun j => entry (.inl j) i).prodMk (.pi fun i => .pi fun j => entry (.inr i) j)

/-- The gates of the experiment: adding the message, and the comparison. -/
def gameGates (N : ℕ) : ℕ := ℓB * ((P.n + P.ℓA) * 130) + (N * (P.m + 1) + 1)

theorem blackBox_game :
    BlackBox (fun (E : P.Eavesdropper N) (x : P.TestMatrix × (Fin 1 → P.Challenge)) => P.game E x.1 x.2) 1
      (P.gameGates N) := by
  unfold game
  refine .draw (unif P.Message) fun μ => ?_
  have key : HasCirc (fun x : P.TestMatrix × (Fin 1 → P.Challenge) => P.keyOf x.1) 0 :=
    (P.isProj_keyOf.comp IsProj.id.fst).hasCirc
  have view := key.prodMk ((P.hasCirc_mask (P.encode μ)).comp_proj (f := fun x => x.2 0) (by fun_prop))
  have whole := (BlackBox.self.comp view).map (g := fun _ (guess : Fin N → P.Message) => decide (∃ k, guess k = μ))
    ((P.hasCirc_compare μ).comp_proj IsProj.id.snd)
  exact whole.mono le_rfl (by simp [gameGates])

/-! ## The tests -/

/-- The gates of the experiment together with one honest challenge. -/
def experimentGates (N : ℕ) : ℕ := ℓB * P.syndromeGates + P.gameGates N

theorem isProj_keyMatrix : IsProj fun x : P.TestMatrix × (Fin P.ℓA → P.TestVector) =>
    P.keyMatrix (x.1.toRows₁, fun i => x.2 i ∘ .inl) :=
  .pi fun i => .pi fun j => match i with
    | .inl i => (IsProj.apply i).comp ((IsProj.apply (Sum.inl j)).comp IsProj.id.fst)
    | .inr i => (IsProj.apply (Sum.inl j)).comp ((IsProj.apply i).comp IsProj.id.snd)

theorem blackBox_withKey : BlackBox (fun (E : P.Eavesdropper N) (x : P.TestMatrix × (Fin P.ℓA → P.TestVector)) =>
    P.withKey (P.game E) (x.1.toRows₁, fun i => x.2 i ∘ .inl)) 1 (P.experimentGates N) := by
  have experiment := P.blackBox_challenges.bind (G := fun E : P.Eavesdropper N => P.game E) P.blackBox_game
  have whole := experiment.comp (s' := 0) P.isProj_keyMatrix.hasCirc
  rw [zero_add, add_zero] at whole
  exact whole

theorem blackBox_withChallenge : BlackBox (fun (E : P.Eavesdropper N) (x : P.TestMatrix × P.Challenge) =>
    P.withChallenge (P.game E) 0 x.1 x.2) 1 (P.experimentGates N) := by
  have experiment := (P.blackBox_game (N := N)).comp (s' := 0)
    (g := fun x : (P.TestMatrix × P.Challenge) × (Fin 1 → P.Challenge) => (x.1.1, Function.update x.2 0 x.1.2))
    (IsProj.id.fst.fst.prodMk (.update (δ := fun _ : Fin 1 => P.Challenge) 0 IsProj.id.snd IsProj.id.fst.snd)).hasCirc
  have whole := (P.blackBox_challenges.comp (s' := 0) (IsProj.id.fst (γ := P.Challenge)).hasCirc).bind
    (G := fun (E : P.Eavesdropper N) x honest => P.game E x.1 (Function.update honest 0 x.2)) experiment
  rw [zero_add, add_zero, add_zero] at whole
  exact whole

variable {P}

theorem test_gates_le (listed : P ∈ sets) {k : ℕ} (few : k = P.ℓA ∨ k = ℓB) :
    k * P.syndromeGates + P.experimentGates N ≤ 2 * P.m * N + 2 ^ 42 := by
  simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;>
    simp only [experimentGates, syndromeGates, gameGates, m, ℓB, set₁, set₂, set₃] at few ⊢ <;> omega

/-- A test fills in the other vectors of its list, and runs the rest of the experiment. -/
theorem blackBox_test (listed : P ∈ sets) {k : ℕ} (few : k = P.ℓA ∨ k = ℓB) (i : Fin k)
    {rest : (Q → Law R) → P.TestMatrix × (Fin k → P.TestVector) → Law Bool} (cheap : BlackBox rest 1 (P.experimentGates N)) :
    BlackBox (fun A (x : P.TestMatrix × P.TestVector) => (P.insertAt i x.1 x.2).bind fun v => rest A (x.1, v))
      1 (2 * P.m * N + 2 ^ 42) := by
  have outcome := cheap.comp (s' := 0)
    (g := fun x : (P.TestMatrix × P.TestVector) × (Fin k → P.TestVector) => (x.1.1, x.2))
    (IsProj.id.fst.fst.prodMk IsProj.id.snd).hasCirc
  have whole := (P.blackBox_insertAt i).bind (G := fun A x v => rest A (x.1, v)) outcome
  rw [zero_add, add_zero] at whole
  exact whole.mono le_rfl (test_gates_le listed few)

/-- The test for a position runs the eavesdropper once, and uses at most `2mN + 2⁴²` gates of its own. -/
theorem blackBox_messageTest (listed : P ∈ sets) (i : P.Position) :
    BlackBox (P.messageTest (N := N) i) 1 (2 * P.m * N + 2 ^ 42) := by
  rcases i with i | j
  · exact (blackBox_test listed (.inl rfl) i P.blackBox_withKey).congr fun E x => by
      simp [messageTest, keyTest]
  · exact (blackBox_test listed (.inr rfl) j P.blackBox_withChallenge).congr fun E x => by
      simp [messageTest, challengeTest]

end OneInstance.Parameters
