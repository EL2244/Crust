import ShannonKEM.Bridge.Assumption
import ShannonKEM.Bridge.Sampler
import ShannonKEM.ClassicalSecurity.LocatingErrors.Solver
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.LazySampling
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.RareEvents
/-!
# The square-root bound for a whole transcript

The solver can run a test at the test's own cost, with new memories for each run. So the bound for
several syndromes under one matrix applies twice. First the syndromes of the public key become
uniform, while the test computes those of the sender itself. Then the matrix `Â` is uniform, and the
sender's syndromes become uniform too.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Sum Function

theorem hasV_extend {X W κ : Type} {V : Wires X} (w : κ → W) {a : X → Bits κ} {b : X → Bits W}
    (ha : HasV V a) (hb : HasV V b) : HasV V fun x => extend w (a x) (b x) := fun i => by
  by_cases h : ∃ k, w k = i
  · simpa only [extend, dite_eq_left h] using ha _
  · simpa only [extend, dite_eq_right h] using hb i

/-- A solver executes some steps, in the memories whose names start with `r`, and then goes on. -/
theorem win_steps {X O W : Type} {y : X → Bits O} {r c : ℕ} {v : ℚ}
    (steps : List (Step noQueries W)) (V : Wires X) (s : X → State W) (m : X → Memory)
    (wires : HasV V fun x => (s x).wires) (memory : ∀ x p, (s x).memory p = m x (r :: p.1, p.2))
    (blank : ∀ x, MemoriesEmptyFrom (r + 1) (m x))
    (next : ∀ (V' : Wires X) (m' : X → Memory), (∀ g, Has V g → Has V' g) →
      HasV V' (fun x => (steps.foldl (Step.run fun _ => id) (s x)).wires) →
      (∀ x, MemoriesEmptyFrom (r + 1) (m' x)) → CanOutput y (Has V') m' c v) :
    CanOutput y (Has V) m (c + (steps.map Step.cost).sum) v := by
  induction steps generalizing V s m with
  | nil => exact next V m (fun _ => id) wires blank
  | cons step steps ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_comm step.cost, ← Nat.add_assoc]
    have rest (V' m') (up : ∀ {g}, Has V g → Has V' g) (wires memory blank) :=
      ih V' (fun x => Step.run (I := noQueries) (fun _ => id) (s x) step) m' wires memory blank
        fun V'' m'' up' => next V'' m'' fun g h => up' g (up h)
    cases step with
    | gate op a b result =>
      exact CanOutput.gates (C1.op (n := 0) (m := 0) op (wires a).c1 (wires b).c1) fun V' up new =>
        rest V' m up (hasV_extend _ (fun _ => new _ rfl) fun i => up (wires i)) memory blank
    | @load name address n word =>
      refine CanOutput.load (r :: name) address n wires fun V' up new => rest V' m up ?_ memory blank
      simp only [Step.run, State.write, memory]
      exact hasV_extend word new fun i => up (wires i)
    | store name address word =>
      refine CanOutput.store (W := Has V) (r :: name) address word wires wires (rest V _ id wires ?_ ?_)
      · rintro x ⟨l, a⟩
        simp [Step.run, update_memory, memory]
      · exact fun x i hi l a => (ite_eq_right fun h => by cases h; omega).trans (blank x i hi l a)
    | ask k => exact k.elim

/-- Decoding stays hard for a solver that may prepare an input with `n` gates and run a test on
it. -/
theorem hardGiven {Ω B In : Type} [Fintype Ω] [Nonempty Ω] (b : B)
    (test : ClassicalProgram noQueries In Unit) (prepare : Ω → Bits B → Bits In) (n : ℕ)
    (cost : ∀ ω {X : Type} (V : Wires X) (u : X → Bits B), HasV V u →
      Cost n V (vec fun x => prepare ω (u x))) {W N r t : ℕ} (hard : DecodingIsHard W N r t) :
    DecodingIsHardGiven (fun ω u => test.eval (prepare ω u) () = 1)
      (test.cost + n + 2) W N r t := by
  refine CanSimulate.decodingIsHardGiven (fun X O y V u m r c pay input blank next => ?_) hard
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  refine CanOutput.fix_coins (f := fun ω x => pay x (test.eval (prepare ω (u x)) () = 1)) fun ω =>
    CanOutput.with_constants (input b) <| CanOutput.gates (cost ω V u fun i => .inl (input i)) fun V' up prepared => ?_
  refine win_steps (r := r) test.steps V' (fun x => .start (prepare ω (u x))) m
    (Sum.rec (fun i => prepared _ ⟨i, rfl⟩) fun _ => .const 0)
    (fun x p => (blank x r le_rfl _ _).symm) (fun x i hi => blank x i (by omega))
    fun V'' m' up' result => next _ m' _ (fun g h => up' g (up (.inl h))) ?_
  have isBit (a : Bit) : bit (a = 1) = a := by rcases F01 a with rfl | rfl <;> simp [bit]
  simp only [isBit]
  exact result (test.output ())

variable {P : Params}

/-- The matrix `Â` with the syndromes of the sender's vectors `f`. -/
def withSyndromes (C : Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k)) (f : Fin P.ℓB → Weighted P) :
    Bits P.Transcript :=
  fun p => appendColumns C (fun j => syndromeUnder C (f j)) p.1 p.2

theorem withSyndromes_cost (f : Fin P.ℓB → Weighted P) {X : Type} {V : Wires X} {C : X → Table _ _}
    (hC : HasM V C) :
    Cost ((P.k + P.ℓA) * (P.k + P.ℓB) * (P.k * 2 + 1)) V (vec fun x => withSyndromes (C x) f) := by
  have entry : ∀ p, C1 (Nat.card (Fin P.k) * 2 + 1) V fun x => withSyndromes (C x) f p
    | (r, inl c) => (hC r c).c1
    | (r, inr j) => C1.un (Sum.elim ((f j).1 ∘ inl) (fun _ => 0) r + ·)
      (C1.dot (x := fun x => C x r) (y := fun _ => (f j).1 ∘ inr) (hC r) fun _ => .const _)
  refine (Cost.all _ entry).le (le_of_eq ?_)
  simp only [Nat.card_prod, Nat.card_sum, Nat.card_fin]

/-- The two losses add up to at most `Φ`, and the overheads to at most `2 G`. -/
abbrev LossFits (P : Params) (Φa Φb G₀ Φ G : ℕ) : Prop :=
  (0 < P.k ∧ P.t ≤ P.k + P.k) ∧ 2 * (Φa + Φb) ≤ Φ ∧
    (P.k + P.ℓA) * (P.k + P.ℓB) * (P.k * 2 + 1) + 2 + G₀ ≤ 2 * G

theorem sqrt_add_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 2 * (a + b) ≤ c) :
    √a + √b ≤ √c :=
  (le_abs_self _).trans (Real.abs_le_sqrt (by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]))

theorem squareRootBound {n r Φa Φb G₀ Φ G lam d most : ℕ} (keys : Search.RootBound ⟨P.k,
    0, P.k, P.t, P.ℓA⟩ n r Φa G₀ most) (ciphertexts : Search.RootBound ⟨P.k,
    P.ℓA, P.k, P.t, P.ℓB⟩ n r Φb G₀ most) (fits : LossFits P Φa Φb G₀ Φ G) :
    ClassicalLevel.SquareRootBound ⟨P, ⟨n, r, P.t⟩, lam, d, G⟩ Φ most := by
  obtain ⟨⟨hk, ht⟩, loss, overhead⟩ := fits
  have := nonempty_weighted ht
  refine fun W (test : ClassicalProgram noQueries P.Transcript Unit) pos small hard => ?_
  have hard := decodingIsHard hard le_rfl
  let rate (C) := (unif (Fin P.ℓB → Weighted P)).pr fun f => test.eval (withSyndromes C f) () = 1
  have key := SqrtLe.sqrt_le <| keys pos small <| hardGiven (inl ⟨0, hk⟩, inl ⟨0, hk⟩) test
    (fun f (M : Bits ((Fin P.k ⊕ Fin 0) × (Fin P.k ⊕ Fin P.ℓA))) => withSyndromes
    (fun r c => M (inl c, r)) f) _ (fun f _ _ _ hu => withSyndromes_cost f fun _ _ => hu _) hard
  have sender := SqrtLe.sqrt_le <| ciphertexts pos small <|
    hardGiven (inl ⟨0, hk⟩, inl ⟨0, hk⟩) test (fun (_ : Unit) (M : Bits P.Transcript) => M)
    ((P.k + P.ℓA) * (P.k + P.ℓB) * (P.k * 2 + 1)) (fun _ _ _ _ hu => .done hu.vec) hard
  have once (p : Prop) : Pr (fun _ : Unit => p) = ind p := avg_const _
  simp only [once, ← Pr.eq_1] at sender
  simp only [cast_avg, cast_Pr] at key sender
  have real : P.realTranscript.pr (test.eval · () = 1) =
      (unif (Table (Fin P.k ⊕ Fin 0) (Fin P.k))).ex fun A => (unif (Fin P.ℓA → Weighted P)).ex
      fun e => rate fun r c => appendColumns A (fun i => syndromeUnder A (e i)) (inl c) r := by
    simp only [Params.realTranscript, iid_hasWeight, Law.pr_bind, ex_law]
    rw [← ex_unif_comp (e := fun A : Table (Fin P.k ⊕ Fin 0) (Fin P.k) => Matrix.of (A ∘ inl))
      (law_bijective ⟨fun _ _ h => funext (Sum.rec (congrFun h) (·.elim0)), fun A => ⟨A ⧺ 0, rfl⟩⟩)]
    refine Law.ex_congr _ fun A => Law.ex_congr _ fun e => ?_
    exact congrArg rate (a₁ := (fun r c => A (inl c) r) ⧺ fun i c => syndromeUnder A (e i) (inl c))
      (funext fun r => by cases r <;> rfl)
  have middle := ex_unif_comp (e := fun (M : Table (Fin P.k ⊕ Fin 0) (Fin P.k ⊕ Fin P.ℓA)) r c => M
    (inl c) r) (law_bijective ⟨fun _ _ h => funext (Sum.rec (fun c => funext fun r => congrFun
    (congrFun h r) c) (·.elim0)), fun C => ⟨(fun c r => C r c) ⧺ 0, rfl⟩⟩) rate
  have uniform := pr_unif_comp (e := fun (M : Table _ _) (p : P.Transcript) => M p.1 p.2)
    (law_bijective (bijective_iff_has_inverse.2 ⟨fun x r c => x (r, c), fun _ => rfl,
    fun _ => rfl⟩)) (test.eval · () = 1)
  have combine {p p' q q' u u' a b c : ℝ} (h : √p ≤ √q + √a) (h' : √q' ≤ √u + √b) (hp : p' = p)
      (hq : q = q') (hu : u = u') (sum : √a + √b ≤ √c) : √p' ≤ √u' + √c := by
    subst hp hq hu
    linarith
  refine combine key sender real middle uniform ?_
  generalize (P.k + P.ℓA) * (P.k + P.ℓB) * (P.k * 2 + 1) = gates at overhead ⊢
  have product : 2 * (Φa + Φb) * (test.cost + gates + 2 + G₀ : ℝ) ≤ Φ * (test.cost + 2 * G) := by
    exact_mod_cast Nat.mul_le_mul loss (show test.cost + gates + 2 + G₀ ≤
      test.cost + 2 * G by omega)
  push_cast
  refine sqrt_add_sqrt_le (by positivity) (by positivity)
    (le_of_eq_of_le (by ring) (div_le_div_of_nonneg_right product W.cast_nonneg))

end ShannonKEM.KEM.Bridge
