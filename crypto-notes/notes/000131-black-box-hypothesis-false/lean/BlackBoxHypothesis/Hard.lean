import BlackBoxHypothesis.Answers
import BlackBoxHypothesis.Property
import Shared.Complexity.Classes.Amplification
import Shared.Probability.Part

/-!
# It is hard from an oracle (Section 5.2)

The functions `h_{k,ρ}` all have circuits of one polynomial size, and have the property just when `k` begins with 1. So a black-box
algorithm guesses the first bit of the key from an oracle for `h_{k,ρ}`. By comparing the guess with its own input, an attacker then
tells the beginning of the key from an independent string, contradicting Proposition 4.2.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography ApproximateObfuscation Filter

/-- A probabilistic polynomial-time algorithm with a Boolean oracle. Its input is made from the security parameter, the advice and the
coins. -/
structure Guesser (X : Type) [Coded X] where
  algorithm : OracleAlgorithm X (List F2) F2 Bool
  input : ℕ × List Bool × List Bool → X
  advice : ℕ → List Bool
  coins : ℕ → ℕ
  fast : algorithm.IsPolyTime
  input_efficient : PolyTime input
  advice_short : PBound enc fun n => (advice n).length
  coins_efficient : PolyTime coins

namespace Guesser

variable {X : Type} [Coded X] (G : Guesser X) (F : ExtractableFamily) {n : ℕ}

/-- The input of the algorithm, when its coins are `r`. -/
def start (n : ℕ) (r : Str (G.coins n)) : X := G.input (n, G.advice n, List.ofFn fun i => F2.toBool (r i))

/-- For every member of the family, the guess is the first bit of the key with probability greater than `2 / 3`. -/
def Predicts : Prop := ∀ n (k : F.Key n) ρ, 2 / 3 < coinProb (G.coins n) fun r =>
  G.algorithm.run (F.member k ρ).onString (G.input (n, G.advice n, r)) = true ↔ BeginsWithOne k.1

/-! ## The attacker -/

/-- The number of queries has a bound that does not depend on the coins. -/
theorem exists_rounds_le : ∃ rounds : ℕ → ℕ, PolyTime rounds ∧ ∀ n r, G.algorithm.rounds (G.start n r) ≤ rounds n := by
  have count : PTime (ext (fun n => enc (n, G.advice n)) fun n => Str (G.coins n)) fun p =>
      G.algorithm.rounds (G.start p.1 p.2) := by
    have parameter : PTime (fun n => enc (n, G.advice n)) fun n => n := PTree.self.fst
    have advice : PTime (fun n => enc (n, G.advice n)) G.advice := PTree.self.snd
    unfold start
    polytime [G.fast.rounds, G.input_efficient, G.coins_efficient]
  have coins := G.coins_efficient.call (e := fun n => enc (n, G.advice n)) (x := fun n => n) PTree.self.fst
  obtain ⟨bound, polynomial, le⟩ := count.pbound.exists_forall_le (by ptime)
  obtain ⟨rounds, easy, le'⟩ :=
    (polynomial.pull_of_size id (PTime.self.size.pair ((Bounded.const Bool).psize_list G.advice_short))).exists_ptime
  exact ⟨rounds, easy.polyTime, fun n r => (le ⟨n, r⟩).trans (le' n)⟩

/-- The address that the algorithm asks about next, after the answers `bits`. -/
def asks (n : ℕ) (x : X) (bits : List F2) : Str (F.arity n) := fun t => (G.algorithm.query x bits).getD t 0

/-- A query to `h_{k,ρ}` is answered with one query to `f_{k,ρ}`. These are the bits that the algorithm has received, given the answers
of `f_{k,ρ}`. -/
def received (n : ℕ) (x : X) (answers : List (Str (F.outputs n))) : List F2 :=
  answers.foldl (fun bits y => bits ++ [F.select n (G.asks F n x bits) y]) []

open Classical in
/-- The attacker runs the algorithm, and accepts if the result is the first bit of its own input. -/
def attacker (rounds : ℕ → ℕ) (n : ℕ) : OracleMachine (Str n) (Str (F.inputs n)) (Str (F.outputs n)) where
  coins := G.coins n
  rounds := rounds n
  query := fun (_, r, answers) => F.point n (G.asks F n (G.start n r) (G.received F n (G.start n r) answers))
  output := fun (w, r, answers) =>
    let x := G.start n r
    if G.algorithm.output x ((G.received F n x answers).take (G.algorithm.rounds x)) = true ↔ BeginsWithOne w then 1 else 0

/-- With the oracle `f_{k,ρ}`, the attacker does run the algorithm on `h_{k,ρ}`. -/
theorem accepts_attacker {rounds : ℕ → ℕ} (enough : ∀ r, G.algorithm.rounds (G.start n r) ≤ rounds n) (w : Str n)
    (k : F.Key n) (ρ) : (G.attacker F rounds n).accepts w (F.eval n k ρ) =
      (unif _).pr fun r => G.algorithm.run (F.member k ρ).onString (G.start n r) = true ↔ BeginsWithOne w := by
  refine Law.pr_congr (unif (Str (G.coins n))) fun r => ?_
  have faithful (t : ℕ) : G.received F n (G.start n r) ((fun sofar =>
      sofar ++ [F.eval n k ρ ((G.attacker F rounds n).query (w, r, sofar))])^[t] []) =
      G.algorithm.answers (F.member k ρ).onString (G.start n r) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', OracleAlgorithm.answers, ← ih, received, List.foldl_append]
      rfl
  have all : G.received F n (G.start n r) ((G.attacker F rounds n).answers w r (F.eval n k ρ)) = _ := faithful (rounds n)
  generalize (G.attacker F rounds n).answers w r (F.eval n k ρ) = answers at all
  simp [attacker, all, take_answers _ _ _ (enough r), OracleAlgorithm.run]

/-! ## It is efficient -/

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {x : α → X}

@[ptime] theorem ptime_asks {bits : α → List F2} (hn : PTime e n) (hx : PTime e x) (hbits : PTime e bits) :
    PTime e fun a => G.asks F (n a) (x a) (bits a) := by
  have query : PTime e fun a => G.algorithm.query (x a) (bits a) := G.fast.query.call (hx.pair hbits)
  unfold asks
  ptime

@[ptime] theorem ptime_received {answers : ∀ a, List (Str (F.outputs (n a)))} (hn : PTime e n) (hx : PTime e x)
    (hanswers : PTime e answers) : PTime e fun a => G.received F (n a) (x a) (answers a) :=
  PTime.foldl_of_invariant (l := answers) (f := fun a bits y => bits ++ [F.select (n a) (G.asks F (n a) (x a) bits) y])
    (z := fun _ => []) (fun _ i (bits : List F2) => bits.length ≤ i)
    ((SmallIf.length_le hanswers.length.pbound (.const F2)).mono fun _ _ ⟨_, le, short⟩ => short.trans le)
    (fun _ => le_rfl) (by simp) hanswers .nil (by ptime)

theorem isEfficient_attacker [Coded α] {rounds : ℕ → ℕ} (easy : PolyTime rounds) (hn : PTime enc n)
    (advice : PTime enc fun a => G.advice (n a)) : OracleMachine.IsEfficient fun a => G.attacker F rounds (n a) := by
  have coins := G.coins_efficient.call hn
  have start : PTime (ext enc fun a => Str (n a) × Str (G.coins (n a)) × List (Str (F.outputs (n a)))) fun p =>
      G.start (n p.1) p.2.2.1 := G.input_efficient.call (by ptime)
  refine ⟨coins.polyTime, (easy.call hn).polyTime, efficient_iff.2 ?_, efficient_iff.2 ?_⟩ <;> dsimp only [attacker]
  · ptime
  · polytime [G.fast.rounds, G.fast.output]

end

/-- The attacker takes polynomial time, and needs advice only if the guesser does. -/
theorem canRun_attacker {rounds : ℕ → ℕ} (easy : PolyTime rounds) :
    ∀ {𝒜 : Attackers}, (𝒜 = .uniform → ∀ n, G.advice n = []) → 𝒜.CanRun (G.attacker F rounds)
  | .uniform, noAdvice => G.isEfficient_attacker F easy .self (PTime.nil.congr (noAdvice rfl))
  | .nonuniform, _ =>
    let ⟨c, short⟩ := G.advice_short.le_poly_size
    ⟨G.advice, c, short, G.isEfficient_attacker F easy PTime.self.subtypeVal.fst
      (PTime.self.subtypeVal.snd.congr fun p => p.2.symm)⟩

/-! ## It has advantage one sixth -/

theorem pr_beginsWithOne (n : ℕ) (guess : Prop) : ((unif (Str (n + 1))).pr fun w => guess ↔ BeginsWithOne w) = 1 / 2 := by
  classical
  simp only [BeginsWithOne, List.ofFn_succ, List.head?_cons, Option.some.injEq]
  rw [pr_unif_comp (law_apply (K := fun _ : Fin (n + 1) => F2) 0) fun b => guess ↔ b = 1, Law.pr_eq, ex_unif_F2]
  by_cases right : guess <;> simp [right]

theorem coinProb_eq_pr_str (m : ℕ) (event : List Bool → Prop) :
    coinProb m event = (unif (Str m)).pr fun r => event (List.ofFn fun i => F2.toBool (r i)) :=
  (coinProb_eq_pr m event).trans (pr_unif_comp (e := fun (r : Str m) i => F2.toBool (r i)) (law_bijective
    (Function.bijective_iff_has_inverse.2 ⟨fun r i => F2.ofBool (r i), fun _ => by simp, fun _ => by simp⟩)) _).symm

/-- If oracle access hides the beginning of the key, then its first bit cannot be guessed. -/
theorem not_predicts {𝒜 : Attackers} (hides : F.Hides 𝒜) (noAdvice : 𝒜 = .uniform → ∀ n, G.advice n = []) :
    ¬G.Predicts F := by
  intro predicts
  obtain ⟨rounds, easy, enough⟩ := G.exists_rounds_le
  have vanishes := (hides _ (G.canRun_attacker F easy noAdvice) 0).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, small⟩ := (vanishes.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6)).exists
  simp only [Function.comp_apply, pow_zero, one_mul] at small
  have secret (k : F.Key (n + 1)) (ρ) : 2 / 3 ≤ (G.attacker F rounds (n + 1)).accepts k.1 (F.eval _ k ρ) := by
    rw [G.accepts_attacker F (enough _)]
    exact (predicts _ k ρ).le.trans_eq (coinProb_eq_pr_str ..)
  have independent (k : F.Key (n + 1)) (ρ) :
      ((unif _).ex fun w => (G.attacker F rounds (n + 1)).accepts w (F.eval _ k ρ)) = 1 / 2 := by
    simp only [G.accepts_attacker F (enough _)]
    exact (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun r => pr_beginsWithOne n _).trans (Law.ex_const _ _))
  refine small.not_ge (Law.const_le_ex _ fun w => ?_)
  rw [Law.ex_comm]
  refine Law.const_le_ex _ fun r => ?_
  rw [Law.ex_sub, Law.ex_const, independent]
  linarith [secret (w, r.1) r.2]

end Guesser

/-! ## From a black-box algorithm to a guesser -/

namespace ExtractableFamily

variable (F : ExtractableFamily) (A : DiscrepancySets)

/-- The functions `h_{k,ρ}` have circuits that are all of the same size. -/
theorem exists_circuits : ∃ c, ∀ n (k : F.Key n) ρ, ∃ C : BoolCircuit, C.fn = F.member k ρ ∧ C.size = poly c n := by
  have short : SmallIf enc fun (s : ℕ) (p : Σ n, F.Key n × Str (F.seed n)) => p.1 < s + 1 := by
    obtain ⟨length, polynomial, le⟩ : Bounded (enc : ℕ → Tree) fun s => Σ n : Fin (s + 1), F.Key n × Str (F.seed n) := by
      ptime
    exact ⟨length, polynomial, fun s p lt => le s ⟨⟨p.1, lt⟩, p.2⟩⟩
  obtain ⟨c, small⟩ := exists_size_bound short (N := fun p => F.arity p.1) (fun p => (F.member p.2.1 p.2.2).eval) (by ptime)
    (by dsimp only [member]; ptime)
  exact ⟨c, fun n k ρ => BoolCircuit.exists_of_hasSize (small n ⟨n, k, ρ⟩ n.lt_succ_self)⟩

/-- A circuit for `h_{k,ρ}` is in the language if and only if `k` begins with 1. -/
theorem mem_language_iff {n : ℕ} {k : F.Key n} {ρ} {C : BoolCircuit} (computes : C.fn = F.member k ρ) :
    C ∈ circuitsWith (F.property A) ↔ BeginsWithOne k.1 :=
  show C.fn ∈ F.property A ↔ _ from computes ▸ F.member_mem_property A k ρ

/-- **The language has no efficient black-box algorithm,** since one would guess the first bit of the key. -/
theorem not_hasBlackBoxAlgorithm (hides : F.Hides .uniform) : ¬HasBlackBoxAlgorithm (circuitsWith (F.property A)) := by
  rintro ⟨S, c, fast, correct⟩
  obtain ⟨d, circuits⟩ := F.exists_circuits
  refine Guesser.not_predicts
    { algorithm := S, input p := (F.arity p.1, poly d p.1, p.2.2), advice _ := [], coins n := poly c (poly d n), fast
      input_efficient := by efficient, advice_short := .const 0, coins_efficient := by efficient }
    F hides (fun _ _ => rfl) fun n k ρ => ?_
  obtain ⟨C, computes, size⟩ := circuits n k ρ
  have correct := correct C
  rwa [F.mem_language_iff A computes, computes, size] at correct

/-- The same with advice. The guesser is given the advice for the circuits of the functions `h_{k,ρ}`. -/
theorem not_hasBlackBoxAlgorithmWithAdvice (hides : F.Hides .nonuniform) :
    ¬HasBlackBoxAlgorithmWithAdvice (circuitsWith (F.property A)) := by
  rintro ⟨S, c, advice, fast, ⟨a, short⟩, correct⟩
  obtain ⟨d, circuits⟩ := F.exists_circuits
  refine Guesser.not_predicts
    { algorithm := S, input p := (F.arity p.1, poly d p.1, p.2), advice n := advice (F.arity n) (poly d n)
      coins n := poly c (poly d n), fast, input_efficient := by efficient, coins_efficient := by efficient
      advice_short := PBound.of_le (n := fun n => poly a (F.arity n + poly d n)) (by ptime) fun _ => short .. }
    F hides nofun fun n k ρ => ?_
  obtain ⟨C, computes, size⟩ := circuits n k ρ
  have correct := correct C
  rwa [F.mem_language_iff A computes, computes, size] at correct

end ExtractableFamily

end BlackBoxHypothesis
