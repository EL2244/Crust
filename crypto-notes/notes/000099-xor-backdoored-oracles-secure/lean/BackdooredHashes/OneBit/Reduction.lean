import BackdooredHashes.OneBit.Coins
import Shared.Cryptography.Ideal.Indifferentiability

/-!
# Reduction to one-bit answers

This is the end of Section 4.1. A table is a string of bits indexed by `Fin N × Fin m`. A query to a hash function is a
special case of a backdoor query, and a query with an `ℓ`-bit answer is `ℓ` queries with one-bit answers. So a
distinguisher that receives `q` bits is one that makes `q` one-bit queries (`Test.bitwise`), and a simulator for one-bit
questions answers the longer ones bit by bit (`wordwise`).
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Function

variable {N m ℓ q : ℕ} {I Q : Type}

/-! ## A word, one bit at a time -/

/-- Ask `ℓ` one-bit queries in turn, and return the word of their answers. -/
def askAll : {ℓ : ℕ} → (Fin ℓ → Q) → QueryAlg Q Bit (Word ℓ)
  | 0, _ => .ret Fin.elim0
  | _ + 1, g => .ask (g 0) fun b => (askAll fun i => g i.succ).bind fun rest => .ret (Fin.cons b rest)

theorem run_askAll (g : Fin ℓ → Q) (O : Q → Bit) : (askAll g).run O = fun i => O (g i) := by
  induction ℓ with
  | zero => exact funext (·.elim0)
  | succ ℓ ih => exact funext fun i => by cases i using Fin.cases <;> simp [askAll, ih]

theorem atMost_askAll (g : Fin ℓ → Q) : (askAll g).AtMost ℓ := by
  induction ℓ with
  | zero => exact QueryAlg.atMost_ret _
  | succ ℓ ih => exact QueryAlg.atMost_ask_succ.2 fun _ => (ih _).map _

section
variable (S : Simulator (Question I) Bit I Bit) (z : I → Bit)

/-- Reading a word of `z` does not involve the simulator. -/
theorem askAll_positions (g : Fin ℓ → I) (k : Word ℓ → BitTest I) (s : S.State) :
    verdict S z ((askAll fun i => .inl (g i)).bind k) s = verdict S z (k ((askAll g).run z)) s ∧
      lookups S z ((askAll fun i => .inl (g i)).bind k) s = lookups S z (k ((askAll g).run z)) s := by
  induction ℓ with
  | zero => exact ⟨rfl, rfl⟩
  | succ ℓ ih => simp [askAll, verdict, lookups, QueryAlg.bind_assoc, ih]

private theorem wrap_bind {α β : Type} (A : QueryAlg (Question I) Bit α) (k : α → QueryAlg (Question I) Bit β)
    (s : S.State) : S.wrap (A.bind k) s = (S.wrap A s).bind fun p => S.wrap (k p.1) p.2 := by
  induction A generalizing s <;> simp [Simulator.wrap, QueryAlg.bind_assoc, *]

/-- The simulator may answer several questions in a row as a single job. -/
theorem askAll_questions (g : Fin ℓ → Question I) (k : Word ℓ → BitTest I) (s : S.State) :
    let job := S.wrap (askAll g) s
    verdict S z ((askAll fun i => .inr (g i)).bind k) s = verdict S z (k (job.run z).1) (job.run z).2 ∧
      lookups S z ((askAll fun i => .inr (g i)).bind k) s =
        (job.asked z).length + lookups S z (k (job.run z).1) (job.run z).2 := by
  induction ℓ generalizing s with
  | zero => simp [askAll, Simulator.wrap]
  | succ ℓ ih => simp [askAll, verdict, lookups, Simulator.wrap, wrap_bind, QueryAlg.bind_assoc, ih, add_assoc]

end

/-! ## The distinguisher -/

/-- The question `f` about hash function `i`. -/
def Question.about (i : Fin 2) (f : Table N m → Bit) : Question (Fin N × Fin m) :=
  if i = 0 then .aboutX fun x => f (curry x) else .aboutY fun y => f (curry y)

/-- The questions whose answers make up the answer to a query. -/
def Query.questions : (query : Query N m) → Fin query.bits → Question (Fin N × Fin m)
  | .hash i a, t => .about i (· a t)
  | .backdoor i _ f, t => .about i (f · t)

theorem trueAnswers_questions (H : Fin 2 → Table N m) (query : Query N m) :
    (List.ofFn fun t => trueAnswers (uncurry (H 0)) (uncurry (H 1)) (.inr (query.questions t))) = oracles H query := by
  have about i f : trueAnswers (uncurry (H 0)) (uncurry (H 1)) (.inr (.about i f)) = f (H i) := by fin_cases i <;> rfl
  cases query with
  | hash i a => exact congrArg List.ofFn (funext fun t => about i (· a t))
  | backdoor i ℓ f => exact congrArg List.ofFn (funext fun t => about i (f · t))

/-- The same distinguisher, receiving its answers one bit at a time. -/
def Test.bitwise : Test N m → BitTest (Fin N × Fin m)
  | .ret b => .ret b
  | .ask (.inl a) k => (askAll fun t => .inl (a, t)).bind fun word => Test.bitwise (k (.inl word))
  | .ask (.inr query) k =>
    (askAll fun t => .inr (query.questions t)).bind fun word => Test.bitwise (k (.inr (List.ofFn word)))

/-- It makes one query for each bit received. -/
theorem atMost_bitwise {d : Test N m} (h : d.CostsAtMost (Sum.elim (fun _ => m) Query.bits) q) :
    (Test.bitwise d).AtMost q := by
  induction d generalizing q with
  | ret b => exact QueryAlg.atMost_ret _
  | ask query k ih =>
    cases query <;> exact ((atMost_askAll _).bind fun _ => ih _ (h.2 _)).mono (Nat.add_sub_of_le h.1).le

/-- It has the same output in the real world. -/
theorem run_bitwise (H : Fin 2 → Table N m) (d : Test N m) :
    (Test.bitwise d).run (trueAnswers (uncurry (H 0)) (uncurry (H 1))) =
      d.run (Sum.map (xorCombiner H) (oracles H)) := by
  induction d with
  | ret b => rfl
  | ask query k ih =>
    cases query <;> simp only [Test.bitwise, QueryAlg.run_bind, run_askAll, trueAnswers_questions] <;> exact ih _

/-! ## The simulator -/

/-- Answer each query bit by bit with the simulator `S`. A bit of `z` costs one query to the random oracle. -/
abbrev wordwise (S : Simulator (Question (Fin N × Fin m)) Bit (Fin N × Fin m) Bit) : BackdoorSimulator N m where
  State := S.State
  init := S.init
  step s query :=
    ((S.wrap (askAll query.questions) s).subst fun j => .ask j.1 fun word => .ret (word j.2)).map
      fun result => (List.ofFn result.1, result.2)

/-- In the ideal world, the output and the number of the simulator's queries are the same in both models. -/
theorem run_wordwise (S : Simulator (Question (Fin N × Fin m)) Bit (Fin N × Fin m) Bit) (RO : Table N m) (d : Test N m)
    (s : S.State) : (wordwise S).run RO d s = verdict S (uncurry RO) (Test.bitwise d) s ∧
      (wordwise S).queries RO d s = lookups S (uncurry RO) (Test.bitwise d) s := by
  have flat : (fun j : Fin N × Fin m => RO j.1 j.2) = uncurry RO := rfl
  induction d generalizing s with
  | ret b => exact ⟨rfl, rfl⟩
  | ask query k ih =>
    cases query <;>
      simp [Simulator.run, Simulator.queries, Test.bitwise, askAll_positions, askAll_questions, run_askAll, ih, flat]

/-! ## The reduction -/

/-- A uniform table is a uniform string of bits. -/
theorem ex_uncurry (φ : (Fin N × Fin m → Bit) → ℝ) :
    ((unif (Table N m)).ex fun h => φ (uncurry h)) = (unif (Fin N × Fin m → Bit)).ex φ :=
  ex_unif_equiv (Equiv.curry _ _ _).symm φ

/-- Two independent uniform tables are two independent uniform strings of bits. -/
theorem pr_uncurry_pair (E : (Fin N × Fin m → Bit) → (Fin N × Fin m → Bit) → Prop) :
    ((unif (Fin 2 → Table N m)).pr fun H => E (uncurry (H 0)) (uncurry (H 1))) =
      (unif (Fin N × Fin m → Bit)).ex fun x => (unif (Fin N × Fin m → Bit)).pr (E x) := by
  let flatten := (Equiv.curry (Fin N) (Fin m) Bit).symm
  let strings := (finTwoArrowEquiv _).trans (flatten.prodCongr flatten)
  exact (pr_unif_equiv strings fun p => E p.1 p.2).trans (pr_unif_prod _)

/-- **It suffices to fool distinguishers with one-bit answers.** -/
theorem BitSimulator.Fools.exists_simulator {ε : ℝ} {State : Type} {S : BitSimulator (Fin N × Fin m) State}
    {s : State} (h : S.Fools s q ε) :
    ∃ S' : BackdoorSimulator N m, ∀ D : Distinguisher N m,
      QueriesAtMost S' D (S.budget s) ∧ (ReceivesAtMost D q → advantage S' D ≤ ε) := by
  obtain ⟨S', few, same⟩ := S.exists_coins_in_advance s q
  refine ⟨wordwise S', fun D => ⟨fun d _ RO coins drawn => ?_, fun receives => ?_⟩⟩
  · rw [(run_wordwise S' RO d coins).2]
    exact Nat.cast_le.2 (few _ _ coins drawn)
  -- Fix the coins of the distinguisher, and apply the hypothesis to it and to its negation.
  rw [advantage, realWorld, idealWorld, ← Law.ex_sub]
  refine (D.abs_ex_le _).trans (D.ex_le_const_support fun d hd => ?_)
  have short := atMost_bitwise (receives d hd)
  have accept := h _ short
  have reject := h _ (short.map not)
  simp only [← same _ _ short, ← same _ _ (short.map not), ← pr_uncurry_pair] at accept reject
  have negate (b : Bool) : (!b) = true ↔ ¬b = true := by simp
  simp only [← ex_uncurry, verdict_map, QueryAlg.run_map, run_bitwise, ← (run_wordwise S' _ d _).1, negate, Law.pr_not,
    Law.ex_sub, Law.ex_const] at accept reject
  exact abs_le.2 ⟨by linarith, by linarith⟩

end BackdooredHashes
