import SumOfPermutations.Constructions.Translations
import SumOfPermutations.Matchings

/-! # A distinguisher for a construction, together with the translation, is a distinguisher for matchings -/

noncomputable section
namespace SumOfPermutations
open Cryptography

namespace Proc
variable {X X' Y α β : Type} (f : X → X') (p : Proc X Y α)

theorem rename_bind (g : α → Proc X Y β) : (p >>= g).rename f = p.rename f >>= fun a => (g a).rename f := by
  induction p <;> simp [rename, *]

theorem run_rename (F : X' → Y) : (p.rename f).run F = p.run (F ∘ f) := by induction p <;> simp [rename, run, *]

theorem meanTicks_rename (F : X' → Y) : (p.rename f).meanTicks F = p.meanTicks (F ∘ f) := by
  induction p <;> simp [rename, meanTicks, *]

end Proc

namespace Translation
variable {Γ : Graph} {K X Q R α β : Type} (T : Translation Γ K X Q R)

theorem isFast {n : ℝ} (hn : Nat.log 2 (Fintype.card Γ.X) ≤ n) : T.simulator.IsFast n 18 := by
  have same {a b savings income : ℝ} (h : (SumOfPermutations.simulator Γ K).LivesOn a b savings income) :
      T.simulator.LivesOn a b savings income := by
    obtain ⟨credit, nonneg, start, step⟩ := h
    exact ⟨credit, nonneg, start, fun m q => ((step m (T.ask q)).rename T.input).bind fun _ _ le => by simpa using le⟩
  exact (simulator_isFast Γ K hn).imp same same

/-- The primitive that the matchings `π` define. -/
def primitive (π : K → Matching Γ) (q : Q) : R := T.read q ((π (T.ask q).1).answer (T.ask q).2)

/-- Random matchings define the primitive of `C`, and their colors are the function of `C`. -/
structure Presents [Finite K] (C : Construction X Γ.Y Q R) : Prop where
  bijective : Function.Bijective T.input
  primitive : C.primitive = law T.primitive
  function : ∀ π i, C.function (T.primitive π) (T.input i) = Γ.value ((π i.1).color i.2)

/-- An algorithm together with the translation. Here `back` is the inverse of `T.input`. -/
def pull (back : X → K × Γ.X) : QueryAlg (X ⊕ Q) (Γ.Y ⊕ R) α → QueryAlg ((K × Γ.X) ⊕ (K × Ask Γ)) (Answer Γ) α
  | .ret a => .ret a
  | .ask (.inl x) next => .ask (.inl (back x)) fun r => pull back (next (.inl (r.elim id (Γ.value ·.color))))
  | .ask (.inr q) next => .ask (.inr (T.ask q)) fun r => pull back (next (r.map id (T.read q)))

variable {back : X → K × Γ.X} {A : QueryAlg (X ⊕ Q) (Γ.Y ⊕ R) α} {q : ℕ}

theorem atMost_pull (h : A.AtMost q) : (T.pull back A).AtMost q := by
  induction A generalizing q with
  | ret a => simp [pull]
  | ask c next ih =>
    obtain _ | q := q
    · exact h.elim
    · cases c <;> exact fun r => ih _ (h _)

theorem pull_bind (f : α → QueryAlg (X ⊕ Q) (Γ.Y ⊕ R) β) :
    T.pull back (A.bind f) = (T.pull back A).bind fun a => T.pull back (f a) := by
  induction A with
  | ret a => rfl
  | ask c next ih => cases c <;> simp only [QueryAlg.bind, pull, ih]

theorem interact_pull (inverse : ∀ x, T.input (back x) = x) (D : QueryAlg (X ⊕ Q) (Γ.Y ⊕ R) Bool) (m : Sim.Memory Γ K) :
    T.simulator.interact D m = ((SumOfPermutations.simulator Γ K).interact (T.pull back D) m).rename T.input := by
  induction D generalizing m with
  | ret b => rfl
  | ask c next ih =>
    obtain x | a := c <;> simp only [pull, Procedure.interact, Proc.rename_bind, ih]
    · simp [Proc.query, Proc.rename, inverse]
    · exact bind_assoc _ _ _

variable {T} [Finite K] [Finite X]

theorem ex_comp_input (h : Function.Bijective T.input) (f : (K × Γ.X → Γ.Y) → ℝ) :
    ((randomOracle X Γ.Y).ex fun F => f (F ∘ T.input)) = (randomOracle _ _).ex f :=
  ex_unif_equiv ((Equiv.ofBijective _ h).symm.arrowCongr (.refl _)) f

theorem Presents.simulates {C : Construction X Γ.Y Q R} (hT : T.Presents C) {ε : ℝ}
    (h : (SumOfPermutations.simulator Γ K).Simulates (matchings Γ K) q ε) : T.simulator.Simulates C q ε := fun D hD => by
  choose back inverse using hT.bijective.2
  have real (π : K → Matching Γ) (P : K × Ask Γ → Entry Γ) (hP : P = fun q => (π q.1).answer q.2) :
      D.run (Sum.map (C.function (T.primitive π)) (T.primitive π)) =
        (T.pull back D).run (Sum.map ((matchings Γ K).function P) P) := by
    clear hD
    subst hP
    induction D with
    | ret b => rfl
    | ask c next ih =>
      obtain x | a := c
      · have := hT.function π (back x)
        rw [inverse] at this
        simp [pull, ih, this, matchings, Matching.answer_forward_eq]
      · exact ih _
  simp only [hT.primitive, pr_law, real _ _ rfl, T.interact_pull inverse, Proc.run_rename]
  exact (congrArg (|_ - ·|) (ex_comp_input hT.bijective _)).trans_le (h _ (T.atMost_pull hD))

theorem isPrompt (bijective : Function.Bijective T.input) {c : ℝ} (h : (SumOfPermutations.simulator Γ K).IsPrompt q c) :
    T.simulator.IsPrompt q c := fun A hA => by
  choose back inverse using bijective.2
  have ticks (D) : (randomOracle X Γ.Y).ex (T.simulator.interact D T.simulator.start).meanTicks =
      (randomOracle _ _).ex ((SumOfPermutations.simulator Γ K).interact (T.pull back D) T.simulator.start).meanTicks := by
    simp only [T.interact_pull inverse, Proc.meanTicks_rename]
    exact ex_comp_input bijective fun F => Proc.meanTicks F _
  have := h ((T.pull back A).bind fun a => .ret (T.ask a)) ((T.atMost_pull hA).bind (n := 0) fun _ => QueryAlg.atMost_ret _)
  rw [QueryAlg.bind_assoc, QueryAlg.bind_assoc] at this
  rw [ticks, ticks, pull_bind, pull_bind]
  exact this

end Translation
end SumOfPermutations
