import RangeAvoidance.Oracles.Machines
import RangeAvoidance.Oracles.Threshold

/-!
# Verifiers as circuits (Definition 6.1 and Lemma 6.4(b))

The paper's machines all use one promise problem, whose instances are circuits. The statements let a machine use any
problem of `prMA`. This comes to the same, because the circuit problem is complete.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- If Arthur can run the verifier `V` with the oracle `A`, then the problem that `V` defines reduces to one of `prMA ^ A`. -/
theorem exists_reducesTo_of_decides {X : Type} [Coded X] {P : PromiseProblem X} {A : Lang} {n m : X → ℕ}
    (V : ∀ x, Str (n x) → Str (m x) → Prop)
    (hV : Decides (ext enc fun x => Str (n x) × Str (m x)) (.to A) fun p _ => V p.1 p.2.1 p.2.2) (hn : PTime enc n)
    (hm : PTime enc m) (yes : ∀ x ∈ P.yes, ∃ τ, 2 / 3 ≤ (unif (Str (m x))).pr (V x τ))
    (no : ∀ x ∈ P.no, ∀ τ, (unif (Str (m x))).pr (V x τ) ≤ 1 / 3) : ∃ Q ∈ prMAWith A, P.ReducesTo Q := by
  obtain ⟨Q, hQ, right⟩ := exists_problem (Decides.askable (V := fun x _ => V x) hV hn hm)
  refine ⟨Q, hQ, reducesTo_of_rightAbout encode PTime.self.encode.polyTime fun O hO x => ?_⟩
  have may : if O (encode x) then _ else _ := right O hO x
  revert may
  cases O (encode x)
  · exact fun may => ⟨fun hx => let ⟨τ, h⟩ := yes x hx; ((may τ).not_ge h).elim, fun _ => rfl⟩
  · exact fun ⟨τ, h⟩ => ⟨fun _ => rfl, fun hx => (h.not_ge (no x hx τ)).elim⟩

/-- A circuit whose inputs are divided into a witness and coins. -/
abbrev Verifier : Type := Σ n m, Netlist (Fin n ⊕ Fin m) Unit

instance {ι κ : Type} : Inhabited (Netlist ι κ) := ⟨0, nofun, nofun, nofun, fun _ => .inr (.inl 0)⟩

instance : Nonempty Verifier := ⟨⟨0, 0, default⟩⟩

/-- The probability that the circuit accepts the witness `τ`. -/
def Verifier.accept (V : Verifier) (τ : Str V.1) : ℝ := (unif (Str V.2.1)).pr fun r => V.2.2.run (Sum.elim τ r) () = 1

/-- The promise problem `𝒬` of Definition 6.1. -/
def circuitProblem : PromiseProblem Verifier where
  yes := {V | ∃ τ, 2 / 3 ≤ V.accept τ}
  no := {V | ∀ τ, V.accept τ ≤ 1 / 3}
  disjoint := fun _ ⟨τ, _⟩ no => by linarith [no τ]

/-- A verifier can be run in polynomial time. -/
theorem Verifier.pdec_accepts {α : Type} {e : α → Tree} {V : α → Verifier} {τ : ∀ a, Str (V a).1} {r : ∀ a, Str (V a).2.1}
    (hV : PTime e V) (hτ : PTime e τ) (hr : PTime e r) : PDec e fun a => (V a).2.2.run (Sum.elim (τ a) (r a)) () = 1 := by
  ptime

/-- Every problem with Merlin–Arthur proofs reduces to the circuit problem. -/
theorem reducesTo_circuitProblem {X : Type} [Coded X] {Q : PromiseProblem X} (h : Q.InMA) : Q.ReducesTo circuitProblem := by
  classical
  obtain ⟨V, c, hV, yes, no⟩ := h
  obtain ⟨C, hC, run⟩ := PTime.exists_netlist (e := (enc : X → Tree))
    (ι := fun x => Fin (poly c (codeLength x) + 1) ⊕ Fin (poly c (codeLength x))) (κ := fun _ => Unit)
    (f := fun x z _ => F2.ofBool (decide ((x, unpad fun i => z (.inl i), toBits fun i => z (.inr i)) ∈ V)))
    (.lam (.const _) (PTime.decide (hV.call (by ptime))).f2OfBool)
  have same (x τ) : Verifier.accept ⟨_, _, C x⟩ τ = coinProb (poly c (codeLength x)) fun r => (x, unpad τ, r) ∈ V := by
    rw [coinProb_eq_pr_toBits]
    refine Law.pr_congr _ fun r => ?_
    change (C x).run _ () = 1 ↔ _
    rw [run]
    exact F2.ofBool_eq_one.trans decide_eq_true_iff
  refine ⟨fun x => ⟨_, _, C x⟩, PTime.polyTime (by ptime), fun x hx => ?_, fun x hx τ => (same x τ).trans_le (no x hx _)⟩
  obtain ⟨w, short, accepted⟩ := yes x hx
  exact ⟨pad _ w, by rwa [same, unpad_pad (Nat.lt_succ_of_le short)]⟩

/-- The circuit problem has Merlin–Arthur proofs. -/
theorem circuitProblem_inMA : circuitProblem.InMA := by
  have self : PTime enc fun V : Verifier => V := .self
  obtain ⟨c, room⟩ : ∃ c, ∀ V : Verifier, V.1 + V.2.1 ≤ poly c (codeLength V) :=
    (self.sigmaFst.addNat self.sigmaSnd.sigmaFst).pbound.le_poly_size
  let S : Set (Verifier × List Bool × List Bool) :=
    {p | p.1.2.2.run (Sum.elim (ofBits p.1.1 p.2.1) (ofBits p.1.2.1 p.2.2)) () = 1}
  have input : PTime enc fun p : Verifier × List Bool × List Bool => p := .self
  have hS : PDec enc (· ∈ S) := Verifier.pdec_accepts input.fst (ptime_ofBits input.fst.sigmaFst input.snd.fst)
    (ptime_ofBits input.fst.sigmaSnd.sigmaFst input.snd.snd)
  have same (V : Verifier) (w) : (coinProb (poly c (codeLength V)) fun r => (V, w, r) ∈ S) = V.accept (ofBits V.1 w) :=
    coinProb_ofBits ((Nat.le_add_left _ _).trans (room V)) fun r => V.2.2.run (Sum.elim (ofBits V.1 w) r) () = 1
  refine ⟨S, c, hS.polyDecidable, ?_⟩
  simp only [same]
  exact ⟨fun V ⟨τ, accepted⟩ => ⟨toBits τ, (length_toBits τ).trans_le ((Nat.le_add_right _ _).trans (room V)),
    by rwa [ofBits_toBits]⟩, fun V no _ => no _⟩

/-- With its instances written as strings, the circuit problem is part of a problem of `prMA`. -/
theorem circuitProblem_reduces : ∃ Q ∈ prMA, circuitProblem.ReducesTo Q := by
  have self : PTime enc fun V : Verifier => V := .self
  rw [← prMAWith_empty]
  exact exists_reducesTo_of_decides (fun (V : Verifier) τ r => V.2.2.run (Sum.elim τ r) () = 1) (.of_pdec (by ptime))
    self.sigmaFst self.sigmaSnd.sigmaFst (fun _ yes => yes) fun _ no => no

variable {X Y Q Q' : Type}

/-- The algorithm `M`, with its questions translated by `g`. -/
def translated (M : OracleAlgorithm X Q Bool Y) (g : Q → Q') : OracleAlgorithm X Q' Bool Y :=
  ⟨M.rounds, fun x l => g (M.query x l), M.output⟩

variable {M : OracleAlgorithm X Q Bool Y} {g : Q → Q'}

theorem answers_translated (O : Q' → Bool) (x : X) (n : ℕ) :
    (translated M g).answers O x n = M.answers (fun q => O (g q)) x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OracleAlgorithm.answers, ih]; rfl

theorem run_translated (O : Q' → Bool) : (translated M g).run O = M.run fun q => O (g q) :=
  funext fun x => congrArg (M.output x) (answers_translated O x _)

variable [Coded X] [Coded Y] [Coded Q] [Coded Q']

theorem isPolyTime_translated (hM : M.IsPolyTime) (hg : PolyTime g) : (translated M g).IsPolyTime :=
  isPolyTime_of_ptime hM.rounds.ptime (hg.call (ptime_query (M := M) hM)) (ptime_output (M := M) hM)

/-- What can be done with loose access to a problem can be done with loose access to any problem that it reduces to. -/
theorem loose_of_reducesTo {P : PromiseProblem Q} {P' : PromiseProblem Q'} (reduces : P.ReducesTo P') (Good : (X → Y) → Prop) :
    (∃ M : OracleAlgorithm X Q Bool Y, M.IsPolyTime ∧ ∀ O, P.SolvedBy O → Good (M.run O)) →
      ∃ M : OracleAlgorithm X Q' Bool Y, M.IsPolyTime ∧ ∀ O, P'.SolvedBy O → Good (M.run O) := by
  rintro ⟨M, hM, good⟩
  obtain ⟨g, hg, yes, no⟩ := reduces
  refine ⟨translated M g, isPolyTime_translated hM hg, fun O hO => ?_⟩
  rw [run_translated]
  exact good _ ⟨fun x hx => hO.1 _ (yes x hx), fun x hx => hO.2 _ (no x hx)⟩

/-- **Lemma 6.4(b) for smart access.** A machine that is smart for a problem `P` may as well ask about any problem that `P`
reduces to. -/
theorem mem_ESmart_of_reducesTo {L : Lang} {C : Set Problem} {advice : ℕ → ℕ} {P : PromiseProblem X}
    (reduces : ∃ Q ∈ C, P.ReducesTo Q)
    {M : OracleAlgorithm (List Bool × List Bool × ℕ) X Bool Bool} (hM : M.IsPolyTime)
    (smart : ∀ m, ∃ u : List Bool, u.length = advice m ∧ ∀ O, P.SolvedBy O → ∀ x : List Bool, x.length = m →
      M.run O (x, u, 2 ^ m) = L.boolIndicator x ∧
      ∀ k < M.rounds (x, u, 2 ^ m), M.query (x, u, 2 ^ m) (M.answers O (x, u, 2 ^ m) k) ∈ P.yes ∪ P.no) :
    L ∈ ESmart C advice := by
  obtain ⟨Q, hQ, g, hg, yes, no⟩ := reduces
  refine ⟨Q, hQ, translated M g, isPolyTime_translated hM hg,
    fun m => (smart m).imp fun u ⟨length, right⟩ => ⟨length, fun O hO x hx => ?_⟩⟩
  obtain ⟨output, promise⟩ := right (fun q => O (g q)) ⟨fun q hq => hO.1 _ (yes q hq), fun q hq => hO.2 _ (no q hq)⟩ x hx
  simp only [run_translated, answers_translated]
  exact ⟨output, fun k lt => Or.imp (yes _) (no _) (promise k lt)⟩

theorem loose_iff_circuits (Good : (X → Y) → Prop) :
    (∃ P ∈ prMA, ∃ M : OracleAlgorithm X (List Bool) Bool Y, M.IsPolyTime ∧ ∀ O, P.SolvedBy O → Good (M.run O)) ↔
      ∃ M : OracleAlgorithm X Verifier Bool Y, M.IsPolyTime ∧ ∀ O, circuitProblem.SolvedBy O → Good (M.run O) :=
  ⟨fun ⟨_, hP, h⟩ => loose_of_reducesTo (reducesTo_circuitProblem hP) Good h,
    fun h => circuitProblem_reduces.imp fun _ ⟨hP, reduces⟩ => ⟨hP, loose_of_reducesTo reduces Good h⟩⟩

/-- **`FP ^ prMA` is the class of Definition 6.3:** polynomial time with loose access to the circuit problem. -/
theorem inFP_iff_circuits {f : X → Y} : InFP prMA f ↔
    ∃ M : OracleAlgorithm X Verifier Bool Y, M.IsPolyTime ∧ ∀ O, circuitProblem.SolvedBy O → M.run O = f :=
  loose_iff_circuits (· = f)

/-- So is `E ^ prMA`. -/
theorem mem_ELoose_iff_circuits {L : Lang} : L ∈ ELoose prMA ↔ ∃ M : OracleAlgorithm (List Bool × ℕ) Verifier Bool Bool,
    M.IsPolyTime ∧ ∀ O, circuitProblem.SolvedBy O → ∀ x, M.run O (x, 2 ^ x.length) = L.boolIndicator x :=
  loose_iff_circuits fun f : List Bool × ℕ → Bool => ∀ x, f (x, 2 ^ x.length) = L.boolIndicator x

end RangeAvoidance
