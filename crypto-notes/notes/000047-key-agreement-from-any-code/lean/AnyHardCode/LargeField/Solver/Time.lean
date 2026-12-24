import AnyHardCode.Codes.Time
import AnyHardCode.LargeField.Solver.Colors
import AnyHardCode.LargeField.Solver.Tables

/-! # A step of the solver takes polynomial time

The counters are binary, so the time of a step depends on the number of steps only through its logarithm. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {S I O : α → Type} [∀ a, Coded (S a)] [∀ a, Coded (I a)] [∀ a, Coded (O a)]
  {m k : α → ℕ}

/-! ## Phases and guesses -/

variable [∀ a, Fintype (I a)]

theorem Poll.State.bounded (hS : Bounded e S) (hI : Listed e I) (hm : BTime e m) :
    Bounded e fun a => Poll.State (S a) (I a) (m a) :=
  hS.prod ((Counter.bounded hm).prod (.pi hI ((Counter.bounded hm).pull _ ptree_ext)))

theorem Poll.State.recognized (hS : Recognized e S) (hI : Listed e I) (hm : BTime e m) :
    Recognized e fun a => Poll.State (S a) (I a) (m a) :=
  hS.prod ((Counter.recognized hm).prod (.pi hI ((Counter.recognized hm).pull _ ptree_ext)))

@[ptime] theorem Poll.State.ptime_of {s : ∀ a, S a} {count : ∀ a, I a → ℕ} (hI : Listed e I) (hm : BTime e m)
    (hs : PTime e s) (hk : BTime e k) (hcount : BTime (ext e I) fun p => count p.1 p.2) :
    PTime e fun a => Poll.State.of (m a) (s a) (k a) (count a) :=
  hs.pair ((Counter.ptime_of hm hk).pair (.lam hI (Counter.ptime_of hm.weaken hcount)))

theorem Poll.papprox_step [∀ a, Nonempty (I a)] [∀ a, DecidableEq (I a)] {P : ∀ a, Poll (S a) (I a)} (hI : Listed e I)
    (hm : BTime e m) (hprobe : PApprox (ext e fun a => S a × I a) fun p => (P p.1).probe p.2.1 p.2.2)
    (hupdate : PTime (ext e fun a => S a × (I a → Binary ℕ)) fun p => (P p.1).update p.2.1 p.2.2) :
    PApprox (ext e fun a => Poll.State (S a) (I a) (m a)) fun p => ((P p.1).machine (m p.1)).step p.2 := by
  have index : PUniform e I := .of_listed hI
  have hsettle : PTime (ext e fun a => Poll.State (S a) (I a) (m a)) fun p => (P p.1).settle (m p.1) p.2 := by
    unfold Poll.settle
    exact .ite (.eqBinary (by ptime) hm.weaken) (by ptime) .var
  refine .bind (.unif (index.pull _ ptree_ext)) (.map (by ptime) (.pair (.lam (.const F2) ?_) (PTime.fst .var)))
  exact PTime.substAlong (f := fun a => (P a).settle (m a)) hsettle _
    (((ptree_ext.pull _ ptree_ext).pull _ ptree_ext).pull _ ptree_ext) (by ptime)

theorem Machine.papprox_withGuesses {M : ∀ a, Machine (S a)} {first : ∀ a, O a} {guess : ∀ a, Law (O a)}
    {good : ∀ a, O a → Prop} (hstep : PApprox (ext e S) fun p => (M p.1).step p.2) (hguess : PApprox e guess)
    (hgood : PDec (ext e O) fun p => good p.1 p.2) :
    PApprox (ext e fun a => S a × O a) fun p => ((M p.1).withGuesses (first p.1) (guess p.1) (good p.1)).step p.2 := by
  simp only [Machine.withGuesses]
  ptime

/-! ## Colors and graphs -/

@[ptime] theorem ptime_cutsAbove {c : ∀ a, I a → ℕ} {w : ∀ a, I a} (hI : Listed e I)
    (hc : BTime (ext e I) fun p => c p.1 p.2) (hk : BTime e k) (hw : PTime e w) :
    PTime e fun a => cutsAbove (c a) (k a) (w a) :=
  .finsetFilter (.univ hI) <| .and
    (.all (hI.pull _ ptree_ext) (.or (.leBinary (by ptime) (by ptime)) (.ltBinary (by ptime) (by ptime))))
    (.leBinary (by ptime) hc)

open Classical in
@[ptime] theorem ptime_renumber {color : ∀ a, I a → O a} (hcolor : PTime e color) :
    PTime e fun a => renumber (color a) :=
  .lam hcolor.listed (PTime.idxOf hcolor.unlam ((PTime.allOf hcolor.listed).map hcolor.unlam).weaken)

@[ptime] theorem ptime_pairGraph {name : ∀ a, Fin (m a) ≃ Vertex (I a)} {color : ∀ a, I a × I a → ℕ}
    (hname : PTime e name) (hcolor : PTime e color) : PTime e fun a => pairGraph (name a) (color a) := by
  have := PTime.of_listed_fin (PTime.equivCoe hname).listed
  have adjacent {Ω} (u w : Vertex Ω) : Adjacent u w ↔ Sum.elim
      (fun α => Sum.elim (fun _ => False) (fun w => α = cond w.2 w.1.2 w.1.1) w)
      (fun u => Sum.elim (fun α => α = cond u.2 u.1.2 u.1.1) (fun w => u.1 = w.1 ∧ u.2 ≠ w.2) w) u := by
    cases u <;> cases w <;> rfl
  have colored {Ω} (color : Ω × Ω → ℕ) (u) :
      vertexColor color u = Sum.elim (fun _ => 0) (fun w => cond w.2 (color w.1 + 2) 1) u := by cases u <;> rfl
  apply ColoredGraph.ptime_of_parts <;> simp only [pairGraph, adjacent, colored] <;> ptime

@[ptime] theorem ptime_onPoints {name : ∀ a, Fin (m a) ≃ Vertex (I a)} {π : ∀ a, Equiv.Perm (Fin (m a))}
    (hI : Listed e I) (hname : PTime e name) (hπ : PTime e π) : PTime e fun a => onPoints (name a) (π a) := by
  unfold onPoints
  ptime

variable {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)] {n : α → ℕ}

@[ptime] theorem ptime_matrixOf {π : ∀ a, Point (F a) (n a) → Point (F a) (n a)} (hF : PRing e F) (hn : PTime e n)
    (hπ : PTime e π) : PTime e fun a => matrixOf (π a) := by
  have := hF.add
  unfold matrixOf
  ptime

@[ptime] theorem ptime_ratio {γ : ∀ a, Pair (F a) (n a)} (hF : PRing e F) (hγ : PTime e γ) :
    PTime e fun a => ratio (γ a) := by
  unfold ratio
  ptime

variable [∀ a, DecidableEq (F a)]

@[ptime] theorem ptime_inside {color : ∀ a, Pair (F a) (n a) → ℕ} (hcolor : PTime e color) :
    PTime e fun a => inside (color a) :=
  .finsetFilter (.univ (hcolor.listed.prod hcolor.listed)) (by ptime)

@[ptime] theorem Coloring.ptime_side {c : ∀ a, Coloring (F a) (n a)} {b : α → Bool} (hF : PRing e F) (hn : PTime e n)
    (hc : PTime e c) (hb : PTime e b) : PTime e fun a => (c a).side (b a) := by
  unfold Coloring.side
  ptime

@[ptime] theorem btime_phaseLength (hF : PRing e F) (hn : PTime e n) (hm : BTime e m) :
    BTime e fun a => phaseLength (F a) (n a) (m a) :=
  hm.divNat (PTime.btime (by ptime))

@[ptime] theorem btime_deviation (hF : PRing e F) (hn : PTime e n) (hI : Listed e I) (hm : BTime e m) :
    BTime e fun a => deviation (F a) (n a) (I a) (m a) :=
  (BTime.mulNat (PTime.btime (by ptime)) hm).sqrt.addNat (.const 1)

end AnyHardCode.LargeField
