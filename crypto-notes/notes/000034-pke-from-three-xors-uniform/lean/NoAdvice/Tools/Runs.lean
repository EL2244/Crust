import NoAdvice.Tools.Masks

/-! # The hint problem, as the two reductions use it

The reductions for the rows and for the quadratic generator never look at labels. They see a branching program on
tables, and four tables for each item. The table that two hidden bits select is an output of the program, and the other
three are uniform. One of the hidden bits cannot be predicted from all this.

The hybrid arguments for circuits fix the hidden bits and the values on all wires, that is, a whole *run*. An algorithm
draws the run, which is why the hint problem has to be hard on average. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

section
variable {X W Car : Type} [Fintype X] [Fintype W]

/-- Every item has the gates Jx. -/
@[reducible] def wiring (Car : Type) {Jx : Type} [Fintype Car] [Fintype Jx] (rank : Jx → ℕ) : Wiring Car :=
  { Gate := Car × Jx, dec := Classical.decEq _, rank γ := rank γ.2, item γ := some γ.1 }

/-- The coefficients of a program, the hidden bits, the values of the wires, and the outputs. -/
abbrev Run (w : Wiring Car) (X W : Type) : Type := w.Coef X W × (W → F2) × (w.Wire W → Table X) × (Car → Table X)

abbrev IsRun {w : Wiring Car} (win : Car → Finset X) (r : Run w X W) : Prop := Wiring.Runs win r.1 r.2.1 r.2.2.1 r.2.2.2

/-- What a reduction sees of a run. -/
abbrev shownOfRun {w : Wiring Car} {win : Car → Finset X} (pair : Car → W × W) (r : Run w X W)
    (idle : ∀ i, F2 × F2 → Bl (win i)) : w.Coef X W × (Car → F2 × F2 → Table X) :=
  (r.1, plantPair pair r.2.1 r.2.2.2 fun i b => idle i b)
end

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X W Car Jx : α → Type}
  [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Car a)]
  [∀ a, Fintype (Car a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)]

/-- A run can be drawn whose hidden bit v₀ is unpredictable from what is shown. -/
def HardRuns (e : α → Unif.Tree) (w : ∀ a, Wiring (Car a)) [∀ a, Coded (w a).Gate] (win : ∀ a, Car a → Finset (X a))
    (pair : ∀ a, Car a → W a × W a) (v₀ : ∀ a, W a) : Prop :=
  ∃ (Ξ : α → Type) (_ : ∀ a, Coded (Ξ a)) (_ : ∀ a, Finite (Ξ a)) (_ : ∀ a, Nonempty (Ξ a))
    (run : ∀ a, Ξ a → Run (w a) (X a) (W a)), Coins e Ξ ∧ PTime (ext e Ξ) (fun p => run p.1 p.2) ∧
    (∀ a ξ, IsRun (win a) (run a ξ)) ∧
    Unpredictable e (fun a (p : Ξ a × ∀ i, F2 × F2 → Bl (win a i)) => shownOfRun (pair a) (run a p.1) p.2)
      fun a p => (run a p.1).2.1 (v₀ a)

/-- Suppose that, for every run, a reduction that guesses the hidden bit imitates `D 0` if its guess is right and `D 1`
if it is wrong. Then `D 0` and `D 1` look alike. -/
theorem HardRuns.secure {w : ∀ a, Wiring (Car a)} [∀ a, Coded (w a).Gate] {win : ∀ a, Car a → Finset (X a)}
    {pair : ∀ a, Car a → W a × W a} {v₀ : ∀ a, W a} (h : HardRuns e w win pair v₀) {Θ γ : α → Type} [∀ a, Coded (Θ a)]
    [∀ a, Finite (Θ a)] [∀ a, Nonempty (Θ a)] [∀ a, Coded (γ a)]
    (out : ∀ a, Θ a → (w a).Coef (X a) (W a) × (Car a → F2 × F2 → Table (X a)) → F2 → γ a) (D : ∀ a, F2 → Law (γ a))
    (hΘ : Coins e Θ)
    (time : PTime (ext (ext e Θ) fun θ => ((w θ.1).Coef (X θ.1) (W θ.1) × (Car θ.1 → F2 × F2 → Table (X θ.1))) × F2)
      fun q => out q.1.1 q.1.2 q.2.1 q.2.2)
    (imitates : ∀ t, Secure (sub (ext e fun a => Run (w a) (X a) (W a)) fun r => IsRun (win r.1) r.2)
      (fun r => law fun p : (∀ i, F2 × F2 → Bl (win r.1.1 i)) × Θ r.1.1 =>
        out r.1.1 p.2 (shownOfRun (pair r.1.1) r.1.2 p.1) (r.1.2.2.1 (v₀ r.1.1) + t)) fun r => D r.1.1 t) :
    Secure e (fun a => D a 0) fun a => D a 1 := by
  obtain ⟨Ξ, _, _, _, run, hΞ, hrun, runs, hard⟩ := h
  refine hard.secure out (fun t => Secure.congr (Secure.bind (ν := fun a _ => D a t)
    (μ := fun a ξ => law fun p : (∀ i, F2 × F2 → Bl (win a i)) × Θ a =>
      out a p.2 (shownOfRun (pair a) (run a ξ) p.1) ((run a ξ).2.1 (v₀ a) + t))
    ((imitates t).pull (fun p : Σ a, Ξ a => ⟨⟨p.1, run p.1 p.2⟩, runs ..⟩) (ptree_ext.node hrun)) hΞ) (fun a => ?_)
    fun _ => (Law.bind_const ..).symm) hΘ time
  exact (law_equiv ((Equiv.prodAssoc ..).symm.trans (Equiv.prodComm ..)) _).symm.trans (law_prod _)

/-- There are hard runs for all computed families of at most `cap` items. -/
def HasRuns (e : α → Unif.Tree) (X W Jx : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (W a)]
    [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] (cap : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ {Car : α' → Type} [∀ a, Coded (Car a)] [∀ a, Fintype (Car a)] (win : ∀ a, Car a → Finset (X (φ a)))
      (pair : ∀ a, Car a → W (φ a) × W (φ a)), PTime e' win → PTime e' pair → (∀ a, Fintype.card (Car a) ≤ cap (φ a)) →
    ∃ (rank : ∀ a, Jx (φ a) → ℕ) (v₀ : ∀ a, W (φ a)), PTime e' rank ∧ PTime e' v₀ ∧
      HardRuns e' (fun a => wiring (Car a) (rank a)) win pair v₀

theorem HasRuns.pull {cap : α → ℕ} (h : HasRuns e X W Jx cap) {φ : α' → α} (hφ : Extends e' e φ) :
    HasRuns e' (fun a => X (φ a)) (fun a => W (φ a)) (fun a => Jx (φ a)) fun a => cap (φ a) :=
  fun _ _ _ _ hψ => h (hψ.trans hφ)

/-! ## Affine forms are computed -/
section Forms
omit [HasInput α]

@[ptime] theorem ptime_formUnit {u : ∀ a, Option (W a)} (hZ : Unif.Listed e fun a => X a → F2) (hW : Unif.Listed e W)
    (hu : PTime e u) : PTime e fun a => (Form.unit (u a) : Form (X a) (W a)) := by
  unfold Form.unit
  ptime

/-- The form that indicates whether the two bits q have the values b. -/
def pairForm {X W : Type} [Fintype W] (G : Type) (q : W × W) (b : F2 × F2) : Form X (W × W ⊕ G) :=
  Form.lift .inl (Form.ind q b)

@[ptime] theorem ptime_pairForm {q : ∀ a, W a × W a} {b : α → F2 × F2} (hZ : Unif.Listed e fun a => X a → F2)
    (hW : Unif.Listed e W) (hG : Unif.Listed e Jx) (hq : PTime e q) (hb : PTime e b) :
    PTime e fun a => (pairForm (Jx a) (q a) (b a) : Form (X a) _) := by
  have ind : PTime e fun a => (Form.ind (q a) (b a) : Form (X a) _) := by
    unfold Form.ind
    ptime
  show PTime e fun a => ∑ u, (Form.ind (q a) (b a) : Form (X a) _) u •
    (Form.unit (u.map .inl) : Form (X a) (W a × W a ⊕ Jx a))
  ptime

end Forms
end NoAdvice
