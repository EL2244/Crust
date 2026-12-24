import RingLPN.Programs.Approximate

/-!
# From experiments to oracle programs, and back

A reduction is written as an experiment `A p D x`, with parameters `p`, a distinguisher `D` and an input `x`. If the
calculus can follow the experiment, then one polynomial-time oracle program carries it out for every `D`
(`exists_program`). Conversely, the calculus can follow the run of any such program, so that reductions compose.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography OracleProgram

/-- What is computed from a code depends on that code alone. -/
theorem enc_eq_of_ptime {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (h : PTime e f)
    (a b : α) (same : e a = e b) : enc (f a) = enc (f b) :=
  let ⟨_, _, _, runs⟩ := h
  (runs a).unique (same ▸ runs b)

variable {P : Type} [Coded P] {X Q Y : P → Type} [∀ p, Coded (X p)] [∀ p, Coded (Q p)] [∀ p, Coded (Y p)]

/-- Whoever can compute `p` and `x` and run `D` can draw exactly from `A p D x` in polynomial time. -/
def ExactlyImplementable (A : ∀ p, (Q p → Law F2) → X p → Law (Y p)) : Prop :=
  ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃Q' : α → Type⦄ [∀ a, Coded (Q' a)] ⦃O : ∀ a, Q' a → Law F2⦄ ⦃p : α → P⦄
    ⦃D : ∀ a, Q (p a) → Law F2⦄ ⦃x : ∀ a, X (p a)⦄,
    PTime e p → OSample (ext e fun a => Q (p a)) (fun q => D q.1 q.2) (fun q => O q.1) → PTime e x →
      OSample e (fun a => A (p a) (D a) (x a)) O

/-- Whoever can compute `p` and `x` and run `D` can draw from `A p D x` in polynomial time, to any precision. -/
def Implementable (A : ∀ p, (Q p → Law F2) → X p → Law (Y p)) : Prop :=
  ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃Q' : α → Type⦄ [∀ a, Coded (Q' a)] ⦃O : ∀ a, Q' a → Law F2⦄ ⦃p : α → P⦄
    ⦃D : ∀ a, Q (p a) → Law F2⦄ ⦃x : ∀ a, X (p a)⦄,
    PTime e p → OApprox (ext e fun a => Q (p a)) (fun q => D q.1 q.2) (fun q => O q.1) → PTime e x →
      OApprox e (fun a => A (p a) (D a) (x a)) O

variable {A : ∀ p, (Q p → Law F2) → X p → Law (Y p)}

variable (X Q) in
/-- The code of the parameters, the oracle and the input. It does not show the oracle. -/
abbrev inputCode : (Σ a : Σ p, Q p → Law F2, X a.1) → Tree := ext (fun a : Σ p, Q p → Law F2 => enc a.1) fun a => X a.1

/-- A sampler that is not shown the oracle is the same program for all oracles. -/
theorem OSample.exists_program (h : OSample (inputCode X Q) (fun a => A a.1.1 a.1.2 a.2) fun a => a.1.2)
    (hX : Bounded enc X) : ∃ W : ∀ p, OracleProgram (X p) (Q p) (Y p), IsEfficient W ∧ ∀ p D, (W p).run D = A p D := by
  obtain ⟨b, hb, le⟩ := hX.pull (e' := fun a : Σ p, Q p → Law F2 => enc a.1) Sigma.fst .self
  obtain ⟨r, next, out, hr, hnext, hout, eq⟩ := OSample.common (O := fun a : Σ p, Q p → Law F2 => a.2)
    (f := fun a => A a.1 a.2) (short := fun _ _ => True) h ⟨b, hb, fun a x _ => le a x⟩
  let any (p : P) : Σ p, Q p → Law F2 := ⟨p, fun _ => .pure 0⟩
  let arguments (q : Σ p, X p × List F2) : Σ _ : Σ a : Σ p, Q p → Law F2, X a.1, List F2 := ⟨⟨any q.1, q.2.1⟩, q.2.2⟩
  have read : PTree (ext enc fun p => X p × List F2) fun q => ext (inputCode X Q) (fun _ => List F2) (arguments q) :=
    (PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd
  refine ⟨fun p => ⟨r (any p), next (any p), out (any p)⟩, ⟨(hr.pull any .self).polyTime,
    efficient_iff.2 (hnext.pull arguments read), efficient_iff.2 (hout.pull arguments read)⟩, fun p D => funext fun x => ?_⟩
  have same_steps : r (any p) = r ⟨p, D⟩ := enc_injective (enc_eq_of_ptime hr _ _ rfl)
  have same_next : next (any p) x = next ⟨p, D⟩ x :=
    funext fun h => enc_injective (enc_eq_of_ptime hnext ⟨⟨any p, x⟩, h⟩ ⟨⟨⟨p, D⟩, x⟩, h⟩ rfl)
  have same_output : out (any p) x = out ⟨p, D⟩ x :=
    funext fun h => enc_injective (enc_eq_of_ptime hout ⟨⟨any p, x⟩, h⟩ ⟨⟨⟨p, D⟩, x⟩, h⟩ rfl)
  simp only [run_eq_play, same_steps, same_next, same_output]
  exact (eq ⟨p, D⟩ x trivial).symm

theorem ExactlyImplementable.exists_program (h : ExactlyImplementable A) (hX : Bounded enc X) :
    ∃ W : ∀ p, OracleProgram (X p) (Q p) (Y p), IsEfficient W ∧ ∀ p D, (W p).run D = A p D :=
  OSample.exists_program (h (e := inputCode X Q) (O := fun a => a.1.2) (p := fun a => a.1.1) (D := fun a => a.1.2)
    (x := fun a => a.2) PTree.self.fst (.ask .var) .var) hX

theorem Implementable.exists_program (h : Implementable A) (hX : Bounded enc X) {ε : ℝ} (pos : 0 < ε) :
    ∃ W : ∀ p, OracleProgram (X p) (Q p) (Y p), IsEfficient W ∧ ∀ p D x, Close ε ((W p).run D x) (A p D x) := by
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨ρ, hρ, close⟩ := (h (e := inputCode X Q) (O := fun a => a.1.2) (p := fun a => a.1.1) (D := fun a => a.1.2)
    (x := fun a => a.2) PTree.self.fst (OSample.ask .var).oApprox .var).exists_sample (.const k)
  obtain ⟨W, efficient, eq⟩ := OSample.exists_program (A := fun p D x => ρ ⟨⟨p, D⟩, x⟩) hρ hX
  refine ⟨W, efficient, fun p D x => ?_⟩
  rw [eq]
  exact (close ⟨⟨p, D⟩, x⟩).mono (by simpa using small.le)

/-! ## Running a program inside an experiment -/

variable {W : ∀ p, OracleProgram (X p) (Q p) (Y p)}

theorem OracleProgram.IsEfficient.oSample (hW : IsEfficient W) ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃Q' : α → Type⦄
    [∀ a, Coded (Q' a)] ⦃O : ∀ a, Q' a → Law F2⦄ ⦃p : α → P⦄ ⦃D : ∀ a, Q (p a) → Law F2⦄ ⦃x : ∀ a, X (p a)⦄
    (hp : PTime e p) (hD : OSample (ext e fun a => Q (p a)) (fun q => D q.1 q.2) fun q => O q.1) (hx : PTime e x) :
    OSample e (fun a => (W (p a)).run (D a) (x a)) O :=
  ((OSample.play (step := fun a h => answer (D a) ((W (p a)).next (x a) h)) (hW.steps.ptime.pull p hp)
    (hD.answer.pull (fun q : Σ _ : α, List F2 => ⟨q.1, (W (p q.1)).next (x q.1) q.2⟩)
      (ptree_ext.node (hW.next.call hp.weaken (hx.weaken.pair .var))))).map (f := fun a => (W (p a)).output (x a))
    (hW.output.call hp.weaken (hx.weaken.pair .var))).congr fun _ => run_eq_play ..

theorem OracleProgram.IsEfficient.oApprox (hW : IsEfficient W) ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃Q' : α → Type⦄
    [∀ a, Coded (Q' a)] ⦃O : ∀ a, Q' a → Law F2⦄ ⦃p : α → P⦄ ⦃D : ∀ a, Q (p a) → Law F2⦄ ⦃x : ∀ a, X (p a)⦄
    (hp : PTime e p) (hD : OApprox (ext e fun a => Q (p a)) (fun q => D q.1 q.2) fun q => O q.1) (hx : PTime e x) :
    OApprox e (fun a => (W (p a)).run (D a) (x a)) O :=
  ((OApprox.play (step := fun a h => answer (D a) ((W (p a)).next (x a) h)) (hW.steps.ptime.pull p hp)
    (hD.answer.pull (fun q : Σ _ : α, List F2 => ⟨q.1, (W (p q.1)).next (x q.1) q.2⟩)
      (ptree_ext.node (hW.next.call hp.weaken (hx.weaken.pair .var))))).map (f := fun a => (W (p a)).output (x a))
    (hW.output.call hp.weaken (hx.weaken.pair .var))).congr fun _ => run_eq_play ..

/-- An efficient oracle program whose oracle runs in probabilistic polynomial time does so too. -/
theorem OracleProgram.IsEfficient.ppt (hW : IsEfficient W) {α : Type} [Coded α] {p : α → P} {D : ∀ a, Q (p a) → Law F2}
    (hp : PolyTime p) (hD : PPT D) : PPT fun a => (W (p a)).run (D a) :=
  ppt_iff.2 <| OSample.pSample (O := fun _ => Empty.elim) <|
    hW.oSample (p := fun q : Σ a, X (p a) => p q.1) (D := fun q => D q.1) hp.ptime.weaken
      (hD.call PTime.self.weaken.weaken .var).oSample .var

end RingLPN
