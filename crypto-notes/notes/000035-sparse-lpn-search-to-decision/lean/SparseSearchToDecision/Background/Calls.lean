import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime
import Shared.Cryptography.Sampling
import SparseSearchToDecision.QuantitativeDefinitions

/-!
# Building a randomized oracle algorithm from its parts

An algorithm is most easily written and analyzed as an experiment `F a D x`, which is the law of the output for the
parameters `a`, the oracle `D` and the input `x`. This file shows that such an experiment is a `Reduction`, by following
its shape. The rules extend the shared calculus of polynomial time, in which `e a` is the code of the parameters and
`ext e X` adds a variable of type `X` to it.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {Q X X' Y Y' I : α → Type} [∀ a, Coded (Q a)]
  [∀ a, Coded (X a)] [∀ a, Coded (X' a)] [∀ a, Coded (Y a)] [∀ a, Coded (Y' a)] [∀ a, Coded (I a)]

/-- Fair coins give a uniform number below a power of two. -/
theorem psample_unif_two_pow {j : α → ℕ} (hj : PTime e j) (small : PBound e fun a => 2 ^ j a) :
    PSample e fun a => unif (Fin (2 ^ j a)) := by
  obtain ⟨number, computed⟩ := (Listed.cube hj small).exists_equiv (.fin (.powNat (.const 2) hj small))
    fun a => by simp [Nat.card_eq_fintype_card]
  exact (PSample.law (f := fun a => number a) (.cube hj) computed.unlam).congr
    fun a => (law_bijective (number a).bijective).symm

/-! ## One call -/

/-- In polynomial time, `F` draws a question together with a rule that turns the answer into its output. -/
def OneCall (e : α → Tree) {Q X : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (X a)]
    (F : ∀ a, (Q a → Law F2) → X a → Law F2) : Prop :=
  ∃ plan : ∀ a, X a → Law (Q a × (F2 → F2)), (PSample (ext e X) fun p => plan p.1 p.2) ∧
    ∀ a D x, F a D x = (plan a x).bind fun p => (D p.1).map p.2

namespace OneCall
variable {F : ∀ a, (Q a → Law F2) → X a → Law F2}

/-- A change of the parameters. -/
theorem pull (h : OneCall e F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : OneCall e' fun a => F (φ a) := by
  obtain ⟨plan, drawn, runs⟩ := h
  exact ⟨fun a => plan (φ a), drawn.pull (fun p : Σ a, X (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map X), fun a => runs (φ a)⟩

/-- Asking the oracle, if the question passes a test. -/
theorem ask {passes : ∀ a, Q a → Prop} [∀ a q, Decidable (passes a q)]
    (h : PDec (ext e Q) fun p => passes p.1 p.2) :
    OneCall e fun a (D : Q a → Law F2) q => if passes a q then D q else .pure 0 :=
  ⟨fun a q => .pure (q, fun y => if passes a q then y else 0), by ptime,
    fun a D q => by by_cases h : passes a q <;> simp [h]⟩

/-- Preparing the input. -/
theorem comp (h : OneCall e F) {f : ∀ a, X' a → X a} (hf : PTime (ext e X') fun p => f p.1 p.2) :
    OneCall e fun a D x => F a D (f a x) := by
  obtain ⟨plan, drawn, runs⟩ := h
  exact ⟨fun a x => plan a (f a x), drawn.pull (fun p : Σ a, X' a => ⟨p.1, f p.1 p.2⟩) (ptree_ext.node hf),
    fun a D x => runs a D (f a x)⟩

/-- Adding a bit to the output. -/
theorem add (h : OneCall e F) {c : ∀ a, X a → F2} (hc : PTime (ext e X) fun p => c p.1 p.2) :
    OneCall e fun a D x => (F a D x).map (· + c a x) := by
  obtain ⟨plan, drawn, runs⟩ := h
  exact ⟨fun a x => (plan a x).map fun p => (p.1, fun y => p.2 y + c a x), by ptime,
    fun a D x => congrArg (·.map (· + c a x)) (runs a D x)⟩

/-- Tossing coins first. -/
theorem coins {μ : ∀ a, Law (X' a)} {F : ∀ a, (Q a → Law F2) → X a → X' a → Law F2} (hμ : PSample e μ)
    (h : OneCall e fun a D (p : X a × X' a) => F a D p.1 p.2) :
    OneCall e fun a D x => (μ a).bind fun r => F a D x r := by
  obtain ⟨plan, drawn, runs⟩ := h
  exact ⟨fun a x => (μ a).bind fun r => plan a (x, r), by ptime,
    fun a D x => (μ a).bind_congr fun r => runs a D (x, r)⟩

end OneCall

/-! ## Many calls -/

/-- In polynomial time, `F` makes independent runs of one call each, and computes its output from their results. -/
def ManyCalls (e : α → Tree) {Q X Y : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    (F : ∀ a, (Q a → Law F2) → X a → Law (Y a)) : Prop :=
  ∃ (J : α → Type) (_ : ∀ a, Coded (J a)) (_ : ∀ a, Fintype (J a)) (run : ∀ a, J a → (Q a → Law F2) → X a → Law F2)
    (finish : ∀ a, X a × (J a → F2) → Y a),
    Listed e J ∧ (OneCall (ext e J) fun p => run p.1 p.2) ∧
    (PTime (ext e fun a => X a × (J a → F2)) fun p => finish p.1 p.2) ∧
    ∀ a D x, F a D x = (Law.pi fun j => run a j D x).map fun results => finish a (x, results)

/-- Repeating a run. -/
theorem OneCall.iid [∀ a, Fintype (I a)] {F : ∀ a, (Q a → Law F2) → X a → Law F2} (h : OneCall e F)
    (listed : Listed e I) : ManyCalls e fun a D x => (F a D x).iid (I a) :=
  ⟨I, inferInstance, inferInstance, fun a _ => F a, fun _ p => p.2, listed, h.pull _ ptree_ext, PTime.var.snd,
    fun _ _ _ => rfl⟩

/-- Independent families of independent bits are one family of independent bits. -/
private theorem pi_pi {ι : Type} {κ : ι → Type} [Fintype ι] [∀ i, Fintype (κ i)] (μ : ∀ i, κ i → Law F2) :
    (Law.pi fun i => Law.pi (μ i)) = (Law.pi fun p : Σ i, κ i => μ p.1 p.2).map fun y i j => y ⟨i, j⟩ :=
  Law.eq_map_of_mass_equiv (Equiv.piCurry fun i (_ : κ i) => F2) fun y => by
    simp only [Law.mass_pi, Fintype.prod_sigma]
    rfl

namespace ManyCalls
variable {F : ∀ a, (Q a → Law F2) → X a → Law (Y a)}

/-- A change of the parameters. -/
theorem pull (h : ManyCalls e F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : ManyCalls e' fun a => F (φ a) := by
  obtain ⟨J, _, _, run, finish, listed, each, finished, runs⟩ := h
  exact ⟨fun a => J (φ a), inferInstance, inferInstance, fun a => run (φ a), fun a => finish (φ a), listed.pull φ hφ,
    each.pull _ (hφ.ext_map J), finished.pull _ (hφ.ext_map fun a => X a × (J a → F2)), fun a => runs (φ a)⟩

/-- A further parameter may be ignored. -/
theorem weaken (h : ManyCalls e F) : ManyCalls (ext e I) fun p => F p.1 := h.pull _ ptree_ext

/-- Preparing the input. -/
theorem comp (h : ManyCalls e F) {f : ∀ a, X' a → X a} (hf : PTime (ext e X') fun p => f p.1 p.2) :
    ManyCalls e fun a D x => F a D (f a x) := by
  obtain ⟨J, _, _, run, finish, listed, each, finished, runs⟩ := h
  exact ⟨J, inferInstance, inferInstance, fun a j D x => run a j D (f a x), fun a p => finish a (f a p.1, p.2), listed,
    each.comp (f := fun p => f p.1) (by ptime), by ptime, fun a D x => runs a D (f a x)⟩

/-- Processing the output. -/
theorem map (h : ManyCalls e F) {f : ∀ a, X a → Y a → Y' a}
    (hf : PTime (ext e fun a => X a × Y a) fun p => f p.1 p.2.1 p.2.2) :
    ManyCalls e fun a D x => (F a D x).map (f a x) := by
  obtain ⟨J, _, _, run, finish, listed, each, finished, runs⟩ := h
  exact ⟨J, inferInstance, inferInstance, run, fun a p => f a p.1 (finish a p), listed, each, by ptime,
    fun a D x => congrArg (·.map (f a x)) (runs a D x)⟩

/-- Running many algorithms independently on the same input. -/
theorem pi [∀ a, Fintype (I a)] {F : ∀ a, I a → (Q a → Law F2) → X a → Law (Y a)} (all : Listed e I)
    (h : ManyCalls (ext e I) fun p => F p.1 p.2) : ManyCalls e fun a D x => Law.pi fun i => F a i D x := by
  obtain ⟨J, _, _, run, finish, listed, each, finished, runs⟩ := h
  refine ⟨fun a => Σ i, J ⟨a, i⟩, inferInstance, inferInstance, fun a j => run ⟨a, j.1⟩ j.2,
    fun a p i => finish ⟨a, i⟩ (p.1, fun j => p.2 ⟨i, j⟩), all.sigma (δ := fun a i => J ⟨a, i⟩) listed,
    each.pull _ (ptree_ext_sigma (δ := fun a i => J ⟨a, i⟩)), by ptime, fun a D x => ?_⟩
  have nested (i : I a) : F a i D x = _ := runs ⟨a, i⟩ D x
  simp only [nested]
  rw [Law.pi_map, pi_pi]
  rfl

/-- An algorithm for valid parameters extends to all parameters, by giving up on the others. It is run once for each
member of a type that has one member if the parameters are valid, and none otherwise. -/
theorem guard {valid : α → Prop} [DecidablePred valid] {y : ∀ a, Y a} (test : PDec e valid)
    (h : ManyCalls (sub e valid) fun p => F p.1) (hy : PTime e y) :
    ManyCalls e fun a D x => if valid a then F a D x else .pure (y a) := by
  have at_most_once : ManyCalls e fun a D x => Law.pi fun _ : {_u : Unit // valid a} => F a D x :=
    pi (F := fun a (_ : {_u : Unit // valid a}) => F a) (by ptime)
      (h.pull (fun p : Σ a, {_u : Unit // valid a} => ⟨p.1, p.2.2⟩) ptree_ext)
  have same (a : α) (μ : Law (Y a)) : (if valid a then μ else .pure (y a)) =
      (Law.pi fun _ : {_u : Unit // valid a} => μ).map fun result => if h : valid a then result ⟨(), h⟩ else y a := by
    by_cases h : valid a
    · simp only [ite_eq_left h, dite_eq_left h, Law.pi_map_apply]
    · simp only [ite_eq_right h, dite_eq_right h, Law.map_const]
  simp only [same]
  refine at_most_once.map (f := fun a _ result => if h : valid a then result ⟨(), h⟩ else y a) ?_
  ptime
  exact PTime.const ()

end ManyCalls

/-! ## The reduction -/

variable [Coded α] {T : α → ℕ}

private theorem polyTimeIn_of_padded (clock : PDec (enc : α × ℕ → Tree) fun p => T p.1 ≤ p.2) {f : ∀ a, X a → Y a}
    (h : PTime (ext (paddedBy T) X) fun p => f p.1 p.2) :
    PolyTimeIn (fun p : Σ a, X a => T p.1) fun p => f p.1 p.2 := by
  have input : PTime (paddedBy fun p : Σ a, X a => T p.1) fun p => p := .paddedBy_self
  have parameters : PTime enc fun p : (Σ a, X a) × ℕ => (p.1.1, p.2) := by ptime
  exact (polyTimeIn_iff_ptime (clock.pull (fun p : (Σ a, X a) × ℕ => (p.1.1, p.2)) parameters)).2
    (h.pull (fun p => p) (PTree.node (input.sigmaFst.pair (.paddedBy_bound _)) input.sigmaSnd))

/-- An algorithm that takes polynomial time once `T a` is written next to `a` is a reduction that runs in time `T`. The
reduction draws the questions of all runs from its coins, and numbers them. -/
theorem ManyCalls.exists_reduction {F : ∀ a, (Q a → Law F2) → X a → Law (Y a)} (h : ManyCalls (paddedBy T) F)
    (clock : PDec (enc : α × ℕ → Tree) fun p => T p.1 ≤ p.2) (short : Bounded (paddedBy T) X) :
    ∃ R : ∀ a, Reduction (X a) (Q a) (Y a), RunsIn T R ∧ ∀ a D, (R a).run D = F a D := by
  obtain ⟨J, _, _, run, finish, listed, ⟨plan, drawn, follows⟩, finished, runs⟩ := h
  obtain ⟨coins, plans, few, computed, from_coins⟩ :=
    PSample.common (f := fun a x => Law.pi fun j => plan ⟨a, j⟩ x) (by ptime) short
  obtain ⟨number, numbered, -⟩ := listed.exists_equivFin
  replace numbered : PTime (paddedBy T) number := .equiv numbered
  let questions a (p : X a × Str (coins a)) i := (plans a p.1 p.2 ((number a).symm i)).1
  let output a (p : X a × Str (coins a) × Str (Fintype.card (J a))) :=
    finish a (p.1, fun j => (plans a p.1 p.2.1 j).2 (p.2.2 (number a j)))
  refine ⟨fun a => ⟨coins a, Fintype.card (J a), questions a, output a⟩, ⟨?_, ?_, ?_, ?_⟩, fun a D => ?_⟩
  · exact (polyTimeIn_iff_ptime clock).2 few
  · exact (polyTimeIn_iff_ptime clock).2 (.fintypeCard listed)
  · exact polyTimeIn_of_padded clock (f := questions) (by polytime)
  · exact polyTimeIn_of_padded clock (f := output) (by polytime)
  funext x
  have each (j : J a) : run a j D x = _ := follows ⟨a, j⟩ D x
  have renumber (calls : J a → Q a × (F2 → F2)) : (Law.pi fun j => D (calls j).1) =
      (Law.pi fun i => D (calls ((number a).symm i)).1).map fun answers j => answers (number a j) := by
    rw [Law.pi_map_comp (fun i => D (calls ((number a).symm i)).1) (number a).injective]
    simp only [Equiv.symm_apply_apply]
  simp only [runs, each, Law.pi_bind, Law.pi_map, from_coins, renumber]
  rfl

end SparseSearchToDecision
