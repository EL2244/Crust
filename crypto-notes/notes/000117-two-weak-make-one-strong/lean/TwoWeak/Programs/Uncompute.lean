import TwoWeak.Programs.Computes

/-!
# Compute, use, uncompute

To compose functions in superposition, a circuit writes the intermediate values on ancillas, adds the last one to the output, and
runs backwards to erase them (Bennett). This is the uniform version of the construction for permutations in Lemma 8.4.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum

/-! ## The intermediate values of a loop -/

section History
variable {X κ : Type} {m : ℕ} (f : X → (κ → Bool) → κ → Bool) (l : List X)

/-- Register `j` holds the value of the loop over the list from position `j` on. The registers below `t` are still empty. -/
def history (t : ℕ) (x : κ → Bool) (r : Fin (l.length + 1) × κ) : Bool := if t ≤ r.1 then (l.drop r.1).foldr f x r.2 else false

/-- Step `j` reads register `j + 1` and writes register `j`. -/
def stepWires (j : Fin m) : κ ⊕ κ ↪ Fin (m + 1) × κ :=
  ⟨Sum.elim (j.succ, ·) (j.castSucc, ·), by rintro (_ | _) (_ | _) <;> simp [Fin.ext_iff]⟩

variable [Fintype κ] [DecidableEq κ]

def step (j : Fin l.length) : Op (Fin (l.length + 1) × κ → Bool) := onWires (stepWires j) (xorOracle (f (l.get j)))

theorem step_history (j : Fin l.length) (x : κ → Bool) : step f l j *ᵥ ket (history f l (j + 1) x) = ket (history f l j x) := by
  refine onWires_xorOracle_ket _ _ (fun k => ?_) fun ⟨i, k⟩ unused => ?_
  · change history f l j x (j.castSucc, k) =
      xor (history f l (j + 1) x (j.castSucc, k)) (f _ (history f l (j + 1) x ⟨j.succ, ·⟩) k)
    simp [history, List.drop_eq_getElem_cons j.2, -List.getElem_cons_drop]
  · have other : j.val ≠ i := fun eq => unused k (Prod.ext (Fin.ext eq) rfl)
    exact if_congr (by dsimp only; omega) rfl rfl

theorem prod_ofFn_mulVec {V : Fin m → Op κ} (ψ : ℕ → Ket κ) (each : ∀ j, V j *ᵥ ψ (j + 1) = ψ j) :
    (List.ofFn V).prod *ᵥ ψ m = ψ 0 := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, ← mulVec_mulVec, ih (fun t => ψ (t + 1)) fun j => each j.succ]; exact each 0

end History

/-! ## Composition -/

namespace Computes
variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {X : α → Type} [∀ a, Coded (X a)]
  {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  {κ : α → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]
  {μ : α → Type} [∀ a, Fintype (μ a)] [∀ a, DecidableEq (μ a)] [∀ a, Coded (μ a)]
  {f : ∀ a, (ι a → Bool) → κ a → Bool}

/-- **Bennett's trick.** If `V` writes `f x` beside `x`, and can also be run backwards, then `f` may precede any
computed function. -/
theorem uncompute {g : ∀ a, (κ a → Bool) → μ a → Bool} {V : ∀ a, Op (ι a ⊕ κ a → Bool)} (hg : Computes e E g) (forth : Runs e E V)
    (back : Runs e E fun a => (V a)ᴴ) (writes : ∀ a x, V a *ᵥ ket (Sum.elim x fun _ => false) = ket (Sum.elim x (f a x))) :
    Computes e E fun a x => g a (f a x) := by
  let first a : ι a ⊕ κ a ↪ (ι a ⊕ μ a) ⊕ κ a := ⟨Sum.elim (.inl <| .inl ·) .inr, by rintro (_ | _) (_ | _) <;> simp⟩
  let second a : κ a ⊕ μ a ↪ (ι a ⊕ μ a) ⊕ κ a := ⟨Sum.elim .inr (.inl <| .inr ·), by rintro (_ | _) (_ | _) <;> simp⟩
  have all := (forth.listed.of_sum_left.sum hg.outputs).sum hg.inputs
  have hfirst := ptime_of_sum (e := e) first PTime.var.inl.inl PTime.var.inr
  have hsecond := ptime_of_sum (e := e) second PTime.var.inr PTime.var.inr.inl
  refine (((back.onWires first hfirst all).mul (Runs.onWires hg second hsecond all)).mul (forth.onWires first hfirst all)).hide
    (fun _ => isUnitary_xorOracle _) fun a => .of_implements (implements_basisMap fun z => ?_)
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  have compute (y : μ a → Bool) :
      onWires (first a) (V a) *ᵥ ket (Sum.elim (Sum.elim x y) fun _ => false) = ket (Sum.elim (Sum.elim x y) (f a x)) :=
    onWires_ket _ (writes a x) (by rintro (_ | _) <;> exact ⟨rfl, rfl⟩) (by rintro (_ | k) h; exacts [rfl, (h (.inr k) rfl).elim])
  have use : onWires (second a) (xorOracle (g a)) *ᵥ ket (Sum.elim (Sum.elim x y) (f a x)) =
      ket (Sum.elim (Sum.elim x fun o => xor (y o) (g a (f a x) o)) (f a x)) :=
    onWires_xorOracle_ket _ _ (fun _ => rfl) (by rintro ((_ | o) | _) h; exacts [rfl, (h o rfl).elim, rfl])
  rw [← mulVec_mulVec, ← mulVec_mulVec, compute, use, ← compute, mulVec_mulVec, ← onWires_mul,
    (forth.unitary a).conjTranspose_mul, onWires_one, one_mulVec]
  rfl

protected theorem comp {g : ∀ a, (κ a → Bool) → μ a → Bool} (hg : Computes e E g) (hf : Computes e E f) :
    Computes e E fun a x => g a (f a x) :=
  hg.uncompute hf (Runs.congr hf fun _ => conjTranspose_xorOracle _) fun a x => by simp [-mulVec_ket, xorOracle_mulVec_ket]

/-- The composite of polynomially many functions, which one machine can compute. -/
protected theorem foldr {f : ∀ a, X a → (κ a → Bool) → κ a → Bool} {l : ∀ a, List (X a)}
    (h : Computes (ext e X) (fun p => E p.1) fun p => f p.1 p.2) (hl : PTime e l) (hκ : Listed e κ) :
    Computes e E fun a x => (l a).foldr (f a) x := by
  have registers : Listed e fun a => Fin ((l a).length + 1) × κ a := by ptime
  have load : Computes e E fun a => history (f a) (l a) (l a).length := by
    refine of_bits ((Computes.ite (c := fun p => (l p.1).length ≤ p.2.1) (by ptime) (cnotGate PTime.var.snd (by ptime))
      (.zero (by ptime) (.const _))).congr fun p x => funext fun _ => ?_) hκ registers
    exact ite_congr rfl (fun last => by rw [List.drop_of_length_le last, List.foldr_nil]) fun _ => rfl
  have one : Runs (ext e fun a => Fin (l a).length) (fun p => E p.1) fun p => step (f p.1) (l p.1) p.2 :=
    have computed : Computes (ext e fun a => Fin (l a).length) (fun p => E p.1) fun p => f p.1 ((l p.1).get p.2) :=
      h⟪fun p => ⟨p.1, (l p.1).get p.2⟩⟫
    Runs.onWires computed (fun p => stepWires p.2) (.sumElim .var (by ptime) (by ptime)) (by ptime)
  have steps {order : ∀ a, List (Fin (l a).length)} (horder : PTime e order) :=
    (Runs.listProd (E := E) (U := fun a => step (f a) (l a)) one horder registers).onWires (fun _ => .inr) PTime.var.inr
      (hκ.sum registers)
  have forth := (steps (.finRange hl.length)).mul load
  have back := Runs.mul load (steps (PTime.finRange hl.length).reverse)
  refine (select (fun a (k : κ a) => (0, k)) (by ptime) registers hκ).uncompute (f := fun a => history (f a) (l a) 0) forth
    (back.congr fun a => ?_) fun a x => ?_
  · simp only [conjTranspose_mul, conjTranspose_xorOracle, conjTranspose_onWires, conjTranspose_list_prod, List.map_map,
      List.map_reverse, comp_def, step]
    rfl
  · simp only [← mulVec_mulVec, xorOracle_mulVec_ket, Bool.false_xor]
    rw [← sideBySide_ket, onWires_inr_sideBySide, ← List.ofFn_eq_map,
      prod_ofFn_mulVec (fun t => ket (history (f a) (l a) t x)) (step_history _ _ · x), sideBySide_ket]

/-- A permutation runs in place if it and its inverse are computed: (x, 0) ↦ (x, x) ↦ (f x, x) ↦ (f x, 0). -/
theorem inPlace {f g : ∀ a, (ι a → Bool) → ι a → Bool} (hf : Computes e E f) (hg : Computes e E g)
    (inverse : ∀ a, LeftInverse (g a) (f a)) : Runs e E fun a => basisMap (f a) := by
  have copy := Computes.id (E := E) hf.inputs
  have replace := Runs.onWires (copy.add hf) (fun a => (Equiv.sumComm _ _).toEmbedding)
    (.sumElim .var PTime.var.inr PTime.var.inl) hf.listed
  refine ((Runs.mul hg replace).mul copy).hide (fun a => isIsometry_basisMap (inverse a).injective)
    fun a => .of_implements (implements_basisMap fun x => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, xorOracle_mulVec_ket,
    onWires_xorOracle_ket (y' := Sum.elim (f a x) x) _ _ (by simp) (by simp), xorOracle_mulVec_ket]
  simp [inverse a x]

end Computes

end TwoWeak.Programs
