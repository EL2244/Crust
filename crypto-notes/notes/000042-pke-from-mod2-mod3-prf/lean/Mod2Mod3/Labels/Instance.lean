import Mod2Mod3.Hints.Planted
import Mod2Mod3.Labels.Disclosure

/-! # Encrypting the hidden bits under themselves

Suppose that some bits of information about the key have two properties. Together with examples they give away the
function, and each value of each bit has a disclosure. Use the secret of one disclosure for each bit of each label. Whoever
knows all the hidden bits can evaluate the function, and so she can recover the selected labels, while the other labels
are uniform. This is an instance of the hint problem, and it was made from examples alone. A circuit that found its hidden
bits would therefore predict the function. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography

variable {K X Y : Type} [Bits X] [Finite X] [Nonempty X] [Bits Y] {F : K → X → Y} {N M T S : ℕ} {η : ℝ}
  {hidden : K → Str N}

namespace Instance
variable (D : ∀ i b, Disclosure F (fun k => hidden k i = b) T η) (R : (Str N × (Fin M → X × Y)) × X → Y)
  (J : Type) [Fintype J]

/-- The coins of the disclosures. There is one disclosure for each hidden bit i, value b and position j in a label. -/
abbrev Coins : Type := ∀ t : Fin N × F2 × J, (D t.1 t.2.1).Coins

variable (M) in
/-- The public parameter consists of M examples and the public strings of all disclosures. -/
abbrev Param : Type := (Fin M → X × Y) × ∀ t : Fin N × F2 × J, (D t.1 t.2.1).Public

def param (k : K) (x : Fin M → X) (ω : Coins D J) : Param M D J :=
  (examplesAt (F k) x, fun t => (D t.1 t.2.1).pub k (ω t))

/-- The labels that we make. -/
def labels (k : K) (ω : Coins D J) : Fin N → F2 → J → F2 := fun i b j => (D i b).secret k (ω (i, b, j))

/-- The secret of one disclosure, as it is recovered with the function that R reconstructs from the hidden bits. -/
def recovered (p : Param M D J × Str N) (i : Fin N) (b : F2) (j : J) : F2 :=
  (D i b).recover (fun x => R ((p.2, p.1.1), x)) (p.1.2 (i, b, j))

/-- The selected labels, as a function of the parameter and the hidden bits. -/
def selected (p : Param M D J × Str N) (i : Fin N) (j : J) : F2 := recovered D R J p i (p.2 i) j

theorem len_param : len (Param M D J) ≤ M * (len X + len Y) + N * (2 * Fintype.card J) * T := by
  rw [len_prod, len_fun, len_pi]
  refine Nat.add_le_add (by simp) ((Finset.sum_le_sum fun t _ => (D t.1 t.2.1).short).trans (by simp))

theorem hasCirc_selected (size : HasCirc R S) :
    HasCirc (selected D R J) (N * (Fintype.card J * (2 * (T * (S + 1) + 3)))) := by
  have each (i b j) : HasCirc (fun p => recovered D R J p i b j) (T * (S + 1)) :=
    ((D i b).cheap size).comp_proj (f := fun p : Param M D J × Str N => ((p.2, p.1.1), p.1.2 (i, b, j)))
      ((IsProj.id.snd.prodMk IsProj.id.fst.fst).prodMk
        ((IsProj.apply (δ := fun t : Fin N × F2 × J => (D t.1 t.2.1).Public) (i, b, j)).comp IsProj.id.fst.snd))
  have choice (i : Fin N) : HasCirc (fun p : Param M D J × Str N => p.2 i) 0 := IsProj.hasCirc (by fun_prop)
  exact (HasCirc.pi_const fun i => HasCirc.pi_const fun j =>
    HasCirc.cases (f := fun b p => recovered D R J p i b j) (choice i) fun b => each i b j).mono (by simp)

/-- If the reconstruction succeeds, then what we make is close to a true instance of the hint problem. -/
theorem close_to_instance (k : K) (x : Fin M → X) (right : ∀ x', R ((hidden k, examplesAt (F k) x), x') = F k x') :
    Close ((N * (2 * Fintype.card J) : ℕ) * η)
      (law fun ω : Coins D J => (param D J k x ω, labels D J k ω))
      (law fun ω : Coins D J × (Fin N → F2 → J → F2) =>
        (param D J k x ω.1, labelTable (selected D R J (param D J k x ω.1, hidden k)) (hidden k) ω.2)) := by
  let regroup : Coins D J × (Fin N → F2 → J → F2) ≃ ∀ t : Fin N × F2 × J, (D t.1 t.2.1).Coins × F2 :=
    { toFun := fun ω t => (ω.1 t, ω.2 t.1 t.2.1 t.2.2)
      invFun := fun ω => (fun t => (ω t).1, fun i b j => (ω (i, b, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have close := (Close.pi fun t : Fin N × F2 × J => (D t.1 t.2.1).close k).map fun out =>
    (((examplesAt (F k) x, fun t => (out t).1) : Param M D J), fun i b j => (out (i, b, j)).2)
  rw [← law_pi_eq_pi, ← law_pi_eq_pi, law_map, law_map, ← law_equiv regroup] at close
  refine (congrArg (Close _ _) (law_congr fun ω => ?_)).mp (close.mono (by simp))
  refine Prod.ext rfl ?_
  funext i b j
  show (if hidden k i = b then (D i b).recover (F k) ((D i b).pub k (ω.1 (i, b, j))) else ω.2 i b j) = _
  by_cases chosen : hidden k i = b
  · subst chosen
    simp only [labelTable, selected, recovered, param, ite_true, right]
  · simp only [labelTable, ite_eq_right chosen, ite_eq_right (Ne.symm chosen)]

/-- Run a solver A on what we make, and reconstruct the function from its output. This fails only if A fails on a true
instance, if the reconstruction fails, or through the errors of the disclosures. -/
theorem predicts (A : Param M D J × (Fin N → F2 → J → F2) → Str N) (k : K) (nonneg : 0 ≤ η) :
    ((unif (((Fin M → X) × Coins D J) × X)).pr fun ω =>
      R ((A (param D J k ω.1.1 ω.1.2, labels D J k ω.1.2), examplesAt (F k) ω.1.1), ω.2) ≠ F k ω.2) +
    ((unif (((Fin M → X) × Coins D J) × (Fin N → F2 → J → F2))).pr fun ω => A (param D J k ω.1.1 ω.1.2,
      labelTable (selected D R J (param D J k ω.1.1 ω.1.2, hidden k)) (hidden k) ω.2) = hidden k) ≤
    1 + (N * (2 * Fintype.card J) : ℕ) * η +
      (unif (Fin M → X)).pr fun x => ∃ x', R ((hidden k, examplesAt (F k) x), x') ≠ F k x' := by
  have slack : 0 ≤ ((N * (2 * Fintype.card J) : ℕ) : ℝ) * η := by positivity
  rw [add_assoc, ← sub_le_iff_le_add', pr_unif_prod, pr_unif_prod, ex_unif_pair, ex_unif_pair, ← Law.ex_add,
    ← (unif (Fin M → X)).ex_const 1, ← Law.ex_sub]
  refine Law.ex_le_add_pr _ slack (fun x => ?_) fun x right => ?_
  · exact sub_le_iff_le_add.2
      (add_le_add (Law.ex_le_const _ fun _ => Law.pr_le_one ..) (Law.ex_le_const _ fun _ => Law.pr_le_one ..))
  push Not at right
  -- The prediction is wrong only if A misses the hidden bits, and it does so about as often as on a true instance.
  have wrong : ((unif (Coins D J × X)).pr fun ω =>
      R ((A (param D J k x ω.1, labels D J k ω.1), examplesAt (F k) x), ω.2) ≠ F k ω.2) ≤
      (unif (Coins D J)).pr fun ω => A (param D J k x ω, labels D J k ω) ≠ hidden k := by
    rw [← pr_unif_fst (Ω := Coins D J) (Ξ := X)]
    exact Law.pr_mono _ fun ω => mt fun found => by rw [found, right]
  have close := (close_to_instance D R J k x right).pr_le fun view => A view ≠ hidden k
  rw [pr_law, pr_law, Law.pr_not (unif (_ × _))] at close
  rw [pr_unif_prod] at wrong close
  linarith

end Instance

open Instance in
/-- **From disclosures to a hard instance.** Let R reconstruct F from the hidden bits and M examples, except with
probability ε, and let each value of each hidden bit have a disclosure. If every circuit predicts F with error at least δ,
then it also misses the hidden bits of a random instance with probability about δ. -/
theorem hardInstances_of_disclosures [Finite K] [Nonempty K] [Finite Y] (J : Type) [Fintype J]
    {R : (Str N × (Fin M → X × Y)) × X → Y} {Z : ℕ} {δ ε : ℝ} (size : HasCirc R S)
    (reconstructs : ∀ k, ((unif (Fin M → X)).pr fun x => ∃ x', R ((hidden k, examplesAt (F k) x), x') ≠ F k x') ≤ ε)
    (D : ∀ i b, Disclosure F (fun k => hidden k i = b) T η) (nonneg : 0 ≤ η)
    (hard : MildlyUnpredictable F uniformInputs (S + Z + (M + N * (2 * Fintype.card J) * T)) δ) :
    HardInstances N J
      (M * (len X + len Y) + N * (2 * Fintype.card J) * T + N * (Fintype.card J * (2 * (T * (S + 1) + 3)))) Z
      (1 - δ + (N * (2 * Fintype.card J) : ℕ) * η + ε) := by
  refine ⟨K × (Fin M → X) × Coins D J, Param M D J, inferInstance, inferInstance, inferInstance, inferInstance,
    fun ω => param D J ω.1 ω.2.1 ω.2.2, fun ω => hidden ω.1, selected D R J,
    (len_param D J).trans (Nat.le_add_right ..), (hasCirc_selected D R J size).mono (Nat.le_add_left ..),
    fun A solver => ?_⟩
  -- The examples and all disclosures can be made without the key, so they do not help to predict F.
  have made := (fromExamples_examples M).prod (.pi fun t : Fin N × F2 × J => (D t.1 t.2.1).fromExamples)
  rw [show Fintype.card (Fin N × F2 × J) = N * (2 * Fintype.card J) by simp] at made
  have errs := hard.of_fromExamples made
    (A := fun p => R ((A ((p.1.1, fun t => (p.1.2 t).1), fun i b j => (p.1.2 (i, b, j)).2), p.1.1), p.2))
    (size.comp (((solver.comp_proj (by fun_prop)).prodMk (t := 0) IsProj.id.fst.fst.hasCirc).prodMk (t := 0)
      IsProj.id.snd.hasCirc))
  have total := (unif K).ex_le_const fun k => (predicts D R J A k nonneg).trans (add_le_add le_rfl (reconstructs k))
  rw [Law.ex_add] at total
  have bound := (add_le_add errs le_rfl).trans total
  simp only [pr_unif_prod, ex_unif_pair] at bound ⊢
  linarith

end Mod2Mod3
