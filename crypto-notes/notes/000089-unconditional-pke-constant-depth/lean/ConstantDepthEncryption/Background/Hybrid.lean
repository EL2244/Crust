import ConstantDepthEncryption.Background.Distinguishers

/-!
# Two hybrid arguments

The first sets aside a rare event. The second goes from one use of a random function to many: if the function has a small circuit
for fixed coins, then the reduction can compute all the other uses itself.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {X Y Ξ : Type}

/-- Draw `x` from `μ`, and show it together with the value at `x` of an independent random function. -/
def withValue (μ : Law X) (ν : Law (X → Y)) : Law (X × Y) := ν.bind fun f => μ.map fun x => (x, f x)

/-- The same with `R` independent random functions. -/
def withValues (R : ℕ) (μ : Law X) (ν : Law (X → Y)) : Law (X × (Fin R → Y)) :=
  (ν.iid (Fin R)).bind fun f => μ.map fun x => (x, fun i => f i x)

/-- The same when each function has a law of its own. -/
def withValuesOf {R : ℕ} (μ : Law X) (ν : Fin R → Law (X → Y)) : Law (X × (Fin R → Y)) :=
  (Law.pi ν).bind fun f => μ.map fun x => (x, fun i => f i x)

namespace LookAlike

variable [Bits X] [Bits Y] {B : GateSet} {R s s' d d' : ℕ} {ε : ℝ} {μ μ' : Law X} {ν ν' : Law (X → Y)}

/-- Coins that are rarely bad add their probability to the advantage. -/
theorem bind_of_bad (coins : Law Ξ) {f : Ξ → Law X} (bad : Ξ → Prop) (nonneg : 0 ≤ ε)
    (h : ∀ ξ ∈ coins.support, ¬bad ξ → LookAlike B s d ε (f ξ) μ) : LookAlike B s d (ε + coins.pr bad) (coins.bind f) μ := by
  intro eve small
  rw [Law.pr_bind, ← coins.ex_const (μ.pr _), ← Law.ex_sub,
    coins.pr_congr_support (F := fun ξ => ξ ∈ coins.support → bad ξ) fun ξ mem => (imp_iff_right mem).symm]
  refine (Law.abs_ex_le ..).trans (Law.ex_le_add_pr _ nonneg (fun _ => close_one _ _ _) fun ξ good => ?_)
  exact h ξ (Classical.not_imp.1 good).1 (Classical.not_imp.1 good).2 eve small

private theorem hasCircuit_values {f : Fin R → X → Y} (small : ∀ i, HasCircuit B (f i) s' d') :
    HasCircuit B (fun x i => f i x) (R * s') d' := by simpa using HasCircuit.pi (f := fun x i => f i x) small

/-- The law of the argument may be replaced by one that looks alike. -/
theorem replace_argument (h : LookAlike B (R * s' + s) (d' + d) ε μ μ') (small : ∀ f ∈ ν.support, HasCircuit B f s' d') :
    LookAlike B s d ε (withValues R μ ν) (withValues R μ' ν) :=
  .bind _ fun _ mem => h.map (((HasCircuit.wiring (s := 0) .id).prodMk
    (hasCircuit_values fun i => small _ (Law.mem_support_pi.1 mem i))).mono (by omega) le_rfl)

/-- One random function may be replaced by another whose value looks alike. The reduction fixes the others, and computes them. -/
theorem replace_one (h : LookAlike B (R * s' + s) (d' + d) ε (withValue μ ν) (withValue μ ν')) {laws : Fin R → Law (X → Y)}
    (small : ∀ i, ∀ f ∈ (laws i).support, HasCircuit B f s' d') (i : Fin R) :
    LookAlike B s d ε (withValuesOf μ (Function.update laws i ν)) (withValuesOf μ (Function.update laws i ν')) := by
  have challenge (ν : Law (X → Y)) : withValuesOf μ (Function.update laws i ν) =
      (Law.pi laws).bind fun f => (withValue μ ν).map fun z => (z.1, Function.update (f · z.1) i z.2) := by
    simp only [withValuesOf, withValue, Law.pi_update, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map]
    congr! 8 with f g x j
    exact Function.apply_update (fun _ (f : X → Y) => f x) f i g j
  rw [challenge, challenge]
  refine .bind _ fun f mem => ?_
  have others := (hasCircuit_values fun j => small j _ (Law.mem_support_pi.1 mem j)).comp_wiring (Prod.fst : X × Y → X)
  exact (h.map (others.prodMk (.wiring (s := 0) .id))).map_wiring fun z => (z.2.1, Function.update z.1 i z.2.2)

/-- So all the random functions may be replaced, one at a time. -/
theorem replace_each {ν ν' : Fin R → Law (X → Y)}
    (h : ∀ i, LookAlike B (R * s' + s) (d' + d) ε (withValue μ (ν i)) (withValue μ (ν' i)))
    (small : ∀ i, ∀ f ∈ (ν i).support, HasCircuit B f s' d') (small' : ∀ i, ∀ f ∈ (ν' i).support, HasCircuit B f s' d') :
    LookAlike B s d (R * ε) (withValuesOf μ ν) (withValuesOf μ ν') := by
  have replaced (S : Finset (Fin R)) :
      LookAlike B s d (#S * ε) (withValuesOf μ ν) (withValuesOf μ fun i => if i ∈ S then ν' i else ν i) := by
    induction S using Finset.induction_on with
    | empty => simpa using of_close (.refl _)
    | insert i S new ih =>
      rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul]
      refine ih.trans ?_
      have step := (h i).replace_one (laws := fun j => if j ∈ S then ν' j else ν j)
        (fun j => by split_ifs; exacts [small' j, small j]) i
      convert step using 2 <;> funext j <;> by_cases eq : j = i <;> simp [eq, new]
  simpa using replaced univ

/-- The same when all the functions have one law. -/
theorem replace_functions (h : LookAlike B (R * s' + s) (d' + d) ε (withValue μ ν) (withValue μ ν'))
    (small : ∀ f ∈ ν.support, HasCircuit B f s' d') (small' : ∀ f ∈ ν'.support, HasCircuit B f s' d') :
    LookAlike B s d (R * ε) (withValues R μ ν) (withValues R μ ν') :=
  replace_each (fun _ => h) (fun _ => small) fun _ => small'

end LookAlike

end ConstantDepthEncryption
