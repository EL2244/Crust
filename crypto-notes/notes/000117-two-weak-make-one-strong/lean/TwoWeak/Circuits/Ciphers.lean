import TwoWeak.Circuits.Reversible
import TwoWeak.Circuits.Wiring

/-!
# Building ciphers into a distinguisher

Lemma 8.4 for permutations. The factors are evaluated one after another into fresh registers, the last value is XORed into the
output, and the registers are erased. So each factor is evaluated twice, however long the product is.

With two-sided access the direction of a query is in superposition, and a backward query needs the factors in the reverse order.
A query to `a g b` then has five stages: `b` if it is forward, `a⁻¹` if it is backward, the oracle `g` in either case, `a` if it
is forward, and `b⁻¹` if it is backward.
-/

noncomputable section
namespace TwoWeak
namespace Wiring
open Access Equiv Shared.Quantum
open Complexity (HasCirc IsProj len_fun len_bool)
variable {Name G : Type} {A : Access Name G} {δ : ℝ} {n c s s' q q' : ℕ}

/-! ## Stages -/

/-- The map `h` can be put in front of any computation, for `s` more gates and ancillas and `q` more queries. -/
def IsStage (A : Access Name G) (δ : ℝ) (h : G → Block n → Block n) (s q : ℕ) : Prop :=
  ∀ ⦃ℓ s' q' : ℕ⦄ ⦃f : G → Block n → Block ℓ⦄, A.Computes δ f s' q' → A.Computes δ (fun g x => f g (h g x)) (s' + s) (q' + q)

variable {h h' : G → Block n → Block n}

theorem isStage_id : IsStage A δ (fun _ (x : Block n) => x) s 0 := fun _ _ _ _ rest => rest.mono (Nat.le_add_right ..) le_rfl

theorem isStage_of_computes (computes : A.Computes δ h s q) : IsStage A δ h (2 * s + n) (2 * q) :=
  fun _ _ _ _ rest => (rest.comp computes).mono (by simp) le_rfl

theorem IsStage.mono (stage : IsStage A δ h s q) (size : s ≤ s') (same : ∀ g x, h g x = h' g x) : IsStage A δ h' s' q :=
  funext₂ same ▸ fun _ _ _ _ rest => (stage rest).mono (by omega) le_rfl

theorem IsStage.comp (second : IsStage A δ h s q) (first : IsStage A δ h' s' q') :
    IsStage A δ (fun g x => h g (h' g x)) (s + s') (q + q') :=
  fun _ _ _ _ rest => (first (second rest)).mono (by omega) (by omega)

/-! ## Forward queries -/

theorem isStage_forward {a : Perm (Block n)} (word : (forwardAccess n).IsWord δ c a) :
    IsStage (forwardAccess n) δ (fun _ => a) (5 * c) 0 := by
  induction word with
  | one => exact isStage_id
  | @member c a _ arity circuits =>
    have : n + n ≤ c := arity ()
    exact (isStage_of_computes (computes_iff.2 (circuits ()))).mono (by omega) fun _ _ => rfl
  | mul _ _ ih ih' => exact (ih.comp ih').mono (by omega) fun _ _ => rfl

theorem allowsWiring_forward (n : ℕ) : (forwardAccess n).AllowsWiring := by
  intro δ c a b pos arity ha hb _
  have : n + n ≤ c := arity ()
  have oracle : IsStage (forwardAccess n) δ (fun g => g) _ _ :=
    isStage_of_computes (computes_iff.2 (.query (A := forwardAccess n) (hasUnitaryOracles_permutationAccess .forwardOnly n) ()))
  have stages := ((isStage_forward ha).comp oracle).comp (isStage_forward hb)
  exact computes_iff.1 ((stages (.of_hasCirc (s := 0) IsProj.id.hasCirc)).mono (by simp [overhead]; omega) le_rfl)

/-! ## Queries in both directions -/

/-- Applies `a` to a forward query and `b⁻¹` to a backward one. The first bit, which is the direction, is kept. -/
def directed (a b : Perm (Block n)) (z : Block (n + 1)) : Block (n + 1) :=
  Fin.cons (z 0) (if z 0 then b.symm (Fin.tail z) else a (Fin.tail z))

theorem directed_one (z : Block (n + 1)) : directed 1 1 z = z := (congrArg _ (ite_self _)).trans (Fin.cons_self_tail z)

theorem directed_directed (a b a' b' : Perm (Block n)) (z : Block (n + 1)) :
    directed a b (directed a' b' z) = directed (a * a') (b' * b) z := by
  simp only [directed, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> rfl

/-- A two-sided oracle is called, and its answer is used in the directions that are `active`. -/
theorem isStage_directed {π : G → Perm (Block n)}
    (oracle : A.Computes δ (fun g (z : Block (n + 1)) => bothWays (π g) (z 0, Fin.tail z)) s q) (active : Bool → Bool) :
    IsStage A δ (fun g => directed (if active false then π g else 1) (if active true then π g else 1))
      (2 * s + 500 * (n + 1 + n)) (2 * q) := by
  let Y := Fin (n + 1) ⊕ Fin n → Bool
  have direction : IsProj fun y : Y => y (.inl 0) := IsProj.apply _
  have answer : IsProj fun (y : Y) i => y (.inr i) := .pi fun _ => IsProj.apply _
  have question : IsProj fun (y : Y) (i : Fin n) => y (.inl i.succ) := .pi fun _ => IsProj.apply _
  have used : HasCirc (fun y : Y => decide (active (y (.inl 0)) = true)) 1 :=
    HasCirc.boolOp (s := 0) (t := 0) (fun d _ => decide (active d = true)) direction.hasCirc direction.hasCirc
  have join : IsProj fun r : Bool × Block n => (Fin.cons r.1 r.2 : Block (n + 1)) :=
    .pi (Fin.cases IsProj.id.fst fun i => (IsProj.apply i).comp IsProj.id.snd)
  have select := join.comp_circ ((direction.hasCirc (s := 0)).prodMk
    (used.ifThenElse (answer.hasCirc (s := 0)) (question.hasCirc (s := 0))))
  refine IsStage.mono (fun _ _ _ _ rest => (oracle.share (rest.comp (.of_hasCirc select))).mono ?_ le_rfl) le_rfl fun g z => ?_
  · simp only [len_fun, len_bool, Fintype.card_fin]
    omega
  · simp only [directed, bothWays, Sum.elim_inl, Sum.elim_inr]
    cases z 0 <;> cases active false <;> cases active true <;> rfl

theorem isStage_twoSided {a : Perm (Block n)} (word : (twoSidedAccess n).IsWord δ c a) :
    IsStage (twoSidedAccess n) δ (fun _ => directed a 1) (504 * c) 0 ∧
      IsStage (twoSidedAccess n) δ (fun _ => directed 1 a) (504 * c) 0 := by
  induction word with
  | one => exact and_self_iff.2 (isStage_id.mono le_rfl fun _ z => (directed_one z).symm)
  | @member c a _ arity circuits =>
    have : n + 1 + n ≤ c := arity ()
    have stage := isStage_directed (π := fun _ => a) (computes_iff.2 (circuits ()))
    exact ⟨(stage not).mono (by omega) fun _ _ => rfl, (stage id).mono (by omega) fun _ _ => rfl⟩
  | mul _ _ ih ih' =>
    exact ⟨(ih.1.comp ih'.1).mono (by omega) fun _ => directed_directed _ _ _ _,
      (ih'.2.comp ih.2).mono (by omega) fun _ => directed_directed _ _ _ _⟩

theorem allowsWiring_twoSided (n : ℕ) : (twoSidedAccess n).AllowsWiring := by
  intro δ c a b pos arity ha hb _
  have : n + 1 + n ≤ c := arity ()
  have oracle : IsStage (twoSidedAccess n) δ (fun g => directed g g) _ _ := isStage_directed (π := fun g => g)
    (computes_iff.2 (.query (A := twoSidedAccess n) (hasUnitaryOracles_permutationAccess .twoSided n) ())) fun _ => true
  obtain ⟨forward_a, backward_a⟩ := isStage_twoSided ha
  obtain ⟨forward_b, backward_b⟩ := isStage_twoSided hb
  have stages : IsStage (twoSidedAccess n) δ (fun g => directed (a * g * b) (a * g * b)) _ _ :=
    (backward_b.comp (forward_a.comp (oracle.comp (backward_a.comp forward_b)))).mono le_rfl fun g z => by
      simp only [directed_directed, one_mul, mul_one, mul_assoc]
  have output : IsProj (Fin.tail : Block (n + 1) → Block n) := .pi fun _ => IsProj.apply _
  have computes := stages (.of_hasCirc (s := 0) output.hasCirc)
  refine (computes_iff.1 (computes.mono (by simp [overhead]; omega) le_rfl)).congr fun g => ?_
  simp only [directed, Fin.tail_cons, bothWays]

end Wiring

theorem allowsWiring_permutationAccess : ∀ sides n, (permutationAccess sides n).AllowsWiring
  | .forwardOnly => Wiring.allowsWiring_forward
  | .twoSided => Wiring.allowsWiring_twoSided

end TwoWeak
