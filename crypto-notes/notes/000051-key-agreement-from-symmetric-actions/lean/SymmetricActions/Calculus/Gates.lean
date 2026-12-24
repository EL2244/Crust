import SymmetricActions.Calculus.Derivation
import SymmetricActions.Clusters
import Shared.Complexity.Math.F2

/-! # Building formulas (Definition 8.1)

A gate is a system of linear equations whose variables are the secrets of other formulas. What a formula carries is a
subspace. A conjunction carries the intersection of the subspaces of its inputs, and a disjunction carries their sum. -/

noncomputable section
namespace SymmetricActions
open Complexity

namespace Formula
section Meaning
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module F2 M] {J : Claim n → Submodule F2 M} {s t : M} {A B : Formula n}
  {ι κ : Type} [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] {Z : ι → Formula n}

theorem Carries.zero : A.Carries J 0 :=
  ⟨0, fun _ _ => List.sum_eq_zero (List.forall_mem_map.2 fun _ _ => rfl), rfl, fun _ _ => zero_mem _⟩

theorem Carries.add (hs : A.Carries J s) (ht : A.Carries J t) : A.Carries J (s + t) := by
  obtain ⟨c, hc, rfl, held⟩ := hs
  obtain ⟨c', hc', rfl, held'⟩ := ht
  exact ⟨fun x => c x + c' x, fun q hq => by rw [List.sum_map_add, hc q hq, hc' q hq, add_zero], rfl,
    fun _ _ => add_mem (held _ _) (held' _ _)⟩

/-- All that a formula carries. -/
def carried (A : Formula n) (J : Claim n → Submodule F2 M) : Submodule F2 M := AddSubgroup.toZModSubmodule 2
  { carrier := {s | A.Carries J s}
    zero_mem' := Carries.zero
    add_mem' := Carries.add
    neg_mem' h := by rwa [ZModModule.neg_eq_self] }

theorem Carries.sum {ι : Type} {I : Finset ι} {t : ι → M} (h : ∀ i ∈ I, A.Carries J (t i)) : A.Carries J (∑ i ∈ I, t i) :=
  Submodule.sum_mem (A.carried J) h

@[simp] theorem carries_claim {ρ : Claim n} : (claim ρ).Carries J s ↔ s ∈ J ρ := by
  classical
  constructor
  · rintro ⟨c, hc, rfl, held⟩
    have sum : c .secret + c (.nil, some ρ) = 0 := by simpa using hc _ (List.mem_singleton_self _)
    exact eq_neg_of_add_eq_zero_left sum ▸ neg_mem (held _ _)
  · refine fun h => ⟨fun x => if x.2 = none ∨ x.2 = some ρ then s else 0, ?_, by simp [Var.secret], fun _ τ => ?_⟩
    · simp [IsSharing, claim, Var.secret, ZModModule.add_self]
    · by_cases eq : τ = ρ <;> simp [eq, h]

/-- The variables of input `i` have names that begin with `i`. -/
def under (i : ι) (x : Var n) : Var n := (.node (enc i) x.1, x.2)

/-- The gate whose inputs `t i` and secret `s` satisfy `∑ i, coef k i • t i = target k • s` for every `k`, applied to the
formulas `Z i`. -/
def gate (coef : κ → ι → F2) (target : κ → F2) (Z : ι → Formula n) : Formula n :=
  ((allOf κ).map fun k => ((allOf ι).flatMap fun i => if coef k i = 1 then [under i .secret] else []) ++
    if target k = 1 then [.secret] else []) ++ (allOf ι).flatMap fun i => (Z i).map fun q => q.map (under i)

theorem isSharing_gate {coef : κ → ι → F2} {target : κ → F2} {c : Var n → M} :
    (gate coef target Z).IsSharing c ↔
      (∀ k, ∑ i, coef k i • c (under i .secret) = target k • c .secret) ∧ ∀ i, (Z i).IsSharing (c ∘ under i) := by
  have one (b : F2) (x : Var n) : ((if b = 1 then [x] else []).map c).sum = b • c x := by
    obtain rfl | rfl := F2.eq_zero_or_one b <;> simp
  have many (f : ι → List (Var n)) : (((allOf ι).flatMap f).map c).sum = ∑ i, ((f i).map c).sum := by
    rw [← sum_map_sorted, ← allOf_eq]
    induction allOf ι <;> simp [*]
  have cancel (x y : M) : x + y = 0 ↔ x = y := by rw [← ZModModule.sub_eq_add, sub_eq_zero]
  simp only [IsSharing, gate, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, mem_allOf,
    true_implies, List.map_append, List.sum_append, many, one, cancel, List.map_map]

theorem carries_gate {coef : κ → ι → F2} {target : κ → F2} :
    (gate coef target Z).Carries J s ↔
      ∃ t : ι → M, (∀ k, ∑ i, coef k i • t i = target k • s) ∧ ∀ i, (Z i).Carries J (t i) := by
  constructor
  · rintro ⟨c, hc, rfl, held⟩
    rw [isSharing_gate] at hc
    exact ⟨_, hc.1, fun i => ⟨_, hc.2 i, rfl, fun _ _ => held _ _⟩⟩
  · rintro ⟨t, ht, inputs⟩
    choose c sharing secret held using inputs
    let whole : Var n → M
      | (.nil, none) => s
      | (.nil, some _) => 0
      | (.node l name, ρ) => ∑ i, if enc i = l then c i (name, ρ) else 0
    have part (i : ι) (x : Var n) : whole (under i x) = c i x := by
      classical simp [whole, under, enc_injective.eq_iff]
    refine ⟨whole, isSharing_gate.2 ⟨by simp only [part, secret]; exact ht, fun i => ?_⟩, rfl, ?_⟩
    · simpa only [Function.comp_def, part] using sharing i
    · rintro (_ | ⟨l, name⟩) ρ
      · exact zero_mem _
      · exact Submodule.sum_mem _ fun i _ => by split; exacts [held _ _ _, zero_mem _]

open Classical in
/-- Under a conjunction, every input carries the secret. -/
def all (Z : ι → Formula n) : Formula n := gate (fun k i : ι => if i = k then 1 else 0) (fun _ => 1) Z

/-- Under a disjunction, the inputs carry shares that add up to the secret. -/
def any (Z : ι → Formula n) : Formula n := gate (fun (_ : Unit) _ => 1) (fun _ => 1) Z

def and (A B : Formula n) : Formula n := all fun b : Bool => cond b A B
def or (A B : Formula n) : Formula n := any fun b : Bool => cond b A B

@[simp] theorem carries_all : (all Z).Carries J s ↔ ∀ i, (Z i).Carries J s := by
  classical
  simp only [all, carries_gate, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact ⟨fun ⟨t, eq, h⟩ i => eq i ▸ h i, fun h => ⟨_, fun _ => rfl, h⟩⟩

theorem carries_any : (any Z).Carries J s ↔ ∃ t : ι → M, ∑ i, t i = s ∧ ∀ i, (Z i).Carries J (t i) := by
  simp [any, carries_gate]

theorem Carries.any (i : ι) (h : (Z i).Carries J s) : (any Z).Carries J s := by
  classical
  exact carries_any.2 ⟨fun j => if j = i then s else 0, by simp, fun j => by by_cases eq : j = i <;> simp [eq, h, zero]⟩

@[simp] theorem carries_and : (and A B).Carries J s ↔ A.Carries J s ∧ B.Carries J s := by simp [and, and_comm]

end Meaning

/-! ## Writing formulas down in polynomial time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {ι κ : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] {Z : ∀ a, ι a → Formula (n a)} {A B : ∀ a, Formula (n a)} {ρ : ∀ a, Claim (n a)}

@[ptime] theorem ptime_secret : PTime e fun a => (Var.secret : Var (n a)) := PTime.pair (.const _) .none

@[ptime] theorem ptime_claim (h : PTime e ρ) : PTime e fun a => claim (ρ a) := by
  unfold claim
  ptime

theorem ptime_of_claim (h : PTime e fun a => claim (ρ a)) : PTime e ρ := (PTree.fst h).snd.fst.snd.fst

@[ptime] theorem ptime_under {i : ∀ a, ι a} {x : ∀ a, Var (n a)} (hi : PTime e i) (hx : PTime e x) :
    PTime e fun a => under (i a) (x a) := PTree.node (PTree.node hi hx.fst) hx.snd

theorem ptime_gate {coef : ∀ a, κ a → ι a → F2} {target : ∀ a, κ a → F2} (hι : Listed e ι) (hκ : Listed e κ)
    (hc : PTime e coef) (ht : PTime e target) (hZ : PTime e Z) : PTime e fun a => gate (coef a) (target a) (Z a) := by
  unfold gate
  ptime

@[ptime] theorem ptime_all (hι : Listed e ι) (hZ : PTime (ext e ι) fun p => Z p.1 p.2) : PTime e fun a => all (Z a) :=
  ptime_gate hι hι (by ptime) (by ptime) (.lam hι hZ)

@[ptime] theorem ptime_any (hι : Listed e ι) (hZ : PTime (ext e ι) fun p => Z p.1 p.2) : PTime e fun a => any (Z a) :=
  ptime_gate (κ := fun _ => Unit) hι (.const _) (by ptime) (by ptime) (.lam hι hZ)

@[ptime] theorem ptime_and (hA : PTime e A) (hB : PTime e B) : PTime e fun a => and (A a) (B a) := by
  unfold and
  ptime

@[ptime] theorem ptime_or (hA : PTime e A) (hB : PTime e B) : PTime e fun a => or (A a) (B a) := by
  unfold or
  ptime

attribute [irreducible] gate

end Formula

scoped infixr:65 " ⋏ " => Formula.and
scoped infixr:62 " ⋎ " => Formula.or
scoped notation3 "⋀ " (...) ", " r:60:(scoped Z => Formula.all Z) => r
scoped notation3 "⋁ " (...) ", " r:60:(scoped Z => Formula.any Z) => r

end SymmetricActions
