import Shared.ProofSystems.Frege.Basic
import Shared.ProofSystems.Derivation.Basic
/-!
# A complete Frege system

Shoenfield's five rules for ¬ and ∨, with axioms that define any further connectives, are implicationally complete
(`shoenfield_complete`). So statements about all complete systems are not vacuous. The proof is Kalmár's: once the values of
the variables are assumed, the system evaluates every formula, and cuts then remove the assumptions.
-/
namespace ProofSystems.Frege
open Formula

local infixr:65 " ⋎ " => Formula.or
local prefix:max "∼" => Formula.not

namespace Shoenfield

abbrev p : Formula Nat := var 0
abbrev q : Formula Nat := var 1
abbrev r : Formula Nat := var 2

/-- A rule whose soundness is checked automatically. -/
def rule (premises : List (Formula Nat)) (conclusion : Formula Nat)
    (sound : Entails premises conclusion := by intro x; simp [eval] <;> grind) : Rule := ⟨premises, conclusion, sound⟩

/-- Excluded middle, expansion, contraction, associativity and cut. -/
def core : System :=
  [rule [] (∼p ⋎ p), rule [p] (q ⋎ p), rule [p ⋎ p] p, rule [p ⋎ q ⋎ r] ((p ⋎ q) ⋎ r), rule [p ⋎ q, ∼p ⋎ r] (q ⋎ r)]

/-- The clauses that define a connective other than ¬ and ∨. -/
def defining : Connective → System
  | .not | .or => []
  | .const true => [rule [] (const true)]
  | .const false => [rule [] ∼(const false)]
  | .and => [rule [] (∼(p.and q) ⋎ p), rule [] (∼(p.and q) ⋎ q), rule [] (∼p ⋎ ∼q ⋎ p.and q)]
  | .imp => [rule [] (p ⋎ p.imp q), rule [] (∼q ⋎ p.imp q), rule [] (∼(p.imp q) ⋎ ∼p ⋎ q)]

end Shoenfield

/-- Shoenfield's system for a set of connectives that includes ¬ and ∨. -/
def shoenfield (basis : List Connective) : System := Shoenfield.core ++ basis.flatMap Shoenfield.defining

namespace Shoenfield

/-- The set of formulas `T` is closed under the rules. -/
def Closed (basis : List Connective) (T : Formula Nat → Prop) : Prop :=
  ∀ R ∈ shoenfield basis, ∀ σ, (∀ A ∈ R.premises, T (A.subst σ)) → T (R.conclusion.subst σ)

namespace Closed
variable {basis : List Connective} {T : Formula Nat → Prop} (hT : Closed basis T) {A B C K : Formula Nat}
include hT

theorem by_core (i : Fin 5) (A B C) (h : ∀ D ∈ (core.get i).premises, T (D.subst ([A, B].getD · C))) :
    T ((core.get i).conclusion.subst ([A, B].getD · C)) :=
  hT _ (List.mem_append_left _ (List.get_mem ..)) _ h

theorem by_defining {c} (hc : c ∈ basis) (i : Nat) (A B) (hi : i < (defining c).length := by decide)
    (h : (defining c)[i].premises = [] := by rfl) : T ((defining c)[i].conclusion.subst ([A].getD · B)) :=
  hT _ (List.mem_append_right _ (List.mem_flatMap_of_mem hc (List.getElem_mem hi))) _ (by simp [h])

theorem em (A) : T (∼A ⋎ A) := hT.by_core 0 A A A nofun
theorem expand (B) (h : T A) : T (B ⋎ A) := hT.by_core 1 A B B (List.forall_mem_singleton.2 h)
theorem contract (h : T (A ⋎ A)) : T A := hT.by_core 2 A A A (List.forall_mem_singleton.2 h)
theorem assoc (h : T (A ⋎ B ⋎ C)) : T ((A ⋎ B) ⋎ C) := hT.by_core 3 A B C (List.forall_mem_singleton.2 h)
theorem cut (h : T (A ⋎ B)) (h' : T (∼A ⋎ C)) : T (B ⋎ C) :=
  hT.by_core 4 A B C (List.forall_mem_cons.2 ⟨h, List.forall_mem_singleton.2 h'⟩)

theorem comm (h : T (A ⋎ B)) : T (B ⋎ A) := hT.cut h (hT.em A)
theorem rotate (h : T (A ⋎ B ⋎ C)) : T (C ⋎ A ⋎ B) := hT.comm (hT.assoc h)
theorem absorb (h : T (K ⋎ B ⋎ K)) : T (K ⋎ B) := hT.comm (hT.contract (hT.assoc (hT.expand B h)))

/-! Read `K ⋎ A` as "`A` holds under the assumption that `K` is false". -/

theorem mp (hA : T (K ⋎ A)) (h : T (K ⋎ ∼A ⋎ B)) : T (K ⋎ B) :=
  hT.absorb (hT.cut (hT.comm hA) (hT.rotate (hT.rotate h)))

theorem syllogism (hA : T (K ⋎ ∼A)) (h : T (K ⋎ A ⋎ B)) : T (K ⋎ B) :=
  hT.absorb (hT.comm (hT.cut (hT.rotate (hT.rotate h)) (hT.comm hA)))

/-- Kalmár's lemma: from the values of its variables, the system derives the value of a formula. -/
theorem evaluate (x : Nat → Bool) (hA : A.Over basis) (hx : ∀ v ∈ A.vars, T (K ⋎ cond (x v) (var v) ∼(var v))) :
    T (K ⋎ cond (A.eval x) A ∼A) := by
  induction A with
  | var v => exact hx v (.head _)
  | const b => cases b <;> exact hT.expand K (hT.by_defining hA 0 K K)
  | not A ih =>
    have a := ih hA.2 hx
    rw [eval]
    generalize A.eval x = u at a
    cases u
    · exact a
    · exact hT.mp a (hT.expand K (hT.comm (hT.em ∼A)))
  | and A B ihA ihB =>
    rw [vars, List.forall_mem_append] at hx
    have a := ihA hA.2.1 hx.1
    have b := ihB hA.2.2 hx.2
    rw [eval]
    generalize A.eval x = u, B.eval x = w at a b
    cases u
    · exact hT.syllogism a (hT.expand K (hT.comm (hT.by_defining hA.1 0 A B)))
    cases w
    · exact hT.syllogism b (hT.expand K (hT.comm (hT.by_defining hA.1 1 A B)))
    · exact hT.mp b (hT.mp a (hT.expand K (hT.by_defining hA.1 2 A B)))
  | or A B ihA ihB =>
    rw [vars, List.forall_mem_append] at hx
    have a := ihA hA.2.1 hx.1
    have b := ihB hA.2.2 hx.2
    rw [eval]
    generalize A.eval x = u, B.eval x = w at a b
    cases u
    · cases w
      · exact hT.syllogism b (hT.syllogism a (hT.expand K (hT.rotate (hT.rotate (hT.em (A ⋎ B))))))
      · exact hT.mp b (hT.expand K (hT.rotate (hT.expand A (hT.comm (hT.em B)))))
    · exact hT.mp a (hT.expand K (hT.rotate (hT.rotate (hT.expand B (hT.em A)))))
  | imp A B ihA ihB =>
    rw [vars, List.forall_mem_append] at hx
    have a := ihA hA.2.1 hx.1
    have b := ihB hA.2.2 hx.2
    rw [eval]
    generalize A.eval x = u, B.eval x = w at a b
    cases u
    · exact hT.syllogism a (hT.expand K (hT.by_defining hA.1 0 A B))
    cases w
    · exact hT.syllogism b (hT.mp a (hT.expand K (hT.rotate (hT.rotate (hT.by_defining hA.1 2 A B)))))
    · exact hT.mp b (hT.expand K (hT.by_defining hA.1 1 A B))

/-- A formula that can be derived whenever the variables `vs` have values can be derived outright. -/
theorem by_cases (vs : List Nat) (h : ∀ K, (∀ v ∈ vs, ∃ b, T (K ⋎ cond b (var v) ∼(var v))) → T (K ⋎ A)) : T A := by
  induction vs with
  | nil => exact hT.contract (h A nofun)
  | cons v vs ih =>
    refine ih fun K hK => ?_
    have branch L b (hL : T (cond b (var v) ∼(var v) ⋎ L)) : T (L ⋎ K ⋎ A) :=
      hT.rotate <| hT.rotate <| hT.comm <| h (L ⋎ K) <| List.forall_mem_cons.2
        ⟨⟨b, hT.assoc (hT.rotate (hT.expand K hL))⟩, fun u hu => (hK u hu).imp fun _ h => hT.assoc (hT.expand L h)⟩
    exact hT.contract (hT.cut (branch (var v) false (hT.em _)) (branch ∼(var v) true (hT.comm (hT.em _))))

theorem of_entails {Γ : List (Formula Nat)} (hover : ∀ B ∈ A :: Γ, B.Over basis) (hΓ : ∀ B ∈ Γ, T B) (h : Entails Γ A) :
    T A := by
  classical
  refine hT.by_cases ((A :: Γ).flatMap vars) fun K hK => ?_
  obtain ⟨x, hx⟩ : ∃ x : Nat → Bool, ∀ v ∈ (A :: Γ).flatMap vars, T (K ⋎ cond (x v) (var v) ∼(var v)) :=
    ⟨fun v => decide (T (K ⋎ var v)), fun v hv => by obtain ⟨b, hb⟩ := hK v hv; cases b <;> grind⟩
  have value B (hB : B ∈ A :: Γ) := hT.evaluate (K := K) x (hover B hB) fun v hv => hx v (List.mem_flatMap_of_mem hB hv)
  by_cases hfalse : ∃ B ∈ Γ, B.eval x = false
  · obtain ⟨B, hB, hfalse⟩ := hfalse
    exact hT.syllogism (A := B) (by simpa [hfalse] using value B (.tail _ hB))
      (hT.expand K (hT.comm (hT.expand A (hΓ B hB))))
  · simpa [h x (by simpa using hfalse)] using value A (.head _)

end Closed

/-- Replace by a variable every subformula whose connective is not in `basis`. -/
def confine (basis : List Connective) : Formula Nat → Formula Nat
  | .var v => var v
  | .const b => if .const b ∈ basis then const b else p
  | .not A => if .not ∈ basis then (confine basis A).not else p
  | .and A B => if .and ∈ basis then (confine basis A).and (confine basis B) else p
  | .or A B => if .or ∈ basis then (confine basis A).or (confine basis B) else p
  | .imp A B => if .imp ∈ basis then (confine basis A).imp (confine basis B) else p

theorem over_confine (basis) (A : Formula Nat) : (confine basis A).Over basis := by
  fun_induction confine basis A <;> simp_all [Over]

theorem confine_subst {basis} {A : Formula Nat} (h : A.Over basis) (σ : Nat → Formula Nat) :
    confine basis (A.subst σ) = A.subst fun v => confine basis (σ v) := by
  induction A <;> simp_all [Over, confine, subst]

theorem confine_eq {basis} {A : Formula Nat} (h : A.Over basis) : confine basis A = A := by
  simpa [confine] using confine_subst h var

end Shoenfield

open Shoenfield in
/-- **Shoenfield's system is implicationally complete.** -/
theorem shoenfield_complete {basis : List Connective} (hnot : .not ∈ basis) (hor : .or ∈ basis) :
    (shoenfield basis).Complete basis := by
  have rules_over : ∀ R ∈ shoenfield basis, ∀ A ∈ R.conclusion :: R.premises, A.Over basis := by
    rw [shoenfield, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨by simp [core, rule, Over, hnot, hor], fun c hc => ?_⟩
    rcases c with (_ | _) | _ | _ | _ | _ <;> simp [defining, rule, Over, hnot, hor, hc]
  refine ⟨hnot, hor, rules_over, fun Γ A hover h => ?_⟩
  have closed : Closed basis (Derivable ((shoenfield basis).Infers (· ∈ Γ))) :=
    fun R hR σ h => .infer (.rule σ hR) (List.forall_mem_map.2 h)
  obtain ⟨lines, hd, hA⟩ := closed.of_entails hover (fun B hB => .infer (.hypothesis hB) nofun) h
  -- Remove the connectives that the derivation may have used without need.
  refine ⟨lines.map (confine basis), hd.map _ fun ps B infer => ?_,
    List.mem_map.2 ⟨A, hA, confine_eq (hover A (.head _))⟩, List.forall_mem_map.2 fun B _ => over_confine basis B⟩
  cases infer with
  | hypothesis hB => exact ⟨[], .hypothesis (by rwa [confine_eq (hover B (.tail _ hB))]), by simp⟩
  | @rule R σ hR =>
    rw [confine_subst (rules_over R hR _ (.head _)), List.map_map,
      List.map_congr_left (f := confine basis ∘ subst σ) fun B hB => confine_subst (rules_over R hR B (.tail _ hB)) σ]
    exact ⟨_, .rule _ hR, List.Subset.refl _⟩

end ProofSystems.Frege
