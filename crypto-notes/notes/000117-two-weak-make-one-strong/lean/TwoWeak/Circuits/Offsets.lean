import TwoWeak.Circuits.Asymptotics
import TwoWeak.Circuits.Ciphers

/-!
# A non-uniform distinguisher can choose the offsets itself

XORing in a fixed offset takes a gate for each bit.
-/

noncomputable section
namespace TwoWeak
open Equiv Shared Shared.Quantum
open Complexity (HasCirc IsProj)

section Concrete
variable {Name G : Type} {A : Access Name G} {sides : Sides} {n ℓ s Q : ℕ}

theorem Access.Computes.add_offset {a : ℕ} (read : Fin n → Fin a) (u : Block n) :
    A.Computes 0 (fun _ (x : Block a) => x ∘ read + u) (172 * n) 0 :=
  (of_hasCirc (HasCirc.pi_const fun i =>
    HasCirc.boolOp (s := 0) (t := 0) (· + ·) (IsProj.apply (read i)).hasCirc (IsProj.const (u i)).hasCirc)).mono
      (by simp; omega) le_rfl

theorem isWord_addRight (sides : Sides) (u : Block n) : (permutationAccess sides n).IsWord 0 (86 * n + 1) (Equiv.addRight u) := by
  cases sides
  · exact .member (Nat.succ_pos _) (fun _ => show n + n ≤ _ by omega) fun _ =>
      Access.computes_iff.1 ((Access.Computes.add_offset id u).mono (by omega) le_rfl)
  · refine .member (Nat.succ_pos _) (fun _ => show n + 1 + n ≤ _ by omega) fun _ =>
      (Access.computes_iff.1 ((Access.Computes.add_offset Fin.succ u).mono (by omega) le_rfl)).congr fun _ => ?_
    exact congrArg (onQubits ∘ standardOracle) (funext fun z => (ite_self _).symm)

theorem Access.IsTest.withOffsets {p} (h : (permutationAccess sides n).IsTest s Q p) (u u' : Block n) :
    (permutationAccess sides n).IsTest (s + Q * (overhead * (86 * n + 1))) (2 * Q) fun π => p (withOffsets u u' π) := by
  have same : Equiv.addLeft u' = Equiv.addRight u' := Equiv.ext (add_comm u')
  simp only [TwoWeak.withOffsets, same]
  exact (h.wire (allowsWiring_permutationAccess sides n) (isWord_addRight sides u') (isWord_addRight sides u)).isTest

theorem Access.IsTest.withOffset {p} (h : (functionAccess n ℓ).IsTest s Q p) (u : Block n) :
    (functionAccess n ℓ).IsTest (s + Q * (345 * n + 1)) (Q * 1) fun f => p (withOffset u f) :=
  have oracle : (functionAccess n ℓ).Computes 0 (fun f => f) 1 1 :=
    computes_iff.2 (.query (hasUnitaryOracles_functionAccess n ℓ) ())
  (h.substitute fun _ => computes_iff.1 ((oracle.comp (.add_offset id u)).mono (by simp; omega) le_rfl)).isTest

end Concrete

variable {n ℓ : ℕ → ℕ} {sides : Sides}

/-- The two offsets may have any joint distribution. -/
theorem IsEfficientTest.law_withOffsets_nonUniform {p}
    (h : IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform p) (hn : PolyBounded n)
    (offsets : ∀ κ, Law (Block (n κ) × Block (n κ))) :
    IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform
      fun κ π => (offsets κ).ex fun u => p κ (withOffsets u.1 u.2 π) :=
  let ⟨s, _, test⟩ := h
  ⟨fun κ => s κ + s κ * (overhead * (86 * n κ + 1)) + 2 * s κ, by fun_prop, fun κ =>
    .ex _ fun u _ => ((test κ).withOffsets u.1 u.2).mono (Nat.le_add_right ..) (Nat.le_add_left ..)⟩

theorem IsEfficientTest.withOffsets_nonUniform {p} (h : IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform p)
    (hn : PolyBounded n) (u u' : ∀ κ, Block (n κ)) :
    IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform fun κ π => p κ (withOffsets (u κ) (u' κ) π) :=
  h.law_withOffsets_nonUniform hn fun κ => .pure (u κ, u' κ)

theorem IsEfficientTest.ex_withOffsets_nonUniform {p} (h : IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform p)
    (hn : PolyBounded n) : IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform
      fun κ π => (unif (Block (n κ) × Block (n κ))).ex fun u => p κ (withOffsets u.1 u.2 π) :=
  h.law_withOffsets_nonUniform hn _

theorem IsEfficientTest.ex_withOffset_nonUniform {p} (h : IsEfficientTest (fun κ => functionAccess (n κ) (ℓ κ)) .nonUniform p)
    (hn : PolyBounded n) : IsEfficientTest (fun κ => functionAccess (n κ) (ℓ κ)) .nonUniform
      fun κ f => (unif (Block (n κ))).ex fun u => p κ (withOffset u f) :=
  let ⟨s, _, test⟩ := h
  ⟨fun κ => s κ + s κ * (345 * n κ + 1), by fun_prop, fun κ => .ex _ fun u _ => ((test κ).withOffset u).mono le_rfl (by simp)⟩

end TwoWeak
