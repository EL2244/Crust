import Vrf.Symmetric.Keys.Witness.Owners
import Vrf.Math.Asked
/-! # One quantum query on two calls -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Witness
open Common hiding right
open Classical Vrf.Core Qrom Function
open Vrf.Math (F2)
open Keys.Witness (deutsch)
variable {Q : Type} {R : Q → Type}

/-- Deutsch's algorithm on one bit of the answer to each of two calls. It says yes if the bits are equal. -/
def sums (c : Fin 2 → Q) (φ : ∀ i, R (c i) → F2) : Prog Q R Prop := (· = 0) <$> deutsch fun i => φ i <$> call (c i)
/-- It is one query in one layer. If both calls count, it is not played with one classical call, and neither with no layer nor with
routines that make no counted call. -/
def Sums : Prop := ∀ (Q : Type) (R : Q → Type) (a o : Q → Bool) c (φ : ∀ i, R (c i) → F2),
  ((∀ i, a (c i)) → Counted a o 1 1 1 0 (sums c φ)) ∧ ((∀ x, Nonempty (R x)) → c 0 ≠ c 1 → (∀ i, o (c i) ∧ Surjective (φ i)) →
    ∀ j q d, j = 0 ∨ d = 0 → ¬ Counted a o j q d 1 (sums c φ))
theorem calls_sums {m : Q → Bool} {c} {φ : ∀ i, R (c i) → F2} (h : ∀ i, m (c i) = false) : Law.Calls m (sums c φ) 0 :=
  Law.calls_map.2 <| by
    unfold deutsch
    induction Quantum.Wit.deutsch.shadow () with
    | ret a => trivial
    | draw p k ih => exact fun b _ => ih b
    | ask i k ih => exact ⟨(congrArg Bool.toNat (h i)).le, fun r => Law.calls_mono (ih _) (Nat.zero_le _)⟩
theorem calls_idle {S : Quantum.Regs} {α : Type} {t : Quantum.Tree S Q R α} {a o q d n} (c : t.Caps o (Reads a o · 0) q d n) (ψ) :
    Law.Calls o (t.shadow ψ) n := by
  induction t generalizing q d n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) ψ
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r) ψ⟩
  | act m op k ih => exact fun i _ => ih i (c.2 i) _
  | layer l f k ih =>
    exact Hop.calls_le (Law.calls_map.2 (Asked.calls_each fun _ => (c.1 _).calls)) (fun _ => ih c.2.2.2 _) (Nat.zero_add n).le
theorem sums_holds : Sums := fun Q R a o c φ => by
  refine ⟨fun h => (((closed _ _ _ _ _ _).2 _ _ _ _ Qrom.Witness.oneQuery.1).2.2.2 _ _ _ a o 1 fun i =>
    by exact ⟨h i, Bool.toNat_le _, fun _ => trivial⟩).map _, fun ne d k j q l z C => ?_⟩
  obtain ⟨p, cp, s⟩ : ∃ p', Law.Calls o p' 1 ∧ (sums c φ).Same p' := by
    rcases z with rfl | rfl
    exacts [let ⟨B, m, e⟩ := C; ⟨_, calls_idle (m.2 ()) B.start, e⟩, Qrom.Witness.no_layer C]
  let g : Table R := fun x => (ne x).some
  choose r hr using fun i => (k i).2 (φ i (g (c i)) + 1)
  have f (t : Table R) : fixed t (sums c φ) = .pure (φ 0 (t (c 0)) + φ 1 (t (c 1)) = 0) := by
    rw [sums, Hop.fixed_map, Keys.Witness.fixed_deutsch t (v := fun i => φ i (t (c i))) fun _ => rfl, PMF.pure_map]
  obtain ⟨i, x, hx, hx'⟩ := Keys.Witness.misses (g := g) (fun i => update g (c i) (r i))
    (fun i x h => update_of_ne (fun e => h (e ▸ (k i).1)) ..) (fun x => by
      by_cases e : x = c 0
      exacts [⟨1, update_of_ne (e ▸ d) ..⟩, ⟨0, update_of_ne e ..⟩]) cp
  rw [← s.fixed_eq, f, PMF.mem_support_pure_iff] at hx hx'
  have two (u v : F2) : ((u + v = 0) ≠ (u + 1 + v = 0)) ∧ (u + v = 0) ≠ (u + (v + 1) = 0) := by
    simp only [ne_eq, eq_iff_iff]; revert u v; decide
  revert hx'
  refine Fin.forall_fin_two (p := fun i => x = (φ 0 (update g (c i) (r i) (c 0)) + φ 1 (update g (c i) (r i) (c 1)) = 0) → False).2 ⟨?_, ?_⟩ i
  · rw [update_self, update_of_ne d.symm, hr, hx]; exact (two ..).1
  · rw [update_self, update_of_ne d, hr, hx]; exact (two ..).2
end Vrf.Symmetric.Ideal.Witness
