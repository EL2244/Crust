import EKEX.Sessions.Quantum.Programs
import Shared.Quantum.Circuits.Measuring
import Shared.Complexity.Circuit.Bool

/-! # Deferring measurements

A procedure that measures along the way is described by its probability of accepting, as a function of the state in which
it starts. Copying each measured qubit to a fresh one turns it into a circuit that measures only at the end. -/

noncomputable section
namespace EKEX.Watching
open Complexity Function Matrix Shared.Quantum
variable {G : GateSet} {a q s : ℕ} {B S : Type} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

theorem embedKet_ket (e : S ↪ B) (b : B → Bool) (v : S → Bool) : embedKet e b (ket v) = ket (overwrite e v b) := by
  funext z
  have := eq_overwrite_iff e v z b
  simp only [embedKet, ket_apply]
  split_ifs <;> first | rfl | tauto

theorem xorOracle_fresh (f : (B → Bool) → S → Bool) (ψ : Ket (B → Bool)) :
    xorOracle f *ᵥ sideBySide ψ zeros = fun z => ψ (z ∘ Sum.inl) * ket (f (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
  have twice : Involutive fun z : B ⊕ S → Bool => Sum.elim (z ∘ Sum.inl) fun k => xor (z (.inr k)) (f (z ∘ Sum.inl) k) :=
    fun z => funext fun r => by cases r <;> simp
  rw [xorOracle, basisMap_mulVec_of_involutive twice]
  refine funext fun z => congrArg (ψ (z ∘ Sum.inl) * ·) ?_
  rw [zeros, ket_apply, ket_apply]
  exact if_congr (by simp [funext_iff]) rfl rfl

/-- A circuit with `q` queries and `s` other gates and fresh qubits accepts the state `ψ` with probability `p H ψ`. -/
def Realizes (G : GateSet) (a : ℕ) (p : Hash → Ket (B → Bool) → ℝ) (q s : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (e : B ↪ R) (U : Hash → (Block → ℝ) → Op (R → Bool)) (g : ℕ) (out : R),
    Program G a U q g ∧ g + Fintype.card R ≤ s + Fintype.card B ∧
      ∀ H ψ, p H ψ = outcomeProb (U H 1 *ᵥ embedKet e (fun _ => false) ψ) fun z => z out

namespace Realizes
variable {p : Hash → Ket (B → Bool) → ℝ}

theorem at_zero (h : Realizes G a p q s) (H : Hash) : p H 0 = 0 := by
  obtain ⟨R, _, _, e, U, g, out, -, -, same⟩ := h
  have : embedKet e (fun _ => false) 0 = 0 := funext fun _ => by simp [embedKet]
  simp [same, this, outcomeProb]

theorem read (out : B) : Realizes G a (fun _ ψ => outcomeProb ψ fun z : B → Bool => z out) 0 0 :=
  ⟨B, inferInstance, inferInstance, .refl B, _, 0, out, .gates (.one (d := 0)), le_rfl, fun _ ψ => by
    rw [one_mulVec]
    exact (outcomeProb_embedKet (.refl B) _ ψ fun z => z out).symm⟩

theorem after {V : Hash → (Block → ℝ) → Op (B → Bool)} {q' g' : ℕ} (h : Realizes G a p q s) (hV : Program G a V q' g') :
    Realizes G a (fun H ψ => p H (V H 1 *ᵥ ψ)) (q' + q) (g' + s) := by
  obtain ⟨R, _, _, e, U, g, out, hU, size, same⟩ := h
  refine ⟨R, inferInstance, inferInstance, e, _, _, out, (hV.embed e).andThen hU, by omega, fun H ψ => ?_⟩
  rw [← mulVec_mulVec, onWires_mulVec_embedKet]
  exact same H _

/-- Start with fresh qubits. -/
theorem fresh {p : Hash → Ket (B ⊕ S → Bool) → ℝ} (h : Realizes G a p q s) :
    Realizes G a (fun H ψ => p H (sideBySide ψ zeros)) q (s + Fintype.card S) := by
  obtain ⟨R, _, _, e, U, g, out, hU, size, same⟩ := h
  refine ⟨R, inferInstance, inferInstance, Embedding.inl.trans e, U, g, out, hU, by rw [Fintype.card_sum] at size; omega,
    fun H ψ => (same H _).trans (congrArg (fun χ => outcomeProb (U H 1 *ᵥ χ) fun z => z out) (funext fun z => ?_))⟩
  have blank : (∀ r, r ∉ Set.range (Embedding.inl.trans e) → z r = false) ↔
      (∀ r, r ∉ Set.range e → z r = false) ∧ (z ∘ e) ∘ Sum.inr = fun _ => false := by
    refine ⟨fun h => ⟨fun r hr => h r fun ⟨b, hb⟩ => hr ⟨_, hb⟩,
      funext fun k => h _ fun ⟨b, hb⟩ => Sum.inl_ne_inr (e.injective hb)⟩, fun h r hr => ?_⟩
    by_cases used : r ∈ Set.range e
    · obtain ⟨b | k, rfl⟩ := used
      exacts [(hr ⟨b, rfl⟩).elim, congrFun h.2 k]
    · exact h.1 r used
  unfold embedKet
  by_cases outside : ∀ r, r ∉ Set.range e → z r = false
  · rw [ite_eq_left outside, sideBySide, zeros, ket_apply]
    by_cases inside : (z ∘ e) ∘ Sum.inr = fun _ => false
    · rw [ite_eq_left inside, ite_eq_left (blank.2 ⟨outside, inside⟩), mul_one]; rfl
    · rw [ite_eq_right inside, ite_eq_right fun h => inside (blank.1 h).2, mul_zero]
  · rw [ite_eq_right outside, ite_eq_right fun h => outside (blank.1 h).1]

/-- Qubits that are never touched again are as good as measured. -/
theorem discard (S : Type) [Fintype S] [DecidableEq S] (h : Realizes G a p q s) :
    Realizes G a (fun H (ψ : Ket (B ⊕ S → Bool)) => ∑ v, p H fun b => ψ (Sum.elim b v)) q s := by
  obtain ⟨R, _, _, e, U, g, out, hU, size, same⟩ := h
  refine ⟨R ⊕ S, inferInstance, inferInstance, e.sumMap (.refl S), _, g, .inl out, hU.embed Embedding.inl,
    by simp only [Fintype.card_sum]; omega, fun H ψ => ?_⟩
  have slice (v : S → Bool) (y : R → Bool) : embedKet (e.sumMap (.refl S)) (fun _ => false) ψ (Sum.elim y v) =
      embedKet e (fun _ => false) (fun b => ψ (Sum.elim b v)) y := by
    unfold embedKet
    by_cases blank : ∀ r, r ∉ Set.range e → y r = false
    · rw [ite_eq_left blank, ite_eq_left]
      · exact congrArg ψ (funext fun r => by cases r <;> rfl)
      · rintro (r | k) hr
        exacts [blank r fun ⟨b, hb⟩ => hr ⟨.inl b, congrArg Sum.inl hb⟩, (hr ⟨.inr k, rfl⟩).elim]
    · rw [ite_eq_right blank, ite_eq_right]
      refine fun h => blank fun r hr => h (.inl r) ?_
      rintro ⟨b | k, hb⟩
      exacts [hr ⟨b, Sum.inl.inj hb⟩, Sum.inr_ne_inl hb]
  rw [outcomeProb_eq, sum_sumElim, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [same, outcomeProb_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [onWires_mulVec]
  simp only [overwrite_inl, slice]
  rfl

/-- Measure the qubits `source`, and add to the qubits `changed` a string that depends on the result. -/
theorem feedback (h : Realizes G a p q s) (source : S → B) {add : (S → Bool) → B → Bool} {t : ℕ} (easy : HasCirc add t)
    (room : t ≤ a) (changed : Finset B) (only : ∀ v, ∀ r ∉ changed, add v r = false) :
    Realizes G a (fun H ψ => ∑ v, p H fun b =>
        ψ (fun r => xor (b r) (add v r)) * ket (fun k => xor (b (source k)) (add v (source k))) v) q
      (s + 8 * t + changed.card + 2 * Fintype.card S) := by
  let w : S ⊕ changed ↪ B ⊕ S := (Equiv.sumComm _ _).toEmbedding.trans ((Embedding.subtype _).sumMap (.refl S))
  have copy := implementable_xorOracle (universal G) (f := fun (b : B → Bool) k => b (source k)) (s := 0)
    (IsProj.pi fun k => IsProj.apply (source k)).hasCirc
  have act := (implementable_xorOracle (universal G) (f := fun v (r : changed) => add v r)
    ((IsProj.pi fun r : changed => IsProj.apply (δ := fun _ : B => Bool) r.1).comp_circ easy)).onWires w
  obtain ⟨R, _, _, e, U, g, out, hU, size, same⟩ := (((h.discard S).after (.gates (act.mono le_rfl room le_rfl))).after
    (.gates (copy.mono le_rfl (Nat.zero_le a) le_rfl))).fresh
  refine ⟨R, inferInstance, inferInstance, e, U, g, out, by simpa using hU, by rw [Fintype.card_coe] at size; omega,
    fun H ψ => Eq.trans (Finset.sum_congr rfl fun v _ => congrArg (p H) (funext fun b => ?_)) (same H ψ)⟩
  have added : addAnswer w (fun r : changed => add (queryInput w (Sum.elim b v)) r) (Sum.elim b v) =
      Sum.elim (fun r => xor (b r) (add v r)) v := by
    funext r
    rcases r with r | k
    · refine congrArg (xor (b r)) ?_
      by_cases hr : r ∈ changed
      · exact overwrite_apply w _ _ (.inr ⟨r, hr⟩)
      · refine (overwrite_of_notMem _ _ _ ?_).trans (only v r hr).symm
        rintro ⟨k | r', e⟩
        exacts [Sum.inr_ne_inl e, hr ((Sum.inl.inj e : r'.1 = r) ▸ r'.2)]
    · exact (congrArg (xor (v k)) (overwrite_apply w _ _ (.inl k))).trans (Bool.xor_false _)
  rw [← dampedQuery_one, dampedQuery_mulVec, added, xorOracle_fresh]
  simp

end Realizes
end EKEX.Watching
