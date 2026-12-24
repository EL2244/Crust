import SymmetricActions.Quantum.Reading
import Shared.Complexity.Circuit.Bool

/-! # The swap test (Lemma 12.4)

Let a uniform superposition of control bits swap the copies of two states. If the states are equal, the control bits are still
in uniform superposition. If the two sets are disjoint, the copies determine the control bits. Hadamard gates tell these
cases apart. -/

noncomputable section
namespace SymmetricActions.Quantum
open Matrix Function Complexity Shared.Quantum

variable {I X Z V : Type} {p s K : ℕ}

/-- `K` copies of each of two states. -/
def pairs (K : ℕ) (A B : Set Z) : Set ((Fin K → Z) × (Fin K → Z)) := copies K A ×ˢ copies K B

/-- Swaps the pairs whose control bit is set. -/
def swapBy (c : Fin K → Bool) (w : (Fin K → Z) × (Fin K → Z)) : (Fin K → Z) × (Fin K → Z) :=
  (fun k => if c k then w.2 k else w.1 k, fun k => if c k then w.1 k else w.2 k)

theorem swapBy_swapBy (c : Fin K → Bool) (w : (Fin K → Z) × (Fin K → Z)) : swapBy c (swapBy c w) = w := by
  ext k <;> cases h : c k <;> simp [swapBy, h]

theorem swapBy_mem_pairs {c : Fin K → Bool} {w : (Fin K → Z) × (Fin K → Z)} {A B : Set Z} :
    swapBy c w ∈ pairs K A B ↔ ∀ k, if c k then w.1 k ∈ B ∧ w.2 k ∈ A else w.1 k ∈ A ∧ w.2 k ∈ B :=
  forall_and.symm.trans (forall_congr' fun k => by cases h : c k <;> simp [swapBy, h, and_comm])

variable [Bits X] [Bits Z] [Bits V] [Faithful X] [Faithful Z] [Faithful V] [Fintype X] [Fintype Z] [Fintype V]

/-- A measurement whose outcome is nearly certain hardly disturbs the state. -/
theorem Takes.gently [DecidableEq V] {f : X → V} (hf : HasCirc f s) {ψ : I → Ket X} {v : I → V}
    (certain : ∀ i, outcomeProb (ψ i) (f · ≠ v i) ≤ (1 / 2 ^ p) ^ 2 / 2) :
    Takes p (8 * s + len V + 1) ψ fun i => tensor (ψ i) (ket (v i)) := by
  refine (Takes.graph hf).trans (.of_close fun i => ?_)
  have graph : (fun q : X × V => ψ i q.1 * ket (f q.1) q.2) = push (fun x => (x, f x)) (ψ i) :=
    eq_push (fun _ _ e => congrArg Prod.fst e) (by simp) fun q h =>
      mul_eq_zero_of_right _ (ket_of_ne fun e => h q.1 (Prod.ext rfl e.symm))
  have branch (x : X) : normSq (ψ i x • (ket (f x) - ket (v i))) = 2 * if f x ≠ v i then ‖ψ i x‖ ^ 2 else 0 := by
    by_cases h : f x = v i
    · simp [h]
    · rw [normSq_smul, normSq_sub, braket_ket_left, ket_of_ne h, normSq_ket, normSq_ket, ite_eq_left h, Complex.zero_re]
      ring
  have total := certain i
  rw [outcomeProb_eq] at total
  rw [← graph, normSq_eq_sum_fst]
  calc _ = ∑ x, normSq (ψ i x • (ket (f x) - ket (v i))) :=
        Finset.sum_congr rfl fun x _ => congrArg normSq (funext fun _ => (mul_sub ..).symm)
    _ ≤ _ := by simp only [branch, ← Finset.mul_sum]; linarith

/-- The superposition over all strings can be told from a single string. -/
theorem reads_isUniform (hK : 2 * p + 1 ≤ K) :
    Reads p (20 * K) (fun c : Option (Fin K → Bool) => c.elim Set.univ ({·})) Option.isNone := by
  have spread := Takes.hadamard (p := p) fun c : Option (Fin K → Bool) => flat (c.elim Set.univ ({·}))
  have test : HasCirc (fun x : Fin K → Bool => decide (x = fun _ => false)) _ :=
    HasCirc.decideEq (s := 0) (t := 0) IsProj.id.hasCirc (IsProj.const _).hasCirc
  have back := spread.symm.superpose (fun c : Option (Fin K → Bool) => ket c.isNone) (fun _ => (normSq_ket _).le) fun c _ => c
  refine ((spread.trans (Takes.gently test (v := Option.isNone) ?_)).trans
    (back.congr (fun _ => funext fun _ => mul_comm ..) fun c => ?_)).mono (by simp; omega)
  · rintro (_ | c)
    · rw [Option.elim, flat_univ, ← hadamardTransform_mulVec_zeros, mulVec_mulVec, hadamardTransform_mul_self, one_mulVec]
      refine le_of_eq_of_le ((outcomeProb_congr _ fun x h => ?_).trans (outcomeProb_false _)) (by positivity)
      simpa [zeros, ket_def] using h
    · calc _ = (1 : ℝ) / 2 ^ K := by
            simp [outcomeProb_single, flat_singleton, mulVec_ket, hadamardTransform_apply]
        _ ≤ 1 / 2 ^ (2 * p + 1) := by gcongr; norm_num
        _ = _ := by rw [pow_succ, pow_mul', div_pow, one_pow, div_div]
  · rw [flat_prod, flat_singleton]
    exact funext fun _ => mul_comm ..

open Classical in
/-- **The swap test** compares two sets that are equal or disjoint, and hands the copies back. -/
theorem reads_eq (hK : 2 * p + 1 ≤ K) {A B : I → Set Z} (apart : ∀ i, ∀ z ∈ A i, z ∈ B i → A i = B i) :
    Reads p (300 * K * (len Z + 1)) (fun i => pairs K (A i) (B i)) fun i => decide (A i = B i) := by
  have select {f g : (Fin K → Bool) × (Fin K → Z) × (Fin K → Z) → Fin K → Z} (hf : IsProj f) (hg : IsProj g) :
      HasCirc (fun q k => if q.1 k then f q k else g q k) (K * (3 * len Z)) := by
    simpa using HasCirc.pi_const fun k : Fin K => HasCirc.ifThenElse (p := fun q => q.1 k = true) (s := 0) (t := 0) (u := 0)
      (((IsProj.apply k).comp IsProj.id.fst).hasCirc.congr (by simp)) ((IsProj.apply k).comp hf).hasCirc
      ((IsProj.apply k).comp hg).hasCirc
  have circuit : HasCirc (fun q : (Fin K → Bool) × (Fin K → Z) × (Fin K → Z) => (q.1, swapBy q.1 q.2)) _ :=
    .prodMk (s := 0) IsProj.id.fst.hasCirc
      (.prodMk (select IsProj.id.snd.snd IsProj.id.snd.fst) (select IsProj.id.snd.fst IsProj.id.snd.snd))
  have controls : Turns p _ (fun i => pairs K (A i) (B i)) fun i => Set.univ ×ˢ pairs K (A i) (B i) :=
    (Turns.unit.trans (Turns.all_strings (Fin K)).right).trans .swap
  have swapped := controls.trans (U := fun i => {q | swapBy q.1 q.2 ∈ pairs K (A i) (B i)})
    (.reversible circuit circuit (fun _ q h => by simpa [swapBy_swapBy] using h) fun _ q h => by simpa [swapBy_swapBy] using h)
  refine (Reads.of_turns swapped ((reads_isUniform hK).branchwise fun i w => ?_)).mono (by simp; nlinarith)
  by_cases same : A i = B i
  · exact ⟨none, ∀ k, w.1 k ∈ B i ∧ w.2 k ∈ B i, by simp [same], fun c => by simp [swapBy_mem_pairs, same]⟩
  · let c₀ (k : Fin K) : Bool := w.1 k ∈ B i
    refine ⟨some c₀, swapBy c₀ w ∈ pairs K (A i) (B i), by simp [same], fun c => ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ h⟩⟩
    obtain rfl : c = c₀ := funext fun k => by
      have := swapBy_mem_pairs.1 h k
      have := apart i (w.1 k)
      cases hc : c k <;> simp_all [c₀]
    exact ⟨h, rfl⟩

end SymmetricActions.Quantum
