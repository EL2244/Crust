import EKEX.Sessions.Quantum.Programs
import Shared.Quantum.Circuits.Parallel
import Shared.Quantum.Circuits.Reversible
import Shared.Complexity.Circuit.Bool

/-! # The circuit that makes the weak measurements

Each query gets fresh qubits: `i` coins in superposition, and a flag that is raised if the query is watched and all coins
are 0. The coins are then turned back. If all these qubits are 0 again, nothing was detected, and a watched query has been
damped by 1 - 2⁻ⁱ. -/

noncomputable section
namespace EKEX.Watching
open Complexity Function Matrix Shared.Quantum
variable {G : GateSet} {a s t : ℕ} {I R K K' : Type}

/-- The part of `V` in which the qubits `K` start and end at 0. -/
def corner (V : Op (R ⊕ K → Bool)) : Op (R → Bool) :=
  of fun y x => V (Sum.elim y fun _ => false) (Sum.elim x fun _ => false)

theorem onWires_keeping (u : K ↪ K') (V : Op (R ⊕ K → Bool)) (y x : R → Bool) :
    onWires ((Embedding.refl R).sumMap u) V (Sum.elim y fun _ => false) (Sum.elim x fun _ => false) = corner V y x := by
  rw [onWires_of_agree]
  · exact congrArg₂ V (funext fun r => by cases r <;> rfl) (funext fun r => by cases r <;> rfl)
  · rintro (r | k) h
    exacts [(h ⟨.inl r, rfl⟩).elim, rfl]

theorem onWires_changing (u : K ↪ K') (V : Op (R ⊕ K → Bool)) (y x : R → Bool) {b b' : K' → Bool} {k : K'}
    (outside : ∀ j, u j ≠ k) (ne : b k ≠ b' k) : onWires ((Embedding.refl R).sumMap u) V (Sum.elim y b) (Sum.elim x b') = 0 := by
  refine onWires_of_not_agree _ _ fun h => ne (h (.inr k) ?_)
  rintro ⟨r | j, e⟩
  exacts [Sum.inl_ne_inr e, outside j (Sum.inr.inj e)]

variable [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- `A H` is what a circuit does when its further qubits are all found at 0. The cost `s` counts 2¹⁰ for a query and 10 for
each of these qubits. -/
def Encodes (G : GateSet) (a : ℕ) (A : Hash → Op (R → Bool)) (s : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (U : Hash → (Block → ℝ) → Op (R ⊕ K → Bool)) (q g : ℕ),
    Program G a U q g ∧ 2 ^ 10 * q + g + 10 * Fintype.card K ≤ s ∧ ∀ H, corner (U H 1) = A H

theorem Program.encodes {U : Hash → (Block → ℝ) → Op (R → Bool)} {q g : ℕ} (h : Program G a U q g) :
    Encodes G a (U · 1) (2 ^ 10 * q + g) := by
  refine ⟨Empty, inferInstance, inferInstance, _, q, g, h.embed Embedding.inl, by simp, fun H => ?_⟩
  ext y x
  refine onWires_of_agree Embedding.inl (U H 1) ?_
  rintro (r | k) h
  exacts [(h ⟨r, rfl⟩).elim, rfl]

namespace Encodes
variable {A B : Hash → Op (R → Bool)}

theorem mono (h : Encodes G a A s) (le : s ≤ t) (same : ∀ H, A H = B H) : Encodes G a B t :=
  let ⟨K, f, d, U, q, g, hU, cost, e⟩ := h
  ⟨K, f, d, U, q, g, hU, cost.trans le, fun H => (e H).trans (same H)⟩

theorem andThen (hA : Encodes G a A s) (hB : Encodes G a B t) : Encodes G a (fun H => B H * A H) (s + t) := by
  obtain ⟨K, _, _, U, q, g, hU, cost, eU⟩ := hA
  obtain ⟨K', _, _, V, q', g', hV, cost', eV⟩ := hB
  refine ⟨K ⊕ K', inferInstance, inferInstance, _, _, _, (hU.embed ((Embedding.refl R).sumMap Embedding.inl)).andThen
    (hV.embed ((Embedding.refl R).sumMap Embedding.inr)), by rw [Fintype.card_sum]; omega, fun H => ?_⟩
  beta_reduce
  ext y x
  rw [corner, of_apply, Matrix.mul_apply, Matrix.mul_apply, sum_sumElim]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun _ => false, onWires_keeping, onWires_keeping, eU, eV]
  intro b ne
  obtain ⟨k | k, hk⟩ := Function.ne_iff.1 ne
  · rw [onWires_changing Embedding.inr _ _ _ (k := Sum.inl k) (fun _ => Sum.inr_ne_inl) hk.symm, zero_mul]
  · rw [onWires_changing Embedding.inl _ _ _ (k := Sum.inr k) (fun _ => Sum.inl_ne_inr) hk, mul_zero]

theorem hide {V : Hash → Op (R ⊕ K → Bool)} (h : Encodes G a V s) :
    Encodes G a (fun H => corner (V H)) (s + 10 * Fintype.card K) := by
  obtain ⟨K', _, _, U, q, g, hU, cost, e⟩ := h
  refine ⟨K ⊕ K', inferInstance, inferInstance, _, _, _, hU.embed (Equiv.sumAssoc R K K').toEmbedding,
    by rw [Fintype.card_sum]; omega, fun H => ?_⟩
  ext y x
  simp only [← e, corner, of_apply, onWires_equiv_apply]
  exact congrArg₂ (U H 1) (funext fun r => by rcases r with (r | r) | r <;> rfl)
    (funext fun r => by rcases r with (r | r) | r <;> rfl)

end Encodes

/-- A full measurement raises a flag. -/
theorem encodes_flag {f : (R → Bool) → Bool} (hf : HasCirc f s) (room : s ≤ a) :
    Encodes G a (fun _ => diagonal fun z => if f z then 0 else 1) (8 * s + 11) := by
  have flag := implementable_xorOracle (universal G) ((IsProj.pi fun _ : Unit => IsProj.id (α := Bool)).comp_circ hf)
  refine ⟨Unit, inferInstance, inferInstance, _, _, _, .gates (flag.mono le_rfl room le_rfl), by simp, fun _ => ?_⟩
  beta_reduce
  ext y x
  have same : (Sum.elim y fun _ : Unit => false) = Sum.elim x (fun _ => xor false (f x)) ↔ y = x ∧ f x = false := by
    simp [funext_iff]
  rw [diagonal_apply]
  refine (basisMap_apply ..).trans ((if_congr same rfl rfl).trans ?_)
  by_cases e : y = x
  · cases h : f x <;> simp [e, h]
  · simp [e]

/-- Between two Hadamard transforms, a diagonal operator is averaged over the coins. -/
theorem corner_average (d : (R ⊕ K → Bool) → ℂ) :
    corner (onWires Embedding.inr (hadamardTransform K) * (diagonal d * onWires Embedding.inr (hadamardTransform K))) =
      diagonal fun z => (∑ c, d (Sum.elim z c)) / 2 ^ Fintype.card K := by
  have entry (y x : R → Bool) (b b' : K → Bool) : onWires Embedding.inr (hadamardTransform K) (Sum.elim y b) (Sum.elim x b') =
      if y = x then hadamardTransform K b b' else 0 := by
    split_ifs with e
    · refine onWires_of_agree Embedding.inr _ ?_
      rintro (r | k) h
      exacts [congrFun e r, (h ⟨k, rfl⟩).elim]
    · exact onWires_of_not_agree _ _ fun h => e (funext fun r => h (.inl r) fun ⟨_, e⟩ => Sum.inr_ne_inl e)
  have root : (((√(2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) * (((√(2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) = (2 ^ Fintype.card K)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    simp
  ext y x
  rw [corner, of_apply, Matrix.mul_apply, sum_sumElim, diagonal_apply, Fintype.sum_eq_single y fun z ne => by simp [entry, ne.symm]]
  simp only [diagonal_mul, entry, ite_true]
  split_ifs
  · simp only [hadamardTransform_apply, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, Finset.prod_const_one,
      div_eq_mul_inv, ← root, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

/-- **A weak measurement** of the condition `f`. -/
theorem encodes_weak {f : (R → Bool) → Bool} (hf : HasCirc f s) (i : ℕ) (room : s + 2 * i + 1 ≤ a) :
    Encodes G a (fun _ => diagonal fun z => if f z then 1 - 1 / 2 ^ i else 1) (8 * s + 28 * i + 19) := by
  have coins : Encodes G a (fun _ => onWires (Embedding.inr (α := R)) (hadamardTransform (Fin i))) _ :=
    (Program.gates (((implementable_hadamardTransform (universal G)).onWires Embedding.inr).mono le_rfl
      (Nat.zero_le a) le_rfl)).encodes
  have zero := HasCirc.decideEq (f := fun (z : R ⊕ Fin i → Bool) k => z (.inr k)) (g := fun _ _ => false) (s := 0) (t := 0)
    (IsProj.pi fun k => IsProj.apply (Sum.inr k)).hasCirc (IsProj.const _).hasCirc
  have both := HasCirc.boolOp and (hf.comp_proj (f := fun (z : R ⊕ Fin i → Bool) r => z (.inl r))
    (.pi fun r => .apply (Sum.inl r))) zero
  have flag := encodes_flag (G := G) (both.mono (t := s + 2 * i + 1) (by simp [len_fun])) room
  refine ((coins.andThen flag).andThen coins).hide.mono (by simp only [Fintype.card_fin]; omega) fun _ => ?_
  rw [corner_average]
  refine congrArg diagonal (funext fun z => ?_)
  rw [Finset.sum_congr rfl (g := fun c : Fin i → Bool => 1 - if c = fun _ => false then (if f z then 1 else 0) else (0 : ℂ)) fun c _ => ?_]
  · cases f z <;> simp [Finset.sum_sub_distrib, sub_div]
  · change (if (f z && decide (c = fun _ => false)) = true then (0 : ℂ) else 1) = _
    cases f z <;> by_cases h : c = fun _ => false <;> simp [h]

/-- Watch every query of a program. Which inputs are watched depends on a string that is held in the qubits `I`. -/
theorem Program.watch {U : Hash → (Block → ℝ) → Op (R → Bool)} {q g : ℕ} (h : Program G a U q g)
    {watched : (I → Bool) × Block → Bool} (test : HasCirc watched s) (i : ℕ) (room : s + 2 * i + 1 ≤ a) :
    ∃ A : Hash → Op (I ⊕ R → Bool), Encodes G a A ((8 * s + 28 * i + 1043) * q + g) ∧ ∀ H x ψ,
      A H *ᵥ sideBySide (ket x) ψ = sideBySide (ket x) (U H (damping (fun p => watched (x, p)) (1 - 1 / 2 ^ i)) *ᵥ ψ) := by
  induction h with
  | gates h =>
    exact ⟨_, (Program.gates (h.onWires (Embedding.inr (α := I)))).encodes.mono (by simp) fun _ => rfl,
      fun _ _ _ => onWires_inr_sideBySide ..⟩
  | query w =>
    have weak := encodes_weak (G := G) (test.comp_proj (f := fun z : I ⊕ R → Bool => (z ∘ Sum.inl, queryInput w (z ∘ Sum.inr)))
      (.prodMk (.pi fun k => .apply (Sum.inl k)) (.pi fun k => .apply (Sum.inr (w (.inl k)))))) i room
    refine ⟨_, (((Program.query w).embed (Embedding.inr (α := I))).encodes.andThen weak).mono (by omega) fun _ => rfl,
      fun H x ψ => funext fun z => ?_⟩
    rw [← mulVec_mulVec, onWires_inr_sideBySide, mulVec_diagonal]
    simp only [sideBySide, dampedQuery_mulVec, damping]
    by_cases e : z ∘ Sum.inl = x
    · rw [e]
      split_ifs <;> simp
    · simp [ket_of_ne e]
  | andThen _ _ before after =>
    obtain ⟨A, hA, eA⟩ := before
    obtain ⟨B, hB, eB⟩ := after
    exact ⟨_, (hA.andThen hB).mono (le_of_eq (by ring)) fun _ => rfl, fun H x ψ => by simp only [← mulVec_mulVec, eA, eB]⟩

end EKEX.Watching
