import QuantumOracleQueries.Background.Compiling.Reversible

/-!
# Asking the oracle a computed question

There is an oracle gate for each length, and the length of the question may depend on the qubits. So the circuit tries every
length, and uses only the answer at the right one.
-/

noncomputable section
namespace QuantumOracleQueries.Compiles
open Matrix Function Complexity Shared.Quantum

variable {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  {question : ∀ a, (ι a → Bool) → List Bool} {t : ∀ a, ι a} (O : Lang) (hι : Listed e ι)
  (hquestion : PTime (ext e fun a => ι a → Bool) fun p => question p.1 p.2) (ht : PTime e t)
include hι hquestion ht

open Classical in
/-- A minus sign if the qubit `t` is set, the question has length `k` and the answer is yes. -/
theorem sign_of_answer {k : α → ℕ} (hk : PTime e k) :
    Compiles e (fun a => diagonal fun z => if z (t a) ∧ (question a z).length = k a ∧ question a z ∈ O then -1 else 1)
      (languageGate O) := by
  let padded (a) (x : ι a → Bool) (j : Fin (k a + 1)) := (question a x).getD j.val false
  let answer (a) (y : Fin (k a + 1) → Bool) : Fin (k a + 1) → Bool :=
    Fin.snoc (Fin.init y) (xor (y (Fin.last _)) (decide (List.ofFn (Fin.init y) ∈ O)))
  have load := Compiles.xorOracle (O := languageGate O) (f := padded) hι (by ptime) (by simp only [padded]; ptime)
  have ask : Compiles e (fun a => onWires (Embedding.inr (α := ι a)) (basisMap (answer a))) (languageGate O) :=
    (Compiles.gateOn (l := fun _ => List.ofFn fun j => .inr j) load.listed hk.inr (by ptime)).congr fun a =>
      (gateOn_ofFn (languageGate O (k a)) Embedding.inr).symm
  have sign := Compiles.sign (O := languageGate O) load.listed (test := fun a z =>
    decide (z (.inl (t a)) = true ∧ (question a fun i => z (.inl i)).length = k a ∧ z (.inr (Fin.last (k a))) = true)) (by ptime)
  refine ((((load.mul ask).mul sign).mul (ask.mul load)).hide fun a =>
    implements_diagonal (g := fun x => Sum.elim x (answer a (padded a x))) (fun x => ?_) ?_ _).congr fun a => ?_
  · rw [← mulVec_mulVec, xorOracle_mulVec_ket, onWires_basisMap, basisMap_mulVec_ket, overwrite_inr]
    simp only [Sum.elim_comp_inl, Bool.false_xor]
    rfl
  · have twice : answer a ∘ answer a = id := funext fun y => by simp [answer]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (onWires _ _), ← onWires_mul, basisMap_mul_basisMap, twice, basisMap_id, onWires_one,
      Matrix.one_mul, xorOracle, basisMap_mul_basisMap, ← basisMap_id]
    exact congrArg basisMap (by ext z (_ | _) <;> simp)
  · refine congrArg diagonal (funext fun x => if_congr (Iff.trans ?_ decide_eq_true_iff.symm) rfl rfl)
    refine and_congr_right fun _ => and_congr_right fun length : (question a x).length = k a => ?_
    have whole : List.ofFn (Fin.init (padded a x)) = question a x :=
      List.ext_getElem (by simp [length]) fun j _ hj => by simp [Fin.init, padded, hj]
    have blank : padded a x (Fin.last _) = false := by simp [padded, length]
    simp [answer, whole, blank]

open Classical in
/-- Adding the answer to the qubit `t`. -/
theorem flip_by_answer (ignores : ∀ a, DependsOn (question a) {t a}ᶜ) :
    Compiles e (fun a => basisMap (flipIf (t a) fun z => decide (question a z ∈ O))) (languageGate O) := by
  obtain ⟨bound, hbound, short⟩ := hquestion.length.pbound.exists_forall_le (by ptime)
  obtain ⟨L, hL, le⟩ := hbound.exists_ptime
  have each := sign_of_answer (e := ext e fun _ => ℕ) (question := fun p => question p.1) O (hι.pull _ ptree_ext) (by ptime)
    ht.weaken .var
  let sign (a) (k : ℕ) : Op (ι a → Bool) :=
    diagonal fun z => if z (t a) ∧ (question a z).length = k ∧ question a z ∈ O then -1 else 1
  have product (a) (k : ℕ) :
      evolve (sign a) k = diagonal fun z => if z (t a) ∧ (question a z).length < k ∧ question a z ∈ O then -1 else 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [evolve_succ, ih, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun z => ?_)
      by_cases same : (question a z).length = k <;> simp [same, Nat.le_iff_lt_or_eq]
  refine ((Compiles.evolve (U := sign) each hL.succ).congr fun a => ?_).flip_of_sign ht fun a _ _ same => by
    simp only [ignores a same]
  have fits (z) : (question a z).length < (L a).succ := Nat.lt_succ_of_le ((short ⟨a, z⟩).trans (le a))
  simp only [product, fits, true_and, Bool.and_eq_true, decide_eq_true_eq]

end QuantumOracleQueries.Compiles
