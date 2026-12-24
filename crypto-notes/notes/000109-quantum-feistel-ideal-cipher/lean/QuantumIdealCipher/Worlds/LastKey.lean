import QuantumIdealCipher.Background.Forms
import QuantumIdealCipher.Background.Renaming
import Shared.Probability.Uniform

/-! # The last key addition of Even–Mansour does not matter

Adding the key to every ciphertext turns an ideal cipher into an ideal cipher, and both the distinguisher and the
simulator can do it themselves. So the proof leaves the last addition out, which makes all rounds alike. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
set_option synthInstance.maxSize 2048
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {n r : ℕ}

/-! ## Changing the query register before and after each query -/

/-- A distinguisher can permute the query register of her second interface herself. -/
theorem exists_distinguisher_submatrix (α β : Equiv.Perm R) (D : QueryAlgorithm (Q ⊕ R) Bool) :
    ∃ D' : QueryAlgorithm (Q ⊕ R) Bool, D'.queries = D.queries ∧ ∀ (S : StatefulOracle Q) (O : Op R) (E),
      D.probAgainst (S.beside (O.submatrix α β)) E = D'.probAgainst (S.beside O) E := by
  let lift (π : Equiv.Perm R) : Equiv.Perm ((Q ⊕ R) × D.Work) := .prodCongr (.sumCongr (.refl Q) π) (.refl _)
  let D' : QueryAlgorithm (Q ⊕ R) Bool :=
    { Work := D.Work
      queries := D.queries
      start := D.start ∘ (lift β).symm
      start_isState := (normSq_comp_equiv _ _).trans D.start_isState
      step t := (D.step t).submatrix (lift β).symm (lift α).symm
      step_isUnitary t := by
        rw [IsUnitary, IsIsometry, conjTranspose_submatrix, submatrix_mul_equiv, (D.step_isUnitary t).conjTranspose_mul,
          submatrix_one_equiv]
      output := D.output ∘ (lift β).symm }
  refine ⟨D', rfl, fun S O E => ?_⟩
  let all (π : Equiv.Perm R) := (lift π).prodCongr (.refl S.Memory)
  have call (t) : onOuter (W := D.Work) ((S.beside (O.submatrix α β)).call t) =
      (onOuter ((S.beside O).call t)).submatrix (all α) (all β) := by
    ext ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> rfl
  have state (t) : D'.jointState (S.beside O) t = D.jointState (S.beside (O.submatrix α β)) t ∘ (all β).symm := by
    induction t with
    | zero =>
      rw [QueryAlgorithm.jointState_zero, QueryAlgorithm.jointState_zero]
      rfl
    | succ t ih =>
      rw [QueryAlgorithm.jointState_succ, QueryAlgorithm.jointState_succ, ih, call, submatrix_mulVec_equiv]
      exact submatrix_mulVec_equiv (D.step t ⊗ₖ (1 : Op S.Memory)) _ (all β).symm (all α).symm
  exact (outcomeProb_comp_equiv _ _ (all β).symm).symm.trans (congrArg (outcomeProb · _) (state _).symm)

/-- A simulator can apply `B` before and `A` after each of its queries. -/
theorem exists_simulator_around {A B : Op R} (hA : IsUnitary A) (hB : IsUnitary B) (S : Simulator Q R) :
    ∃ S' : Simulator Q R, S'.queries = S.queries ∧ ∀ O, S'.withOracle O = S.withOracle (A * O * B) := by
  let lift (U : Op R) : Op (Q × R × S.Memory) := (1 : Op Q) ⊗ₖ (U ⊗ₖ (1 : Op S.Memory))
  let step (j : ℕ) := (if j < S.queries then lift B else 1) * S.step j * if 0 < j then lift A else 1
  have unitary {U} (p : Prop) [Decidable p] (h : IsUnitary U) : IsUnitary (if p then lift U else 1) := by
    split_ifs
    · exact isUnitary_one.kronecker (h.kronecker isUnitary_one)
    · exact isUnitary_one
  have step_isUnitary (j) : IsUnitary (step j) :=
    IsIsometry.mul (IsIsometry.mul (unitary _ hB) (S.step_isUnitary j)) (unitary _ hA)
  refine ⟨{ S with step, step_isUnitary }, rfl, fun O => congrArg (fun U => StatefulOracle.mk _ S.start fun _ => U) ?_⟩
  have product : lift (A * O * B) = lift A * lift O * lift B := by simp only [lift, ← mul_kronecker_mul, Matrix.mul_one]
  have upTo (j) (le : j ≤ S.queries) : evolve (fun s => step (s + 1) * lift O) j * step 0 =
      (if j < S.queries then lift B else 1) * (evolve (fun s => S.step (s + 1) * lift (A * O * B)) j * S.step 0) := by
    induction j with
    | zero => simp [step]
    | succ j ih =>
      rw [evolve_succ, evolve_succ, Matrix.mul_assoc, ih (by omega), ite_eq_left (show j < S.queries from le), product]
      simp only [step, ite_eq_left j.succ_pos, Matrix.mul_assoc]
  simpa only [lt_irrefl, ite_false, Matrix.one_mul] using upTo _ le_rfl

/-! ## The last key -/

/-- The cipher `E` followed by an addition of the key. -/
def addKey (E : Bool × Word n × Word n → Word n) : Bool × Word n × Word n → Word n
  | (false, k, x) => E (false, k, x) + k
  | (true, k, y) => E (true, k, y + k)

theorem addKey_addKey (E : Bool × Word n × Word n → Word n) : addKey (addKey E) = E := by
  funext ⟨back, k, x⟩
  cases back <;> simp only [addKey, add_add_cancel_right]

/-- Adds the key to the ciphertext in a backward query and, if `response` is set, to the response in a forward query. -/
def addKeyToQuery (response : Bool) : Equiv.Perm ((Bool × Word n × Word n) × Word n) :=
  let f (p : (Bool × Word n × Word n) × Word n) :=
    if p.1.1 then ((true, p.1.2.1, p.1.2.2 + p.1.2.1), p.2) else (p.1, if response then p.2 + p.1.2.1 else p.2)
  have h : f.Involutive := by rintro ⟨⟨_ | _, k, x⟩, y⟩ <;> cases response <;> simp [f, add_add_cancel_right]
  h.toPerm

theorem standardOracle_addKey (E : Bool × Word n × Word n → Word n) :
    standardOracle (addKey E) = basisMap (addKeyToQuery true) * standardOracle E * basisMap (addKeyToQuery false) := by
  rw [standardOracle, standardOracle, basisMap_mul_basisMap, basisMap_mul_basisMap]
  refine congrArg _ (funext ?_)
  rintro ⟨⟨_ | _, k, x⟩, y⟩ <;> simp [addKeyToQuery, addKey, add_add_cancel_right, ← add_assoc]

theorem standardOracle_addKey_eq_submatrix (E : Bool × Word n × Word n → Word n) :
    standardOracle (addKey E) = (standardOracle E).submatrix (addKeyToQuery true).symm (addKeyToQuery false) := by
  rw [standardOracle_addKey, mul_basisMap]
  ext a b
  exact congrFun (basisMap_equiv_mulVec (addKeyToQuery true) (standardOracle E · _)) a

/-- An ideal cipher stays ideal. -/
theorem ex_addKey (φ : (Bool × Word n × Word n → Word n) → ℝ) :
    (idealCipher (Word n) (Word n)).ex (fun E => φ (addKey E)) = (idealCipher (Word n) (Word n)).ex φ := by
  rw [idealCipher, Law.ex_map, Law.ex_map]
  conv_rhs => rw [← ex_unif_equiv (Equiv.piCongrRight fun k : Word n => Equiv.mulLeft (Equiv.addRight k))]
  refine Law.ex_congr _ fun E => congrArg φ (funext fun ⟨back, k, x⟩ => ?_)
  cases back
  · rfl
  · exact congrArg (E k).symm (congrArg (x + ·) (ZModModule.neg_eq_self k).symm)

/-- The Even–Mansour cipher without its last key addition. -/
def withoutLastKey (r n : ℕ) : Construction (Bool × Fin r × Word n) (Word n) (Bool × Word n × Word n) (Word n) :=
  ⟨idealCipher _ _, idealCipher _ _, fun P => addKey (evenMansour P)⟩

/-- A simulator for the shortened cipher gives one for the Even–Mansour cipher. -/
theorem advantage_evenMansour_le {simulator} {q : ℕ} {ε : ℝ}
    (h : ∀ D, D.queries ≤ q → (withoutLastKey r n).advantage simulator D ≤ ε) (D) (few : D.queries ≤ q) :
    (evenMansourCipher r n).advantage (fun E => simulator (addKey E)) D ≤ ε := by
  obtain ⟨D', queries, permutes⟩ := exists_distinguisher_submatrix (addKeyToQuery true).symm (addKeyToQuery false) D
  have same (S) (E : Bool × Word n × Word n → Word n) :
      D.probAgainst (StatefulOracle.beside S (standardOracle E)) (· = true) =
        D'.probAgainst (S.beside (standardOracle (addKey E))) (· = true) := by
    rw [← permutes, ← standardOracle_addKey_eq_submatrix, addKey_addKey]
  refine le_trans (le_of_eq ?_) (h D' (queries ▸ few))
  simp only [Construction.advantage, acceptance_either_eq_probAgainst, same]
  exact congrArg (|_ - ·|) (ex_addKey fun E => D'.probAgainst ((simulator E).beside (standardOracle E)) (· = true))

theorem indifferentiable_evenMansour {q perCall : ℕ} {ε : ℝ} (h : (withoutLastKey r n).Indifferentiable q perCall ε) :
    (evenMansourCipher r n).Indifferentiable q perCall ε := by
  obtain ⟨S, few, close⟩ := h
  have unitary (response) := isIsometry_basisMap (addKeyToQuery (n := n) response).injective
  obtain ⟨S', queries, same⟩ := exists_simulator_around (unitary true) (unitary false) S
  refine ⟨S', queries.trans_le few, fun D short => ?_⟩
  simp only [same, ← standardOracle_addKey]
  exact (advantage_evenMansour_le close D short :)

end QuantumIdealCipher
