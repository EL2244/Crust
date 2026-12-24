import RigidMatrices.Round.Plan

/-!
# Lowering the sparsity

Products make the sparse parts denser. The prover could decompose them afresh, but the verifier would have to check
each new decomposition, which is the very thing it cannot afford. So the prover decomposes only the few inputs of a
program that generates them, and the program is run on decomposed families. The rank is lowered after every step. The
sparse parts grow by a factor of four at each level, and there are few levels.

These are the paper's lemmas "Sparsity parameter" and "Both parameters".
-/

noncomputable section

namespace RigidMatrices.Round

open Finset Matrix

variable {K T : Type} [Field K] [Fintype T] {φ : Format} {ν t : ℕ} {S : Stage K φ ν} {G : Fin S.batches → S.OldFamily}

namespace Plan

/-! ## Running the program -/

variable (p : Plan S) (H : S.Node → Register S)

/-- `Z` holds input `i`. This is checked in full. -/
def Input (i : Fin S.inputs) (Z : Register S) : Prop := ∀ σ, Z.value σ = fun ℓ => (p.value (.inl i) σ ℓ).toMatrix

/-- The left factors of the two terms of step `i`. -/
def stepLeft (i : Fin S.steps) (b : Bool) : S.NewFamily :=
  if b then fun ℓ => (p.before i).toMatrix * (H (p.first i)).left ℓ else (H (p.second i)).left

/-- Their right factors. -/
def stepRight (i : Fin S.steps) (b : Bool) : S.NewFamily :=
  if b then fun ℓ => (H (p.first i)).right ℓ * (p.after i).toMatrix else (H (p.second i)).right

/-- `Z` is shown to hold the result of step `i` on the decomposed families `H`. -/
def Step (i : Fin S.steps) (Z : Register S) : Prop :=
  Combines (fun σ ℓ => (p.before i).toMatrix * ((H (p.first i)).sparse σ ℓ).toMatrix * (p.after i).toMatrix +
    ((H (p.second i)).sparse σ ℓ).toMatrix) (p.stepLeft H i) (p.stepRight H i) Z

/-- The whole program is run. -/
def Runs : Prop := (∀ i, p.Input i (H (.inl i))) ∧ ∀ i, p.Step H i (H (.inr i))

/-- The prover has run the first `t` levels, and the sparse parts have grown no more than they should. -/
structure RunsTo (t : ℕ) : Prop where
  inputs : ∀ i, (p.level (.inl i)).val < t → p.Input i (H (.inl i))
  steps : ∀ i, (p.level (.inr i)).val < t → p.Step H i (H (.inr i))
  sparse : ∀ a, (p.level a).val < t → ∀ σ ℓ, Sparse (4 ^ t * sparsity ν ^ 2) ((H a).sparse σ ℓ).toMatrix

variable {p H}

/-- The decomposed families hold the values of the program. -/
theorem Generates.value_eq (h : p.Generates G) (runs : p.Runs H) (a σ ℓ) :
    (H a).value σ ℓ = (p.value a σ ℓ).toMatrix := by
  induction level : (p.level a).val using Nat.strong_induction_on generalizing a with
  | _ t ih =>
    subst level
    obtain i | i := a
    · rw [runs.1 i σ]
    · rw [Combines.sound (runs.2 i), (h.1 i).value, ← ih _ (h.1 i).ordered.1 _ rfl, ← ih _ (h.1 i).ordered.2 _ rfl]
      simp only [Fintype.sum_bool, stepLeft, stepRight, Bool.false_eq_true, ite_true, ite_false, Register.value,
        mul_add, add_mul, mul_assoc]
      abel

/-- After the last level the sparse parts still have fewer than `N ^ (1/16)` entries in a row. This is where we need
`s` to be a little less than `N ^ (1/32)`. -/
theorem stays_sparse (large : 10000 ≤ ν) (le : t ≤ ν / 5000 + 3) : 4 ^ t * sparsity ν ^ 2 ≤ 2 ^ (ν / 16) := by
  rw [sparsity, show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- A step of level `t` can be carried out, if the factors of its two terms have decompositions. -/
theorem RunsTo.exists_step (run : p.RunsTo H t) {i : Fin S.steps} (correct : p.Correct i)
    (now : (p.level (.inr i)).val = t) (room : 2 ≤ S.κ) (left : ∀ b ℓ, Splits S.κ (p.stepLeft H i b ℓ))
    (right : ∀ b ℓ, Splits S.κ (p.stepRight H i b ℓ)) :
    ∃ Z, p.Step H i Z ∧ ∀ σ ℓ, Sparse (4 ^ (t + 1) * sparsity ν ^ 2) (Z.sparse σ ℓ).toMatrix := by
  have fits := stays_sparse (ν := ν) (t := t + 1) (by have := S.κ_le; omega) (by omega)
  have grows : 4 ^ (t + 1) * sparsity ν ^ 2 = 4 * (4 ^ t * sparsity ν ^ 2) := by ring
  have gain : sparsity ν ^ 2 ≤ 4 ^ t * sparsity ν ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have first := run.sparse (p.first i) (now ▸ correct.ordered.1)
  have second := run.sparse (p.second i) (now ▸ correct.ordered.2)
  obtain ⟨Z, step, sparse⟩ := Combines.complete (T := Bool) (Nat.pow_le_pow_right two_pos room)
    (fun σ ℓ => ((correct.rearranges.1.mul (first σ ℓ)).mul correct.rearranges.2).add (second σ ℓ))
    (by rw [Fintype.card_bool]; omega) left right
  exact ⟨Z, step, fun σ ℓ => (sparse σ ℓ).mono (by rw [Fintype.card_bool]; omega)⟩

/-- If the inputs and the factors at hand have decompositions, one more level can be run. -/
theorem RunsTo.advance (run : p.RunsTo H t) (h : p.Generates G) (room : 2 ≤ S.κ)
    (inputs : ∀ i σ ℓ, Splits S.κ (p.value (.inl i) σ ℓ).toMatrix)
    (left : ∀ b i ℓ, Splits S.κ (p.stepLeft H i b ℓ)) (right : ∀ b i ℓ, Splits S.κ (p.stepRight H i b ℓ)) :
    ∃ H', p.RunsTo H' (t + 1) := by
  have old : 4 ^ t * sparsity ν ^ 2 ≤ 4 ^ (t + 1) * sparsity ν ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) t.le_succ)
  have new : sparsity ν ≤ 4 ^ (t + 1) * sparsity ν ^ 2 :=
    (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  -- The nodes of level `t` get new registers, and the others keep theirs.
  have each (a) : ∃ Z, ((p.level a).val < t → Z = H a) ∧ ((p.level a).val < t + 1 →
      a.elim (p.Input · Z) (p.Step H · Z) ∧ ∀ σ ℓ, Sparse (4 ^ (t + 1) * sparsity ν ^ 2) (Z.sparse σ ℓ).toMatrix) := by
    obtain earlier | now | waiting := Nat.lt_trichotomy (p.level a).val t
    · refine ⟨H a, fun _ => rfl, fun _ => ⟨?_, fun σ ℓ => (run.sparse a earlier σ ℓ).mono old⟩⟩
      obtain i | i := a
      exacts [run.inputs i earlier, run.steps i earlier]
    · obtain i | i := a
      · obtain ⟨Z, value, sparse⟩ := Register.exists_of_splits (inputs i)
        exact ⟨Z, by omega, fun _ => ⟨congrFun value, fun σ ℓ => (sparse σ ℓ).mono new⟩⟩
      · exact (run.exists_step (h.1 i) now room (left · i) (right · i)).imp fun _ step => ⟨by omega, fun _ => step⟩
    · exact ⟨H a, fun _ => rfl, by omega⟩
  choose H' same next using each
  refine ⟨H', fun i lt => (next _ lt).1, fun i lt => ?_, fun a lt => (next a lt).2⟩
  have ordered := (h.1 i).ordered
  have step : p.Step H i (H' (.inr i)) := (next _ lt).1
  unfold Step stepLeft stepRight at step ⊢
  rwa [same (p.first i) (by omega), same (p.second i) (by omega)]

/-! ## Collecting the results -/

variable (p H)

/-- The left factors that make up the result for batch `w`: those that were given, that of the program's output, and
the very thin one. -/
def finalLeft (X : T → Fin S.batches → S.NewFamily) (thin : S.NewFamily) (w : Fin S.batches) (t : T ⊕ Bool) :
    S.NewFamily :=
  t.elim (X · w) fun b => if b then (H (p.output w)).left else fun ℓ => thin ℓ * (p.keep w).toMatrix

/-- The right factors. -/
def finalRight (Y : T → Fin S.batches → S.NewFamily) (thin : S.NewFamily) (w : Fin S.batches) (t : T ⊕ Bool) :
    S.NewFamily :=
  t.elim (Y · w) fun b => if b then (H (p.output w)).right else thin

/-- `Z` is shown to hold the result for batch `w`. -/
def Result (X Y : T → Fin S.batches → S.NewFamily) (left right : S.NewFamily) (w : Fin S.batches) (Z : Register S) :
    Prop :=
  Combines (fun σ ℓ => ((H (p.output w)).sparse σ ℓ).toMatrix) (p.finalLeft H X left w) (p.finalRight H Y right w) Z

end Plan

/-- The verifier's checks, and the new equations, which show that `Z w` holds `G w + ∑ X t w Δ Y t w` for each
batch `w`. -/
def Resets (G : Fin S.batches → S.OldFamily) (X Y : T → Fin S.batches → S.NewFamily) (Z : S.Registers) : Prop :=
  ∃ p : Plan S, p.Generates G ∧ ∃ H, p.Runs H ∧
    ∀ w, p.Result H X Y (fun ℓ => (p.left ℓ).toMatrix) (fun ℓ => (p.right ℓ).toMatrix) w (Z w)

variable {X Y : T → Fin S.batches → S.NewFamily}

theorem Resets.sound {Z : S.Registers} (h : Resets G X Y Z) (w σ ℓ) :
    (Z w).value σ ℓ = G w σ ℓ + ∑ t, X t w ℓ * Δ σ * Y t w ℓ := by
  obtain ⟨p, generates, H, runs, results⟩ := h
  rw [Combines.sound (results w), generates.2 w σ ℓ, ← generates.value_eq runs]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Plan.finalLeft, Plan.finalRight, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_true, ite_false, Register.value]
  abel

/-- Once the whole program has been run, a last lowering of the rank gives the results. -/
theorem Resets.complete {p : Plan S} {H} (run : p.RunsTo H (ν / 5000 + 2)) (h : p.Generates G)
    (room : 2 * Fintype.card (T ⊕ Bool) < S.κ)
    (left : ∀ t w ℓ, Splits S.κ (p.finalLeft H X (fun ℓ => (p.left ℓ).toMatrix) w t ℓ))
    (right : ∀ t w ℓ, Splits S.κ (p.finalRight H Y (fun ℓ => (p.right ℓ).toMatrix) w t ℓ)) : ∃ Z, Resets G X Y Z := by
  have small := S.κ_le
  have fits : 4 ^ (ν / 5000 + 2) * sparsity ν ^ 2 + Fintype.card (T ⊕ Bool) * sparsity ν ^ 2 ≤ 2 ^ (ν / 16) := by
    refine le_trans ?_ (Plan.stays_sparse (by omega) le_rfl)
    have := Nat.lt_pow_self (n := ν / 5000 + 2) (a := 4) (by omega)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by rw [Nat.pow_succ _ (ν / 5000 + 2)]; omega)
  choose Z results _ using fun w => Combines.complete (room.trans Nat.lt_two_pow_self).le
    (run.sparse (p.output w) (p.level _).2) fits (left · w) (right · w)
  exact ⟨Z, p, h, H, ⟨fun i => run.inputs i (p.level _).2, fun i => run.steps i (p.level _).2⟩, results⟩

end RigidMatrices.Round
