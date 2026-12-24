import RigidMatrices.Round.Cost
import RigidMatrices.Round.SparsityReset

/-!
# The cost of lowering the sparsity

Each step of the program lowers the rank once, and each of its few inputs is written out.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {Γ K : Type} [Context Γ] [Field K] [Fintype K] {φ : Format} {m : ℕ} {S : Stages K φ Γ}
  {G : ∀ γ, Fin (S γ).batches → (S γ).OldFamily} {p : ∀ γ, Plan (S γ)}
  {H : ∀ γ, (S γ).Unknowns → (S γ).Node → Register (S γ)} {Z : ∀ γ, (S γ).Unknowns → (S γ).Registers}
  {X Y : Fin m → ∀ γ, Fin (S γ).batches → (S γ).Unknowns → (S γ).NewFamily}

/-- The verifier checks a step on its sparse values, at cost about `N ^ 1.9` for each member of the families. -/
theorem checks_correct {i : ∀ γ, Fin (S γ).steps} (hS : Accessible S) (hp : Accessible p) (hi : Accessible i) :
    Checkable (fun γ => (S γ).j + 19 * logOrder γ / 10) fun γ => (p γ).Correct (i γ) := by checkable

theorem checks_outputs {w : ∀ γ, Fin (S γ).batches} {G : ∀ γ, (S γ).OldFamily} (hS : Accessible S) (hp : Accessible p)
    (hw : Accessible w) (hG : Lists G) :
    Checkable (fun γ => (S γ).j + 19 * logOrder γ / 10) fun γ => (p γ).Outputs (w γ) (G γ) := by checkable

/-- So it can check the whole program. -/
theorem cheap_generates (hS : Accessible S) (hp : Accessible p)
    (hG : Lists (S := fun x : Σ γ, Fin (S γ).batches => S x.1) fun x => G x.1 x.2) :
    Cheap S fun γ _ => (p γ).Generates (G γ) := by
  refine .and (expressible_all (fun _ => le_rfl) (expressible_known ?_))
    (expressible_all (fun γ => (S γ).batches_le) (expressible_known ?_))
  · exact checks_correct (by checkable) (by checkable) (by checkable)
  · exact checks_outputs (by checkable) (by checkable) (by checkable) hG

/-- The inputs are written out. -/
theorem cheap_inputs (hS : Accessible S) (hp : Accessible p) (hH : IsArray S H) :
    Cheap S fun γ y => ∀ i, (p γ).Input i (H γ y (.inl i)) := by
  obtain ⟨c, inputs⟩ := expressibleBy_values (hH.reindex fun γ (i : Fin (S γ).inputs) => .inl i)
    fun γ i σ ℓ => ((p γ).value (.inl i) σ ℓ).toMatrix
  exact ⟨c, inputs.mono (fun γ => Nat.mul_le_mul_left _ (Nat.le_succ_of_le (S γ).inputs_le))
    fun _ => Nat.le_mul_of_pos_left _ (by positivity)⟩

/-- Each step lowers the rank. -/
theorem cheap_steps (hS : Accessible S) (hp : Accessible p) (hH : IsArray S H) :
    Cheap S fun γ y => ∀ i, (p γ).Step (H γ y) i (H γ y (.inr i)) := by
  obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := hH
  have hW : Accessible fun x : Σ γ, Fin (S γ).steps => (S x.1).W := by checkable
  refine expressible_all (fun _ => le_rfl) ?_
  dsimp only [Plan.Step]
  refine expressible_combines ?_ ?_ <;> rintro (_ | _) <;>
    simp only [Plan.stepLeft, Plan.stepRight, Bool.false_eq_true, ite_true, ite_false]
  · exact .unknown (by checkable)
  · exact .mul_apply hW (isTerm_known _) (.unknown (by checkable))
  · exact .unknown (by checkable)
  · exact .mul_apply hW (.unknown (by checkable)) (isTerm_known _)

variable (S) in
/-- For each batch, `X` is a term of the new system. -/
abbrev IsBatchTerm (X : ∀ γ, Fin (S γ).batches → (S γ).Unknowns → (S γ).NewFamily) : Prop :=
  IsTerm (fun x : Σ γ, Fin (S γ).batches => (S x.1).language) fun x => X x.1 x.2

theorem IsBatchTerm.weaken {X} (h : IsBatchTerm S X) : IsBatchTerm S fun γ w y => X γ w fun k => y (previous k) :=
  IsTerm.weaken h

theorem IsBatchTerm.fst {D : Γ → Type} [∀ γ, Data (D γ)] {X} (h : IsBatchTerm S X) :
    IsBatchTerm (fun x : Σ γ, D γ => S x.1) fun x => X x.1 :=
  Expressible.comp h (fun x : Σ x : Σ γ, D γ, Fin (S x.1).batches => ⟨x.1.1, x.2⟩) (by checkable) fun _ => rfl

/-- Collecting the results lowers the rank once more. The very thin factors are the unknowns `left` and `right`. -/
theorem cheap_results (left right : ℕ) (hS : Accessible S) (hp : Accessible p) (hH : IsArray S H)
    (hX : ∀ t, IsBatchTerm S (X t)) (hY : ∀ t, IsBatchTerm S (Y t)) (hZ : IsArray S Z) :
    Cheap S fun γ y => ∀ w, (p γ).Result (H γ y) (X · γ · y) (Y · γ · y) (y left) (y right) w (Z γ y w) := by
  obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := hH
  obtain ⟨G', a', b', hG', ha', hb', rfl⟩ := hZ
  refine expressible_all (fun γ => (S γ).batches_le) ?_
  dsimp only [Plan.Result]
  refine expressible_combines ?_ ?_ <;> rintro (t | _ | _) <;>
    simp only [Plan.finalLeft, Plan.finalRight, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_true, ite_false]
  exacts [hX t, .mul_apply (by checkable) (.unknown .const) (isTerm_known _), .unknown (by checkable),
    hY t, .unknown .const, .unknown (by checkable)]

/-- One dense equation turns any known family into an unknown. -/
theorem cheap_prescribed (P : ∀ γ, (S γ).Unknowns → (S γ).NewFamily → Prop) {D : ∀ γ, (S γ).NewFamily}
    (hS : Accessible S) (hD : Accessible D) (h : Cheap S fun γ y => P γ (fun k => y (previous k)) (y 1)) :
    Cheap S fun γ y => P γ y (D γ) := by
  have prescribed : Cheap S fun γ y => y 1 = D γ := (Expressible.boundary (.unknown .const)).mono (by simp)
    fun γ => Nat.mul_pos (Nat.two_pow_pos _) (S γ).inputs_pos
  exact (Expressible.exists_unknown (P := fun γ y z => z = D γ ∧ P γ y z) (prescribed.and h)).congr (by simp)

/-- Running a given program and collecting its results. -/
theorem cheap_run (hS : Accessible S) (hp : Accessible p) (hH : IsArray S H) (hX : ∀ t, IsBatchTerm S (X t))
    (hY : ∀ t, IsBatchTerm S (Y t)) (hZ : IsArray S Z) : Cheap S fun γ y => (p γ).Runs (H γ y) ∧
      ∀ w, (p γ).Result (H γ y) (X · γ · y) (Y · γ · y) (fun ℓ => ((p γ).left ℓ).toMatrix)
        (fun ℓ => ((p γ).right ℓ).toMatrix) w (Z γ y w) := by
  refine ((cheap_inputs hS hp hH).and (cheap_steps hS hp hH)).and ?_
  let P γ y left right := ∀ w, (p γ).Result (H γ y) (X · γ · y) (Y · γ · y) left right w (Z γ y w)
  refine cheap_prescribed (fun γ y left => P γ y left fun ℓ => ((p γ).right ℓ).toMatrix) hS (by checkable) ?_
  refine cheap_prescribed (fun γ y right => P γ (fun k => y (previous k)) (y 1) right) hS (by checkable) ?_
  exact cheap_results (previous 1) 1 hS hp hH.weaken.weaken (fun t => (hX t).weaken.weaken)
    (fun t => (hY t).weaken.weaken) hZ.weaken.weaken

/-- **Lowering the rank and the sparsity is cheap.** -/
theorem cheap_resets (hS : Accessible S) (hG : Lists (S := fun x : Σ γ, Fin (S γ).batches => S x.1) fun x => G x.1 x.2)
    (hX : ∀ t, IsBatchTerm S (X t)) (hY : ∀ t, IsBatchTerm S (Y t)) (hZ : IsArray S Z) :
    Cheap S fun γ y => Resets (G γ) (X · γ · y) (Y · γ · y) (Z γ y) := by
  unfold Resets
  refine .exists_known (by checkable) (.and ?_ (expressible_registers (by checkable) ?_))
  · exact cheap_generates (by checkable) (by checkable) (by checkable)
  · exact cheap_run (by checkable) (by checkable) (isArray_new (fun x : Σ γ, Plan (S γ) => S x.1) _)
      (fun t => (hX t).weaken.fst.fst) (fun t => (hY t).weaken.fst.fst) hZ.weaken.fst.fst

end RigidMatrices.Round
