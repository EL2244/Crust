import OptimalRounds.General.Transition
import OptimalRounds.Sparse.ThreeRounds.OneColumn

/-!
# The keys of three rounds (Lemma 12.6(a))

Seen from one point of the cipher, the key that comes `j` rounds later is the group `T_j = R⁻ʲ T Rʲ`. The groups `T₀`
and `T₁` are products over words, `T₂` over input columns, and `T₋₁` over output columns. On a column, three consecutive
ones generate its alternating group. So the four keys of three rounds form four layers, in either direction of the
cipher.
-/

noncomputable section
namespace OptimalRounds.Sparse.Design
open Equiv Finset ColumnGraph AESIndependence
open Subgroup (normalizer)

variable {m a b t : ℕ} (σ : Design m a b)

/-- The paper's `T_j`. -/
def keys (j : ℤ) : Subgroup (Perm (State (Fin m × Fin a) b)) := after (σ.round ^ j) (translations _)

/-- The factor of `T_j` on the words in `K`. -/
abbrev keysOn (j : ℤ) (K : Finset (Fin m × Fin a)) := σ.keys j ⊓ supportedOn (Word b) K

theorem keys_zero : σ.keys 0 = translations _ := by rw [keys, zpow_zero, after_one]

theorem after_keys (j : ℤ) : after σ.round (σ.keys j) = σ.keys (j + 1) := by rw [keys, after_after, keys, zpow_add_one]

theorem after_keysOn (j : ℤ) (A : Finset (Fin m)) :
    after σ.round (σ.keysOn j (σ.graph.reverse.words A)) = σ.keysOn (j + 1) (σ.graph.words A) := by
  rw [keysOn, after_inf, after_keys, (σ.columnwise.carries A).after_supportedOn]

/-- The linear layer takes keys to keys, so `T₁ = S⁻¹ T S`. -/
theorem keys_one : σ.keys 1 = after (layer fun _ => σ.sbox) (translations _) := by
  let S : Perm (State (Fin m × Fin a) b) := layer fun _ => σ.sbox
  have linear : σ.round * S⁻¹ ∈ normalizer (translations (State (Fin m × Fin a) b)) := by
    refine linear_normalizes ⟨σ.round * S⁻¹, fun x y => funext fun i => ?_⟩
    change σ.round (S⁻¹ (x + y)) i = σ.round (S⁻¹ x) i + σ.round (S⁻¹ y) i
    have undo (x : State (Fin m × Fin a) b) (i) : σ.sbox (S⁻¹ x i) = x i := σ.sbox.apply_symm_apply _
    simp only [round_apply, undo]
    exact congrFun (map_add (σ.mix _) (fun j => x (_, j)) fun j => y (_, j)) _
  rw [keys, zpow_one, ← inv_mul_cancel_right σ.round S, ← after_after, after_eq_self linear]

/-! ## Products over columns -/

theorem splits_zero (H : ColumnGraph (Fin m × Fin a) m a) : IsProductOver H (σ.keys 0) :=
  σ.keys_zero ▸ splits_translations H

theorem splits_one (H : ColumnGraph (Fin m × Fin a) m a) : IsProductOver H (σ.keys 1) :=
  σ.keys_one ▸ (splits_translations H).after fun _ => carries_layer _ _

theorem splits_two : IsProductOver σ.graph (σ.keys 2) := by
  simpa [after_keys] using (σ.splits_one _).after σ.columnwise.carries

theorem splits_neg_one : IsProductOver σ.graph.reverse (σ.keys (-1)) := by
  rw [keys, zpow_neg_one]
  exact (splits_translations _).after σ.columnwise.inv.carries

/-! ## Local generation -/

/-- By (Generation), `T₀` and `T₁` generate the even permutations of each word. -/
theorem words_le_keysOn (e : Fin a ↪ Fin m × Fin a) :
    each (Fin a) (alternatingGroup (Word b)) ≤
      (σ.keysOn 0 (univ.map e) ⊔ σ.keysOn 1 (univ.map e)).comap (onWords e) := by
  rw [each_eq_iSup, iSup_le_iff]
  intro j
  have word (g : Perm (Word b)) : onWords e (onPart j g) = onPart (e j) g :=
    onWords_eq e (by simp [onPart_apply]) fun x i hi => by rw [onPart_apply, ite_eq_right fun h => hi ⟨j, h.symm⟩]
  have supported (g) : onWords e g ∈ supportedOn (Word b) (univ.map e) := (map_supportedOn e univ).le ⟨g, by simp, rfl⟩
  rw [Subgroup.map_le_iff_le_comap, ← σ.generation, Subgroup.closure_le]
  rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
  · refine Subgroup.mem_sup_left
      ⟨σ.keys_zero.ge ⟨Pi.single (e j) u, Equiv.ext fun x => funext fun i => ?_⟩, supported _⟩
    by_cases hi : i = e j <;> simp [word, onPart_apply, hi]
  · refine Subgroup.mem_sup_right ⟨σ.keys_one.ge (mem_after.2 ⟨Pi.single (e j) u, ?_⟩), supported _⟩
    refine eq_mul_inv_of_mul_eq (Equiv.ext fun x => funext fun i => ?_)
    simp only [word, Perm.mul_apply, layer_apply, onPart_apply]
    by_cases hi : i = e j <;> simp [hi]

/-- **Lemma 12.6(a).** On an input column, `T₀`, `T₁` and `T₂` generate the alternating group. -/
theorem generate_input (ha : 2 ≤ a) (hb : 3 ≤ b) (c : Fin m) : altOn (Word b) (σ.graph.words {c}) ≤
    σ.keysOn 0 (σ.graph.words {c}) ⊔ σ.keysOn 1 (σ.graph.words {c}) ⊔ σ.keysOn 2 (σ.graph.words {c}) := by
  let input : Fin a ↪ Fin m × Fin a := ⟨fun j => (c, j), fun _ _ h => congrArg Prod.snd h⟩
  let output := input.trans σ.shuffle.toEmbedding
  have input_apply (j) : input j = (c, j) := rfl
  have inputs : univ.map input = σ.graph.words {c} := by ext ⟨c', j⟩; simp [input_apply, eq_comm]
  have outputs : univ.map output = σ.graph.reverse.words {c} := by rw [← map_map, inputs]; ext; simp
  let column : Perm (Fin a → Word b) := (σ.mix c).toEquiv * layer fun _ => σ.sbox
  have restrict (x) : σ.round x ∘ output = column (x ∘ input) := funext (σ.round_shuffle x c)
  have conj (g) : σ.round * onWords input g * σ.round⁻¹ = onWords output (column * g * column⁻¹) := by
    refine (onWords_eq output (σ.round.surjective.forall.2 fun x j => ?_)
      (σ.round.surjective.forall.2 fun x i hi => ?_)).symm
    · have inside : onWords input g x ∘ input = g (x ∘ input) := funext (onWords_inside input g x)
      simpa [restrict x, inside] using congrFun (restrict (onWords input g x)) j
    · have other : (σ.shuffle.symm i).1 ≠ c := fun h => hi ⟨(σ.shuffle.symm i).2, by simp [output, input, ← h]⟩
      have outside (j) := onWords_outside (i := ((σ.shuffle.symm i).1, j)) input g x (by simp [input_apply, other.symm])
      simp [round_apply, outside]
  -- The words before the round come from `T₀` and `T₁`. The words after it come from `T₁` and `T₂`.
  have before := inputs ▸ σ.words_le_keysOn input
  have afterwards : after column (each (Fin a) (alternatingGroup (Word b))) ≤
      (σ.keysOn (0 + 1) (σ.graph.words {c}) ⊔ σ.keysOn (1 + 1) (σ.graph.words {c})).comap (onWords input) := by
    intro g hg
    rw [Subgroup.mem_comap, ← after_keysOn, ← after_keysOn, ← after_sup, mem_after, conj, ← outputs]
    exact σ.words_le_keysOn output (mem_after.1 hg)
  conv_lhs => rw [← inputs, ← map_altOn, altOn_univ,
    ← words_generate ha (by simpa using Nat.pow_le_pow_right two_pos hb) (σ.mds c) σ.sbox]
  exact Subgroup.map_le_iff_le_comap.2 (sup_le (before.trans (Subgroup.comap_mono le_sup_left))
    (afterwards.trans (Subgroup.comap_mono (sup_le_sup_right le_sup_right _))))

/-- One round earlier, the same holds on an output column. -/
theorem generate_output (ha : 2 ≤ a) (hb : 3 ≤ b) (c : Fin m) : altOn (Word b) (σ.graph.reverse.words {c}) ≤
    σ.keysOn (-1) (σ.graph.reverse.words {c}) ⊔ σ.keysOn 0 (σ.graph.reverse.words {c}) ⊔
      σ.keysOn 1 (σ.graph.reverse.words {c}) := by
  rw [← after_le_after (g := σ.round), (σ.columnwise.carries _).after_altOn]
  simp only [after_sup, after_keysOn]
  exact σ.generate_input ha hb c

/-! ## Three rounds as four layers -/

theorem four_layers (ha : 2 ≤ a) (hb : 3 ≤ b) : FourLayers σ.graph [σ.keys 2, σ.keys 1, σ.keys 0, σ.keys (-1)] ∧
    FourLayers σ.graph.reverse [σ.keys (-1), σ.keys 0, σ.keys 1, σ.keys 2] := by
  refine ⟨⟨rfl, by simp [splits_two, splits_one, splits_zero], fun c => (σ.generate_input ha hb c).trans ?_,
    fun c => (σ.generate_output ha hb c).trans ?_⟩, ⟨rfl, by simp [splits_neg_one, splits_one, splits_zero],
    fun c => (σ.generate_output ha hb c).trans ?_, fun c => (σ.generate_input ha hb c).trans ?_⟩⟩
  all_goals exact sup_le (sup_le (le_generatedOn (by simp)) (le_generatedOn (by simp))) (le_generatedOn (by simp))

theorem avg_keys (j : ℤ) (f : TupleSpace (State (Fin m × Fin a) b) t) :
    (tuples _ t).avg (σ.keys j) f = tuples _ t (σ.round ^ j)⁻¹ (keyAverage _ t (tuples _ t (σ.round ^ j) f)) := by
  rw [← OrthRep.map_avg_after, OrthRep.inv_apply_apply, keys]

/-- `𝓔₃ = R² Y R`. -/
theorem three_rounds_forward (f : TupleSpace (State (Fin m × Fin a) b) t) : cipherOp t σ.round 3 f =
    tuples _ t σ.round (tuples _ t σ.round
      (sweep (tuples _ t) [σ.keys 2, σ.keys 1, σ.keys 0, σ.keys (-1)] (tuples _ t σ.round f))) := by
  simp [cipherOp, avg_keys, zpow_two, sq, OrthRep.mul_apply]

/-- `𝓔₃* = R⁻¹ Y* R⁻²`. -/
theorem three_rounds_backward (f : TupleSpace (State (Fin m × Fin a) b) t) : cipherOp t σ.round⁻¹ 3 f =
    tuples _ t σ.round⁻¹ (sweep (tuples _ t) [σ.keys (-1), σ.keys 0, σ.keys 1, σ.keys 2]
      (tuples _ t σ.round⁻¹ (tuples _ t σ.round⁻¹ f))) := by
  simp [cipherOp, avg_keys, zpow_two, sq, OrthRep.mul_apply]

end OptimalRounds.Sparse.Design
