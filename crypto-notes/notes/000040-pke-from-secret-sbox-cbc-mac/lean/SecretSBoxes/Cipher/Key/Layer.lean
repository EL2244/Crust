import SecretSBoxes.Cipher.Key.Equations
import SecretSBoxes.Cipher.Key.Search

/-!
# Recovering a layer of S-boxes (Lemma 9.10)

The entries of the S-boxes are the unknowns of a linear system, and we search its solutions for one that consists of
permutations. The paper gives the circuit all the equations. Here any equations that imply the others will do.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Finset

variable {K w : ℕ}

/-- An equation names an output word, two columns and a bit. -/
abbrev Equation (K w : ℕ) : Type := Fin K × Column K w × Column K w × Fin w

/-- The difference of its two sides. -/
def Equation.form (L : Column K w ≃+ Column K w) : Equation K w → (Fin K → Table w) →+ F2
  | (i, a, a', b) =>
    let side (a : Column K w) : (Fin K → Table w) →+ F2 :=
      .mk' (fun T => L (fun j => T j (a j)) i b) fun T U => congrFun₂ (map_add L (fun j => T j (a j)) fun j => U j (a j)) i b
    .mk' (fun T => side a T - side a' T) fun T U => by rw [map_add, map_add, add_sub_add_comm]

theorem fibreParity_degree (j : Fin K) : HasDegreeLEIn bits (fun T : Fin K → Table w => fibreParity (T j)) w := by
  have entry (v : Word w) (b : Idx (Word w)) : HasDegreeLEIn bits (fun T : Fin K → Table w => bit b (T j v)) 1 :=
    .coord (v := bits (α := Fin K → Table w)) ⟨j, v, b⟩
  refine .sum fun v _ => ((HasDegreeLEIn.prod (I := univ) fun b _ => ((entry v b).add (entry 0 b)).add (.const 1)).congr
    fun T => (ite_eq_prod_bits _ _).symm).mono ?_
  rw [← card_eq_sum_ones, card_univ, card_idx, len_fun, len_F2, Fintype.card_fin, mul_one]

/-- From true equations that imply all the others, `A` computes S-boxes that give the same outputs as the secret ones, up
to a permutation of each word. -/
def RecoversLayer (L : Column K w ≃+ Column K w) (A : (Fin K → Column K w → Column K w → F2) → Fin K → Table w) : Prop :=
  ∀ S R, (∀ i a a', R i a a' = 1 → layer L S a i = layer L S a' i) → (∀ i, Spans (layer L S · i) (R i · · = 1)) →
    ∃ T β : Fin K → SBox w, (∀ j, A R j = T j) ∧ ∀ a i, layer L T a i = β i (layer L S a i)

/-- **Lemma 9.10.** -/
theorem recover_layer (hK : 2 ≤ K) : ∃ s, PolyInN s ∧ ∀ w (L : Column K w ≃+ Column K w), EntriesInvertible L →
    ∃ A, HasCirc A (s w) ∧ RecoversLayer L A := by
  obtain ⟨j₀, j₁, distinct⟩ : ∃ j₀ j₁ : Fin K, j₁ ≠ j₀ := ⟨⟨0, by omega⟩, ⟨1, hK⟩, by simp⟩
  refine ⟨fun w => N w * (Fintype.card (Equation K w) + 1) *
    (2 * eliminationSize (Fintype.card (Equation K w)) (len (Fin K → Table w)) + N w * (2 * w + 1) + 2 +
      3 * len (Fin K → Table w)), by poly_in_N, fun w L invertible => ?_⟩
  have entry (v : Word w) := wires fun T : Fin K → Table w => T j₀ v
  have test : HasCirc (fun T : Fin K → Table w => fibreParity (T j₀)) (N w * (2 * w + 1)) :=
    (HasCirc.sum univ fun v _ => (entry v).eqTest (entry 0)).mono (by simp [len_fun, len_F2])
  obtain ⟨search, size, finds⟩ := exists_search (Equation.form L) test (fibreParity_degree j₀)
  refine ⟨fun R => search fun e => R e.1 e.2.1 e.2.2.1, size.comp_proj (by fun_prop), fun S R sound spans => ?_⟩
  -- The secret S-boxes are a solution that passes the test, so the search finds such a solution.
  obtain ⟨solves, odd⟩ := finds (fun e => R e.1 e.2.1 e.2.2.1) (fun j => S j)
    (fun (i, a, a', b) chosen => sub_eq_zero.2 (congrFun (sound i a a' chosen) b)) (fibreParity_sbox _)
  have solution := isSolution_of_spans spans fun i a a' b chosen => sub_eq_zero.1 (solves (i, a, a', b) chosen)
  let T (j : Fin K) : SBox w := .ofBijective _ (solution.injective invertible distinct odd j).bijective_of_finite
  obtain ⟨β, relabels⟩ := IsSolution.exists_relabelling (T := T) solution
  exact ⟨T, β, fun _ => rfl, relabels⟩

end SecretSBoxes.Cipher
