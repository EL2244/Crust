import SecretSBoxes.Cipher.Middle

/-!
# The linear system for one layer of S-boxes

Secret S-boxes `S` are followed by a known linear map `L`. If two columns give the same word at some output, then we have
a linear equation in the entries of the S-boxes. This file is about the solutions of all these equations together (Step 1
of Lemma 9.10). A solution that consists of permutations is as good as `S`, and a test of degree `w` tells that it does.
-/

noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Finset Function

variable {K w : ℕ}

/-- A sum of lookups, one for each word of a column. -/
def lookups {G : Type} [AddCommMonoid G] (t : Fin K → Word w → G) (a : Column K w) : G := ∑ j, t j (a j)

/-- The equations between the pairs of columns in `R` imply those between all pairs with the same value of `f`. -/
def Spans (f : Column K w → Word w) (R : Column K w → Column K w → Prop) : Prop :=
  ∀ t : Fin K → Word w → F2, (∀ a a', R a a' → lookups t a = lookups t a') → ∀ a a', f a = f a' → lookups t a = lookups t a'

/-- The tables `T` solve all the equations for `S`. -/
def IsSolution (L : Column K w ≃+ Column K w) (S : Fin K → SBox w) (T : Fin K → Table w) : Prop :=
  ∀ i a a', layer L S a i = layer L S a' i → L (fun j => T j (a j)) i = L (fun j => T j (a' j)) i

variable {L : Column K w ≃+ Column K w} {S : Fin K → SBox w} {T : Fin K → Table w}

theorem isSolution_of_spans {R : Fin K → Column K w → Column K w → Prop} (spans : ∀ i, Spans (layer L S · i) (R i))
    (solves : ∀ i a a' b, R i a a' → L (fun j => T j (a j)) i b = L (fun j => T j (a' j)) i b) : IsSolution L S T := by
  refine fun i a a' same => funext fun b => ?_
  have bit (a : Column K w) : L (fun j => T j (a j)) i b = lookups (fun j v => entry L i j (T j v) b) a := by
    rw [apply_eq_sum_entries, Finset.sum_apply, lookups]
  rw [bit, bit]
  exact spans i _ (fun a a' related => by rw [← bit, ← bit, solves i a a' b related]) a a' same

/-- A solution that consists of permutations gives the same outputs as `S`, up to a permutation of each word. -/
theorem IsSolution.exists_relabelling {T : Fin K → SBox w} (solution : IsSolution L S fun j => T j) :
    ∃ β : Fin K → SBox w, ∀ a i, layer L T a i = β i (layer L S a i) := by
  let β (i : Fin K) : Table w := fun s => layer L T ((layer L S).symm fun _ => s) i
  have factors (a i) : layer L T a i = β i (layer L S a i) := solution i _ _ (by rw [Equiv.apply_symm_apply])
  have onto (i) : Surjective (β i) := fun s =>
    ⟨_, (factors ((layer L T).symm fun _ => s) i).symm.trans (by rw [Equiv.apply_symm_apply])⟩
  exact ⟨fun i => .ofBijective (β i) (onto i).bijective_of_finite, factors⟩

/-- If one table of a solution has a collision, then in every other table all words collide in pairs: change two words of
a column so that the changes cancel under `S`. -/
theorem IsSolution.pairs_up (solution : IsSolution L S T) (invertible : EntriesInvertible L) {j l : Fin K} (other : l ≠ j)
    {v v' : Word w} (differ : v ≠ v') (collide : T j v = T j v') :
    ∃ partner : Word w → Word w, Involutive partner ∧ ∀ u, partner u ≠ u ∧ T l (partner u) = T l u := by
  let A := invertible.summand S j
  let pair (v u : Word w) : Column K w := fun m => if m = j then v else if m = l then u else 0
  have two (t : Fin K → Table w) (v u v' u' : Word w) :
      ∑ m, t m (pair v u m) = ∑ m, t m (pair v' u' m) ↔ t j v + t l u = t j v' + t l u' := by
    rw [← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_add j l other.symm fun m h => by simp [pair, h.1, h.2]]
    simp only [pair, ite_true, ite_eq_right other]
    rw [← add_sub_add_comm, sub_eq_zero]
  refine ⟨fun u => (A l).symm (A j v + A j v' + A l u), fun u => by simp, fun u => ⟨fun fixed => differ ?_, ?_⟩⟩
  · rw [Equiv.symm_apply_eq] at fixed
    exact (A j).injective (LinearBits.add_eq_zero.1 (add_right_cancel (fixed.trans (zero_add _).symm)))
  · have same := solution j (pair v ((A l).symm (A j v + A j v' + A l u))) (pair v' u) <| by
      rw [invertible.layer_eq_sum, invertible.layer_eq_sum]
      exact (two (fun m => A m) _ _ _ _).2 (by rw [Equiv.apply_symm_apply, add_assoc, add_add_cancel_left])
    rw [apply_eq_sum_entries, apply_eq_sum_entries L] at same
    replace same := (two (fun m x => entry L j m (T m x)) _ _ _ _).1 same
    rw [collide] at same
    exact (invertible j l).1 (add_left_cancel same)

/-- The number of words that a table sends where it sends 0, modulo 2. It has degree `w` in the bits of the table, and it
takes the place of the paper's determinant. -/
def fibreParity (T : Table w) : F2 := ∑ v, if T v = T 0 then 1 else 0

theorem fibreParity_sbox (S : SBox w) : fibreParity S = 1 := by simp [fibreParity]

theorem IsSolution.injective (solution : IsSolution L S T) (invertible : EntriesInvertible L) {j₀ j₁ : Fin K}
    (distinct : j₁ ≠ j₀) (odd : fibreParity (T j₀) = 1) (j : Fin K) : Injective (T j) := by
  have others {j} (other : j₀ ≠ j) : Injective (T j) := fun v v' collide => by_contra fun differ => by
    obtain ⟨partner, involutive, pairs⟩ := solution.pairs_up invertible other differ collide
    refine one_ne_zero (odd.symm.trans (sum_ninvolution partner (fun u => ?_) (fun u _ => (pairs u).1)
      (fun _ => mem_univ _) involutive))
    rw [(pairs u).2]
    exact CharTwo.add_self_eq_zero _
  obtain rfl | other := eq_or_ne j₀ j
  · refine fun v v' collide => by_contra fun differ => ?_
    obtain ⟨partner, -, pairs⟩ := solution.pairs_up invertible distinct differ collide
    exact (pairs 0).1 (others distinct.symm (pairs 0).2)
  · exact others other

end SecretSBoxes.Cipher
