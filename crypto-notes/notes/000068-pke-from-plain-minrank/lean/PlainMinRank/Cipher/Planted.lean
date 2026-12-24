import PlainMinRank.Cipher.Syndromes
import PlainMinRank.Rules.Monotone

/-!
# Planted low-rank systems from MinRank (Lemma 13.4(a))

Each linear function is written into a matrix together with its value, so that the equation becomes homogeneous. The solution is
the noise, with a border that holds the secret and a 1.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Matrix

variable {𝒟 : Tests} {ε : ℝ} {n r Q : ℕ}

/-- The matrix with `c` in the corner, the first `2n` entries of `z` on the border, and the others inside. -/
def bordered (c : F2) (z : Fin (n + n) ⊕ Fin n × Fin n → F2) : Mat (n + 1) (n + 1) :=
  .of fun i j => i.cases (j.cases c fun j => z (.inl (j.castAdd n)))
    fun i => j.cases (z (.inl (i.natAdd n))) fun j => z (.inr (i, j))

theorem innerProduct_bordered (c c' : F2) (z z' : Fin (n + n) ⊕ Fin n × Fin n → F2) :
    innerProduct (bordered c z) (bordered c' z') = c * c' + z ⬝ᵥ z' := by
  simp only [innerProduct, bordered, of_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib,
    dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  abel

theorem rank_bordered_le (x : Str (n + n) × Mat n r × Mat r n) : (bordered 1 (solution x)).rank ≤ r + 2 := by
  refine (rank_le_card_of_eq_sum (Finset.univ : Finset (Option (Option (Fin r))))
    (fun k i => i.cases (k.elim 1 0) fun i => k.elim 0 (·.elim (x.1 (i.natAdd n)) (x.2.1 i)))
    (fun k j => j.cases (k.elim 1 (·.elim 1 0)) fun j => k.elim (x.1 (j.castAdd n)) (·.elim 0 (x.2.2 · j)))
    fun i j => ?_).trans (by simp)
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [bordered, solution, Matrix.mul_apply]

/-- The border has room for a secret of `2n` bits. -/
theorem Tests.Near.exists_bordered (hard : 𝒟.Near ε (minRank n n (n + n) r) (unif _)) (few : Q + r ≤ n * n) :
    ∃ P : Law (Fin Q → Mat (n + 1) (n + 1)), 𝒟.Near (ε + 1 / 2 ^ r) P (unif _) ∧
      ∀ H ∈ P.support, ∃ W, (∀ i, innerProduct (H i) W = 0) ∧ W 0 0 = 1 ∧ W.rank ≤ r + 2 := by
  let system : Matrix (Fin Q) (Fin (n + n) ⊕ Fin n × Fin n) F2 × Str Q →+ Fin Q → Mat (n + 1) (n + 1) :=
    .mk' (fun x k => bordered (x.2 k) (x.1 k)) fun _ _ => by
      ext k i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> rfl
  have onto : Function.Surjective system := fun H =>
    ⟨(.of fun k => Sum.elim (Fin.addCases (fun j => H k 0 j.succ) fun i => H k i.succ 0) fun p => H k p.1.succ p.2.succ,
      fun k => H k 0 0), by
      ext k i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [system, bordered, -Fin.natAdd_eq_addNat]⟩
  refine ⟨_, ((hard.syndromes (by simpa using few)).map system).congr rfl (law_of_surjective system onto), fun _ h => ?_⟩
  simp only [PlainMinRank.syndromes, Law.mem_support_map, Law.mem_support_bind, mem_support_law] at h
  obtain ⟨_, ⟨_, ⟨x, rfl⟩, H, rfl⟩, rfl⟩ := h
  refine ⟨bordered 1 (solution x), fun i => (innerProduct_bordered _ _ _ _).trans ?_, rfl, rank_bordered_le x⟩
  rw [mul_one]
  exact ZModModule.add_self _

/-- **Lemma 13.4(a).** Deleting a row and a column makes room for the border. -/
theorem Tests.Near.exists_planted {m : ℕ} [NeZero m] (hard : 𝒟.Near ε (minRank m m m r) (unif _))
    (few : Q + r + (m + m) ≤ m * m) : ∃ P : Law (Fin Q → Mat m m), 𝒟.Near (ε + 1 / 2 ^ r) P (unif _) ∧
      ∀ H ∈ P.support, ∃ W, (∀ i, innerProduct (H i) W = 0) ∧ W 0 0 = 1 ∧ W.rank ≤ r + 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (NeZero.pos m)
  exact (hard.minRank_mono n.le_succ n.le_succ (show n + 1 ≤ n + n by rcases n with _ | n <;> omega) le_rfl).exists_bordered
    (by linarith)

end PlainMinRank
