import PlainMinRank.Decomposition.Widen
import PlainMinRank.Relations.Planting
import PlainMinRank.Rules.Compression

/-!
# The two steps of Lemma 22.2

A decomposition turns a few uniform matrices into many more members than rows. Put the families of a planted relation in their
place, and the long families satisfy a relation of the same form (`lengthen`). Multiplying it by two vectors that annihilate the
noise leaves one equation for each member (`system`).

The paper first shortens the secret of the decomposition with another pad, and then blows up again. That is needed only if the
relation has very few members.
-/

noncomputable section
namespace PlainMinRank.Relations
open Complexity Matrix
open scoped Kronecker

/-- The lists of families that satisfy the equation of a planted relation, with inner dimensions `(a, a)`. -/
def related (J X : Type) [Fintype X] (I a : ℕ) : Set (Option (Fin I) → J → Matrix X X F2) :=
  {U | ∃ (i : Fin I → Fin I) (A B : Fin I → Matrix X X F2),
    (fun j => U none j + ∑ k, A k * U (some (i k)) j * B k) ∈ compression a a}

variable {J X : Type} [Fintype J] [Fintype X] {𝒟 : Tests} {ε ε' : ℝ} {I a e r : ℕ}

/-- If `e` bits join the rows, `e` bits join the columns and `2e` bits stay in the middle, then every cut is within `e` bits of an
end of the middle. So narrow noise becomes a compression family. -/
theorem widen_mem_compression {H : Type} {E : Fin (2 ^ (e + (e + e + e))) → Matrix H H F2}
    (h : E ∈ narrow Fin.val (e + (e + e + e)) r) :
    widen E ∈ compression (2 ^ e * ((e + (e + e + e) + 1) * r)) (2 ^ e * ((e + (e + e + e) + 1) * r)) := by
  obtain ⟨F, rfl, rank⟩ := sort_narrow h (fun b : Bool => e + cond b 0 (e + e)) (fun _ => e) fun c hc => by
    simp only [Bool.exists_bool, Bool.cond_true, Bool.cond_false]
    omega
  obtain ⟨L, R, left⟩ := ((rank true).widen (c := 0) (Nat.zero_le _)).split (fun _ => 0) Fin.val (by simp) (by simp)
  obtain ⟨Y, Z, right⟩ := ((rank false).widen (c := e + e) le_rfl).split Fin.val (fun _ => 0) (by simp) Fin.isLt
  exact ⟨L 0, fun j => R j, fun j => Y j, Z 0, fun j => by rw [Fintype.sum_bool, map_add, Pi.add_apply, left, right]⟩

/-- **Equation (22.3).** The relation survives when all families are blown up with the same `Ξ`, and noise is added. -/
theorem kronecker_mem_related {J' X' : Type} [Fintype X'] {a' : ℕ} {U : Option (Fin I) → J → Matrix X X F2}
    (h : U ∈ related J X I a) (Ξ : J → J' → Matrix X' X' F2) {E : Option (Fin I) → J' → Matrix (X × X') (X × X') F2}
    (thin : ∀ i, E i ∈ compression r r) (size : a * Fintype.card X' + (r + I * r) ≤ a') :
    (fun i => kroneckerFamily Ξ (U i) + E i) ∈ related J' (X × X') I a' := by
  classical
  obtain ⟨i, A, B, noise⟩ := h
  have total := add_mem_compression (kroneckerFamily_mem_compression noise Ξ) (add_mem_compression (thin none)
    (sum_mem_compression Finset.univ fun k _ => mul_mul_mem_compression (thin (some (i k))) (A k ⊗ₖ 1) (B k ⊗ₖ 1)))
  rw [Finset.card_univ, Fintype.card_fin] at total
  refine ⟨i, fun k => A k ⊗ₖ 1, fun k => B k ⊗ₖ 1, Set.mem_of_eq_of_mem (funext fun j => ?_) (compression_mono size size total)⟩
  have sums (f) (T : Fin I → Matrix X X F2) : (∑ k, T k) ⊗ₖ Ξ f j = ∑ k, T k ⊗ₖ Ξ f j :=
    (kroneckerBilinear (R := F2)).map_sum₂ _ T _
  simp only [Pi.add_apply, Finset.sum_apply, kroneckerFamily_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, add_kronecker, sums, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  abel

/-- **Steps 1 to 3.** Each family of the relation takes the place of the uniform matrices in one sample of a decomposition. The
samples share their public coefficients. -/
theorem lengthen {D K : ℕ} (relation : 𝒟.PseudorandomIn ε (related J (Fin D) I a))
    (family : 𝒟.Decomposition ε' (e + (e + e + e)) D K r) (members : K ≤ Fintype.card J) :
    𝒟.PseudorandomIn (ε + (I + 1 : ℕ) * ε')
      (related (Fin (2 ^ (e + e))) (Fin D × Fin (2 ^ e)) I ((a + (I + 1) * ((e + (e + e + e) + 1) * r)) * 2 ^ e)) := by
  obtain ⟨ι, _, ρ, ν, card, small, family⟩ := family
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le (card.trans members)
  have copies := (Tests.Pseudorandom.iid (μ := ρ) (μ' := ν.prod (unif (ι → Mat D D))) (σ := fun Γ => Γ)
    (Y := fun Γ s => widen fun θ => codeword s.2 (Γ θ) + s.1 θ) (family.image widen widen_surjective) (Option (Fin I))).near_unif
  rw [Fintype.card_option, Fintype.card_fin, Law.iid, Law.pi_prod, ← unif_pi] at copies
  have short : 𝒟.PseudorandomIn ε (related ι (Fin D) I a) := relation.image (.mk' (fun U i f => U i (pick f)) fun _ _ => rfl)
    pick.injective.surjective_comp_right.comp_left fun U ⟨i, A, B, h⟩ => ⟨i, A, B, submatrix_mem_compression h pick id id⟩
  refine (Tests.Mimics.bind (ρ.prod (Law.pi fun _ : Option (Fin I) => ν)) fun s hs =>
    short.map (fun U i => widen fun θ => codeword (U i) (s.1 θ) + s.2 i θ) fun U hU => ?_).trans (copies.congr (by same_law) rfl)
  let Ξ (f : ι) (j : Fin (2 ^ (e + e))) : Mat (2 ^ e) (2 ^ e) := .of fun x y => s.1 (digits (x, digits (j, y))) f
  have thin (i) := widen_mem_compression (small _ (Law.mem_support_pi.1 (Law.mem_support_prod.1 hs).2 i))
  refine Set.mem_of_eq_of_mem (funext fun i => ?_) (kronecker_mem_related hU Ξ thin (le_of_eq (by rw [Fintype.card_fin]; ring)))
  ext j x y
  simp only [widen_apply, kroneckerFamily_apply, codeword, Matrix.sum_apply, Pi.add_apply, Matrix.add_apply, add_left_inj]
  exact Finset.sum_congr rfl fun f _ => mul_comm (Ξ f j x.2 y.2) (U i f x.1 y.1)

/-- Projections onto disjoint blocks of coordinates. -/
theorem exists_blocks (ι : Type) [Fintype ι] [DecidableEq ι] [DecidableEq X] {side : ℕ}
    (fits : Fintype.card ι * Fintype.card X ≤ side) :
    ∃ P : ι → Matrix X (Fin side) F2, ∀ i i', P i * (P i')ᵀ = if i = i' then 1 else 0 := by
  obtain ⟨place⟩ : Nonempty (ι × X ↪ Fin side) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  refine ⟨fun i => (1 : Mat side side).submatrix (fun x => place (i, x)) id, fun i i' => Matrix.ext fun x y => ?_⟩
  change ((1 : Mat side side) * (1 : Mat side side)ᵀ) (place (i, x)) (place (i', y)) = _
  by_cases same : i = i' <;> simp [Matrix.one_apply, place.injective.eq_iff, same]

omit [Fintype J] in
/-- If the diagonal blocks of some equations are related, the equations have a solution with one term of rank one for each term of
the relation. It comes from two vectors `u` and `v` that annihilate the common factors of the noise. -/
theorem solvable_of_related [DecidableEq X] {side : ℕ} {P : Option (Fin I) → Matrix X (Fin side) F2}
    (blocks : ∀ i i', P i * (P i')ᵀ = if i = i' then 1 else 0) (thin : a < Fintype.card X) {H : J → Mat side side}
    (h : (fun i j => P i * H j * (P i)ᵀ) ∈ related J X I a) : H ∈ solvable J side (I + 1) := by
  obtain ⟨i, A, B, L, R, Y, Z, noise⟩ := h
  obtain ⟨u, u', hu, inv⟩ := exists_annihilator (Fin 1) L (by simp; omega)
  obtain ⟨v, v', hv, inv'⟩ := exists_annihilator (Fin 1) Zᵀ (by simp; omega)
  have one (x y : Mat 1 side) : (xᵀ * y).rank ≤ 1 := rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩
  refine ⟨(u * P none)ᵀ * (v * P none) + ∑ k, (u * A k * P (some (i k)))ᵀ * (v * (B k)ᵀ * P (some (i k))), fun j => ?_,
    fun zero => ?_, (rank_add_le _ _).trans ?_⟩
  · have term (T : Mat side side) (x y : Mat 1 side) : trace (T * (xᵀ * y)ᵀ) = trace (x * T * yᵀ) := by
      rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have hv : Z * vᵀ = 0 := by simpa using congrArg transpose hv
    have vanish : u * (L * R j + Y j * Z) * vᵀ = 0 := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc u L, hu]
      simp [Matrix.mul_assoc, hv]
    rw [← noise] at vanish
    simp only [innerProduct_eq_trace, transpose_add, transpose_sum, Matrix.mul_add, Matrix.mul_sum, trace_add, trace_sum, term]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, trace_add, trace_sum, trace_zero, transpose_mul,
      transpose_transpose, Matrix.mul_assoc] using congrArg trace vanish
  · -- The first diagonal block of the solution is `uᵀ v`, which is not zero.
    have corner := congrArg (fun W : Mat side side => (W * (P none)ᵀ * v')ᵀ * (P none)ᵀ * u') zero
    have block (i i') (T : Matrix X (Fin 1) F2) : P i * ((P i')ᵀ * T) = if i = i' then T else 0 := by
      rw [← Matrix.mul_assoc, blocks]; split_ifs <;> simp
    have : (1 : Mat 1 1) = 0 := by simpa [Matrix.add_mul, Matrix.sum_mul, Matrix.mul_assoc, block, inv, inv'] using corner
    simpa using congrFun (congrFun this 0) 0
  · rw [Nat.add_comm I]
    exact Nat.add_le_add (one _ _) ((rank_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => one _ _).trans_eq (by simp)))

/-- **Step 4.** The members of the families become the diagonal blocks of the equations, and the other entries are uniform. -/
theorem system {Q side : ℕ} (relation : 𝒟.PseudorandomIn ε (related J X I a)) (thin : a < Fintype.card X)
    (equations : Q ≤ Fintype.card J) (fits : (I + 1) * Fintype.card X ≤ side) :
    𝒟.PseudorandomIn ε (solvable (Fin Q) side (I + 1)) := by
  classical
  obtain ⟨pick⟩ : Nonempty (Fin Q ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa using equations)
  obtain ⟨P, blocks⟩ := exists_blocks (X := X) (Option (Fin I)) (side := side) (by simpa using fits)
  refine fewer_equations ((relation.lift (W := J → Mat side side)
    (.mk' (fun H i j => P i * H j * (P i)ᵀ) fun _ _ => funext₂ fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul])
    fun U => ⟨fun j => ∑ i, (P i)ᵀ * U i j * P i, funext₂ fun i j => ?_⟩).weaken fun _ => solvable_of_related blocks thin) pick
  calc P i * (∑ i', (P i')ᵀ * U i' j * P i') * (P i)ᵀ = ∑ i', P i * (P i')ᵀ * U i' j * (P i' * (P i)ᵀ) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = _ := by simp [blocks, -Fintype.sum_option]

end PlainMinRank.Relations
