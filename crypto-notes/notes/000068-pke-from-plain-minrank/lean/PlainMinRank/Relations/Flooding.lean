import PlainMinRank.Relations.Contraction
import PlainMinRank.Uniform.Absorb
import PlainMinRank.Rules.Monotone

/-!
# Making one factor of the noise uniform (Lemmas 11.3 and 11.4)

To make `Y` uniform in the noise `L R j + Y j X`, we would add `Q j X` with uniform `Q j`. But `X` is secret. So a pseudorandom
matrix is attached to each family of the relation, in such a way that the secret combination of these matrices can serve as `X`.
Adding `Q j` times its matrix to each family then has the desired effect.
-/

noncomputable section
namespace PlainMinRank.Relations
open Complexity Matrix

variable {ι G J p m A C : Type} [Fintype ι] [Fintype G] {𝒟 : Tests} {ε ε' : ℝ} {K K' c a w r n : ℕ}

theorem mul_codeword [Fintype A] (N : Matrix C A F2) (B : ι → Matrix A m F2) (ψ : ι → F2) :
    N * codeword B ψ = codeword (fun i => N * B i) ψ := map_codeword (addMonoidHomMulLeft N) B ψ

theorem vecMul_ne_zero [DecidableEq ι] {u : Matrix ι G F2} {u' : Matrix G ι F2} (inv : u * u' = 1) {ψ : ι → F2} (ne : ψ ≠ 0) :
    ψ ᵥ* u ≠ 0 := fun zero => ne (by simpa [vecMul_vecMul, inv] using congrArg (· ᵥ* u') zero)

/-- All combinations in a large subspace are compression families. -/
theorem exists_combinations {S : G → J → Matrix p m F2} (h : S ∈ contracted c a w) (ι : Type) [Fintype ι] [DecidableEq ι]
    (room : Fintype.card ι + c ≤ Fintype.card G) :
    ∃ (u : Matrix ι G F2) (u' : Matrix G ι F2) (B : G → Matrix (Fin w) m F2), u * u' = 1 ∧
      ∀ ψ, ∃ (L : Matrix p (Fin a) F2) (R : J → Matrix (Fin a) m F2) (Y : J → Matrix p (Fin w) F2),
        ∀ j, codeword S (ψ ᵥ* u) j = L * R j + Y j * codeword B (ψ ᵥ* u) := by
  obtain ⟨C, Z, L, R, Y, B, h⟩ := h
  obtain ⟨u, u', kills, inv⟩ := exists_annihilator ι C (by simpa using room)
  refine ⟨u, u', B, inv, fun ψ => ⟨L, fun j => codeword (R · j) (ψ ᵥ* u), Y, fun j => ?_⟩⟩
  rw [show S = (fun g => codeword Z (C g)) + fun g j => L * R g j + Y j * B g from funext h, codeword_add_left, ← codeword_vecMul,
    vecMul_vecMul, kills, vecMul_zero, codeword_zero, zero_add, mul_codeword, mul_codeword, ← codeword_add_left]
  exact Finset.sum_apply _ _ _

variable [Finite J] [Fintype p] [Fintype m]

/-- **Lemma 11.2(b),** for one member: a pseudorandom list of matrices with a combination of low rank. -/
theorem lowRank (h : 𝒟.HomogeneousRelation (V := G → J → Matrix p m F2) ε K (contracted c a w)) (j : J)
    (room : c < Fintype.card G) : 𝒟.HomogeneousRelation ε (K * Fintype.card G) {E : Matrix p m F2 | E.rank ≤ a + w} := by
  refine (Tests.HomogeneousRelation.flatten (noise := {E : J → Matrix p m F2 | (E j).rank ≤ a + w})
    (h.mono le_rfl le_rfl fun S hS => ?_)).image (Pi.evalAddMonoidHom _ j) (Function.surjective_eval j) fun _ h => h
  obtain ⟨u, u', B, inv, h⟩ := exists_combinations hS (Fin 1) (by rw [Fintype.card_fin]; omega)
  obtain ⟨L, R, Y, h⟩ := h 1
  refine ⟨1 ᵥ* u, vecMul_ne_zero inv fun h => one_ne_zero (congrFun h 0), ?_⟩
  rw [Set.mem_ofPred_eq, h]
  exact (rank_add_le _ _).trans (Nat.add_le_add (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩) (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩))

/-- **Lemma 11.3: row spaces add.** Add a random image of the list `B` to a list with a combination of low rank. The rows of that
combination then span those of the same combination of `B`. -/
theorem absorb [Fintype A] [Fintype C]
    (h : 𝒟.PseudorandomIn ε {F : ι → Matrix C m F2 | ∃ ψ, ψ ≠ 0 ∧ (codeword F ψ).rank ≤ r}) (B : ι → Matrix A m F2)
    (room : Fintype.card A + r + n ≤ Fintype.card C) :
    𝒟.PseudorandomIn (1 / 2 ^ n + ε)
      {F : ι → Matrix C m F2 | ∃ ψ, ψ ≠ 0 ∧ ∃ N : Matrix A C F2, N * codeword F ψ = codeword B ψ} := by
  classical
  obtain ⟨N, T₀, -, inv⟩ := exists_annihilator A (0 : Matrix C (Fin 0) F2) (by rw [Fintype.card_fin]; omega)
  obtain ⟨ψ₀, ne₀, -⟩ := h.choose_spec.2 _ h.choose.support_nonempty.choose_spec
  refine Tests.Mimics.congr (h.process (unif (Matrix A C F2)) (fun F T => F + fun i => Tᵀ * B i) (y₀ := fun i => T₀ * B i)
    ⟨ψ₀, ne₀, N, by rw [← mul_codeword, ← Matrix.mul_assoc, inv, Matrix.one_mul]⟩ ?_)
    (by simp only [unif_map, law_add_right, Law.bind_const])
  rintro F ⟨ψ, ne, rank⟩
  refine le_trans (Law.pr_mono _ ?_) ((Uniform.pr_not_absorbs (codeword F ψ)ᵀ (codeword B ψ)ᵀ).trans ?_)
  · rintro T bad ⟨N, hN⟩
    refine bad ⟨ψ, ne, Nᵀ, ?_⟩
    rw [codeword_add_left, ← mul_codeword]
    simpa only [transpose_mul, transpose_add, transpose_transpose] using congrArg transpose hN
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, rank_transpose]
    exact pow_le_pow_right₀ one_le_two (by omega)

/-- A compression family, together with its right factor. -/
def withFactor (a w : ℕ) : Set ((J → Matrix p m F2) × Matrix (Fin w) m F2) :=
  {x | ∃ (L : Matrix p (Fin a) F2) (R : J → Matrix (Fin a) m F2) (Y : J → Matrix p (Fin w) F2),
    x.1 = fun j => L * R j + Y j * x.2}

/-- Attaching the matrices of a relation of low rank to the families of a contracted one. The two can share one secret, because
the contracted relation leaves a whole subspace of secrets to choose from. -/
theorem attach_factor {w' : ℕ} (h : 𝒟.HomogeneousRelation (V := G → J → Matrix p m F2) ε K (contracted c a w))
    (thin : 𝒟.HomogeneousRelation ε' K' {E : Matrix (Fin w') m F2 | E.rank ≤ r}) (subspace : K' + c ≤ Fintype.card G)
    (room : w + r + n ≤ w') :
    𝒟.HomogeneousRelation (1 / 2 ^ n + ε' + ε) (K * Fintype.card G) (withFactor (J := J) (p := p) (m := m) a w') := by
  classical
  obtain ⟨ι, _, card, thin⟩ := thin
  have both : 𝒟.HomogeneousRelation (1 / 2 ^ n + ε' + ε) K {x : (G → J → Matrix p m F2) × (G → Matrix (Fin w') m F2) |
      ∃ π, π ≠ 0 ∧ (codeword x.1 π, codeword x.2 π) ∈ withFactor a w'} := h.extend fun S hS => by
    obtain ⟨u, u', B, inv, noise⟩ := exists_combinations hS ι (by omega)
    refine ((absorb thin (fun i => codeword B (u i)) (by simpa using room)).lift (W := G → Matrix (Fin w') m F2)
      (.mk' (fun Φ i => codeword Φ (u i)) fun _ _ => funext fun _ => codeword_add_left _ _ _)
      fun F => ⟨fun g => codeword F (u' g), funext fun i => (codeword_vecMul F u' (u i)).symm.trans ?_⟩).weaken ?_
    · change codeword F ((u * u') i) = _
      simp [inv, codeword, Matrix.one_apply]
    rintro Φ ⟨ψ, ne, N, hN⟩
    obtain ⟨L, R, Y, eq⟩ := noise ψ
    simp only [AddMonoidHom.mk'_apply, ← codeword_vecMul] at hN
    exact ⟨_, vecMul_ne_zero inv ne, L, R, fun j => Y j * N, funext fun j => by simp only [eq, Matrix.mul_assoc, hN]⟩
  refine .flatten (both.image (.mk' (fun x g => (x.1 g, x.2 g)) fun _ _ => rfl)
    (fun x => ⟨(fun g => (x g).1, fun g => (x g).2), rfl⟩) fun x ⟨π, ne, mem⟩ => ⟨π, ne, Set.mem_of_eq_of_mem ?_ mem⟩)
  exact codeword_pairs x.1 x.2 π

/-- **Lemma 11.4: flooding.** Add `Q j` times its attached matrix to each family. The factor `Y` becomes `Y + Q`,
which is uniform. -/
theorem flood {p m b : ℕ} (h : 𝒟.NoisyRelation ε K (withFactor (J := Fin b) (p := Fin p) (m := Fin m) a w)) :
    𝒟.FloodedRelation ε p m b K a w := by
  obtain ⟨P, near, relation⟩ := h
  let add (Q : Fin b → Mat p w) : (Fin b → Mat p m) × Mat w m →+ (Fin b → Mat p m) :=
    .mk' (fun x j => x.1 j + Q j * x.2) fun _ _ => funext fun _ => by simp [Matrix.mul_add, add_add_add_comm]
  have factors (Z) : ∃ (ψ : Fin K → F2) (L : Mat p a) (R : Fin b → Mat a m) (Y : Fin b → Mat p w) (X : Mat w m), Z ∈ P.support →
      ∀ Q, add (Q + Y) Z.2 = codeword (fun k => add (Q + Y) (Z.1 k)) ψ + fun j => L * R j + Q j * X := by
    by_cases hZ : Z ∈ P.support
    swap
    · exact ⟨0, 0, 0, 0, 0, fun h => (hZ h).elim⟩
    obtain ⟨E, ⟨L, R, Y, eq⟩, ψ, hψ⟩ := relation Z hZ
    refine ⟨ψ, L, R, Y, E.2, fun _ Q => ?_⟩
    have : add (Q + Y) E = fun j => L * R j + Q j * E.2 := funext fun j => by
      simp only [add, AddMonoidHom.mk'_apply, eq, Pi.add_apply, Matrix.add_mul]
      cancel_pairs
    rw [← map_codeword, hψ, map_add, this, add_add_cancel_right]
  choose ψ L R Y X eq using factors
  refine ⟨_, P, fun Z Q => (fun k => add (Q + Y Z) (Z.1 k),
    codeword (fun k => add (Q + Y Z) (Z.1 k)) (ψ Z) + fun j => L Z * R Z j + Q j * X Z), ψ, L, R, X, ?_, fun _ _ => rfl⟩
  refine (near.unif_process (unif (Fin b → Mat p w)) (fun Q Z => (fun k => add Q (Z.1 k), add Q Z.2))
    fun Q Z => ⟨(fun k => (Z.1 k, 0), (Z.2, 0)), by simp [add]⟩).congr ?_ rfl
  calc _ = P.bind fun Z => law fun Q => (fun k => add Q (Z.1 k), add Q Z.2) := by same_law
    _ = _ := P.bind_congr_support fun Z hZ =>
      (law_comp (law_add_right (Y Z)) _).symm.trans (law_congr fun Q => by rw [eq Z hZ])

end PlainMinRank.Relations
