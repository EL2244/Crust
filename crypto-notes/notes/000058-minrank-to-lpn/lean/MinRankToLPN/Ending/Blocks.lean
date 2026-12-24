import MinRankToLPN.Garbling.Parts
import MinRankToLPN.Conventions.Estimation
import MinRankToLPN.Ending.Flooding

/-!
# Reading a noisy codeword as blocks of equations

We divide the `m` coordinates at each position into `q` groups of `m'`. A group, taken in all the public vectors and in the noisy codeword,
is one long vector, which we regard as an equation. So each position gives a block of `q` equations, and few blocks have errors outside
a small subspace.
-/

noncomputable section
namespace MinRankToLPN.Ending
open PlainMinRank Conditioning Submodule Module

variable {K ι : Type} [Field K] [Finite K] [Fintype ι] {D m q m' : ℕ}

/-- One group of coordinates, in the public vectors and in the noisy codeword. -/
abbrev Row (K ι : Type) (m' : ℕ) : Type := (ι → Fin m' → K) × (Fin m' → K)

/-- Read the public vectors and the noisy codeword as a block of rows at each position. -/
def rows (group : Fin q × Fin m' ↪ Fin m) : (ι → Word K D m) × Word K D m →+ (Fin D → Fin q → Row K ι m') :=
  .mk' (fun p ω c => (fun j i => p.1 j ω (group (c, i)), fun i => p.2 ω (group (c, i)))) fun _ _ => rfl

/-- The rows that have no error, for the secret `s`. -/
def correctRow (s : ι → K) : (ι → Fin m' → K) →ₗ[K] Row K ι m' := LinearMap.id.prod (∑ j, s j • LinearMap.proj j)

omit [Finite K] [Fintype ι] in
theorem rows_surjective (group : Fin q × Fin m' ↪ Fin m) : Function.Surjective (rows (K := K) (ι := ι) (D := D) group) :=
  fun v => ⟨(fun j ω => Function.extend group (fun p => (v ω p.1).1 j p.2) 0,
    fun ω => Function.extend group (fun p => (v ω p.1).2 p.2) 0), funext fun ω => funext fun c =>
      Prod.ext (funext fun j => funext fun i => group.injective.extend_apply (fun p => (v ω p.1).1 j p.2) 0 (c, i))
        (funext fun i => group.injective.extend_apply (fun p => (v ω p.1).2 p.2) 0 (c, i))⟩

/-- For a fixed secret and fixed noise, the rows are independent, and each is a uniform correct row plus its error. -/
theorem law_rows (group : Fin q × Fin m' ↪ Fin m) (s : ι → K) (e : Word K D m) :
    (law fun Θ : ι → Word K D m => (Θ, ∑ j, s j • Θ j + e)).map (rows group) =
      blocks (fun _ => LinearMap.range (correctRow s)) (rows group (0, e)) := by
  let part : (ι → Word K D m) →+ (Fin D → Fin q → ι → Fin m' → K) :=
    .mk' (fun Θ ω c j i => Θ j ω (group (c, i))) fun _ _ => rfl
  have onto : Function.Surjective part := fun a =>
    (rows_surjective group fun ω c => (a ω c, 0)).elim fun p h => ⟨p.1, congrArg (fun v ω c => (v ω c).1) h⟩
  have one (x : Row K ι m') := law_add_eq_coset (U := LinearMap.range (correctRow s)) (correctRow s) (map_add _) (fun _ => Iff.rfl) x
  simp only [blocks, ← one, ← law_pi_eq_pi]
  rw [← law_comp (law_of_surjective part onto), law_map]
  refine law_congr fun Θ => ?_
  rw [add_comm _ e]
  ext <;> simp [rows, part, correctRow]

/-- The equations that garbling gives, as pseudorandom blocks. Half of the time, the correct equations form a subspace `U` of
codimension at least `m'`, and the errors of all but a fraction `2 * η` of the blocks lie in a small subspace `Λ`. -/
theorem exists_blocks [NeZero D] {𝒟 : Tests} {ε η : ℝ} {k w : ℕ} (h : HasRandomEquations K D m 𝒟 ε k w η) (pos : 0 < η)
    (room : q * m' ≤ m) :
    ∃ (R : Type) (_ : AddCommGroup R) (_ : Module K R) (_ : Finite R) (ρ : Law (Fin D → Fin q → R)),
      finrank K R ≤ (k + 1) * m' ∧ 𝒟.Near ε ρ (unif _) ∧
      Hits 2 ρ fun μ => ∃ (U Λ : Submodule K R) (x : Fin D → Fin q → R), μ = blocks (fun _ => U) x ∧
        finrank K U + m' ≤ finrank K R ∧ finrank K Λ ≤ q * w ∧ ((unif _).pr fun ω => ¬span K (Set.range (x ω)) ≤ Λ) ≤ 2 * η := by
  obtain ⟨ι, _, ν, card, sparse, near⟩ := h
  obtain ⟨group⟩ := Function.Embedding.nonempty_of_card_le (α := Fin q × Fin m') (β := Fin m) (by simpa using room)
  have left : finrank K (ι → Fin m' → K) = Fintype.card ι * m' := by simp [Module.finrank_pi_fintype]
  have dim : finrank K (Row K ι m') = Fintype.card ι * m' + m' := by simp [Module.finrank_prod, left]
  have size : (0 : ℝ) < D := Nat.cast_pos.2 (NeZero.pos D)
  refine ⟨Row K ι m', inferInstance, inferInstance, inferInstance, (noisyCodeword ι ν).map (rows group),
    by rw [dim, Nat.succ_mul]; gcongr,
    (near.map _ ((AffineIn.refl _).additive _ (map_add (rows group)))).congr rfl (law_of_surjective _ (rows_surjective group)), ?_⟩
  conv => arg 1; rw [show (2 : ℝ) = 1 * 1 * 2 by norm_num]
  rw [noisyCodeword, Law.bind_map]
  refine Hits.markov (by norm_num) (fun _ => Nat.cast_nonneg _) (mul_pos pos size) sparse fun e few => ?_
  rw [Law.bind_map]
  refine Hits.bind (good := fun _ => True) zero_le_one zero_le_one (by simp) fun s _ => .self ?_
  obtain ⟨Λ, small, count⟩ : ∃ Λ : Submodule K (Fin m → K), finrank K Λ ≤ w ∧ Nat.card {ω // e ω ∉ Λ} = outliers w e :=
    Nat.sInf_mem (s := {n | ∃ Λ : Submodule K (Fin m → K), finrank K Λ ≤ w ∧ Nat.card {ω // e ω ∉ Λ} = n}) ⟨_, ⊥, by simp, rfl⟩
  let piece (c : Fin q) : (Fin m → K) →ₗ[K] Row K ι m' := .inr K _ _ ∘ₗ .pi fun i => .proj (group (c, i))
  refine ⟨_, ⨆ c, Λ.map (piece c), _, law_rows group s e, ?_, ?_, ?_⟩
  · rw [dim, ← left]
    exact Nat.add_le_add_right (LinearMap.finrank_range_le _) _
  · refine (finrank_iSup_le _).trans ((Finset.sum_le_sum fun c _ => (finrank_map_le (piece c) Λ).trans small).trans (by simp))
  · have inside (ω : Fin D) (mem : e ω ∈ Λ) : span K (Set.range (rows (ι := ι) group (0, e) ω)) ≤ ⨆ c, Λ.map (piece c) :=
      span_le.2 (Set.range_subset_iff.2 fun c => le_iSup (fun c => Λ.map (piece c)) c ⟨e ω, mem, rfl⟩)
    refine (Law.pr_mono _ (E' := fun ω => e ω ∉ Λ) fun ω => mt (inside ω)).trans ?_
    rwa [pr_unif', count, Nat.card_eq_fintype_card, Fintype.card_fin, div_le_iff₀ size, mul_assoc]

end MinRankToLPN.Ending
