import CipherToDecoding.Rates.Expand
import CipherToDecoding.Rates.PackedNoise

/-!
# A sparse sum of random matrices, up to an error of low rank

Step 1 of Lemma 14.6, second half. The columns of a hard system with few checks serve as the sample vectors of the
packed LPN problem. This expands each column into a large matrix that looks uniform. The sum of the matrices on the
support of the secret is then known up to the sum of their noises, which has low rank.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix Packing
open Fintype (card)

/-- If there is room, the kernel of `M` contains `r` independent vectors. -/
theorem exists_into_kernel {C R : Type} [Fintype C] [Fintype R] (M : Matrix C R F2) (r : ℕ) :
    ∃ G : Matrix R (Fin r) F2, M * G = 0 ∧ (r + M.rank ≤ card R → Injective G.mulVec) := by
  classical
  by_cases room : r + M.rank ≤ card R
  · have large := rank_add_le (1 - Noise.generalizedInverse M * M) (Noise.generalizedInverse M * M)
    rw [sub_add_cancel, rank_one] at large
    have := rank_mul_le_right (Noise.generalizedInverse M) M
    obtain ⟨c, hc⟩ := exists_cols_rank_eq (A := 1 - Noise.generalizedInverse M * M) (r := r) (by omega)
    have zero : M * (1 - Noise.generalizedInverse M * M) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, Noise.mul_generalizedInverse_mul, Matrix.mul_one, sub_self]
    exact ⟨_, Matrix.ext fun i j => congrFun₂ zero i (c j),
      fun _ => rank_eq_card_width_iff_injective.1 (hc.trans (Fintype.card_fin r).symm)⟩
  · exact ⟨0, Matrix.mul_zero M, fun h => (room h).elim⟩

/-- LPN stays hard when the samples on the support of `e` are completely revealed. We fix these samples, and use the
dimensions of the secrets that they leave free. -/
theorem hiddenOff_of_lpn {C Q R : ℕ → Type} [∀ s, Fintype (C s)] [∀ s, Fintype (Q s)] [∀ s, Fintype (R s)] [Few C]
    [Few Q] [Few R] {r : ℕ → ℕ} [Few fun s => Fin (r s)] {χ : ∀ s, Law (Q s → F2)}
    (h : Hidden fun s => (unif (Matrix (Fin (r s)) (Q s) F2)).bind fun X => ((χ s).iid (C s)).bind fun N =>
      law fun A : Matrix (C s) (Fin (r s)) F2 => (A, A * X + of N))
    {e : ∀ s, C s → F2} (room : ∀ᶠ s in atTop, r s + hammingNorm (e s) ≤ card (R s)) :
    HiddenOff e fun s => ((χ s).iid (C s)).bind fun N => (unif (Matrix (R s) (Q s) F2)).bind fun Λ =>
      law fun H : Matrix (C s) (R s) F2 => (e s ᵥ* of N, H * Λ + of N) := by
  choose G kernel inj using fun s (H : Matrix (C s) (R s) F2) => exists_into_kernel (keep (e s · ≠ 0) * H) (r s)
  have rank (s) (H : Matrix (C s) (R s) F2) : (keep (e s · ≠ 0) * H).rank ≤ hammingNorm (e s) :=
    rank_le_card_of_row_eq_zero _ fun j hj => funext fun i => (keep_mul _ _ _ _).trans (ite_eq_right (by simpa using hj))
  -- the revealed samples are `H₀` and `N₀`, and the secrets are `Λ + G X`, where `G` is invisible to these samples
  have rest : Hidden fun s => ((χ s).iid (C s)).bind fun N₀ => (unif (Matrix (C s) (R s) F2)).bind fun H₀ =>
      (unif (Matrix (R s) (Q s) F2)).bind fun Λ => (unif (Matrix (Fin (r s)) (Q s) F2)).bind fun X =>
      ((χ s).iid (C s)).bind fun N => law fun H : Matrix (C s) (R s) F2 =>
        ((e s ᵥ* of N₀, H₀ * Λ + of N₀), H * (G s H₀ * X) + of N + H * Λ) := by
    refine .bind _ fun N₀ _ => .bind _ fun H₀ _ => .bind _ fun Λ _ => ?_
    have moved := hidden_transport (ρ := fun s => (unif (Matrix (Fin (r s)) (Q s) F2)).prod ((χ s).iid (C s)))
      (X := fun _ c => c.1) (N := fun _ c => of c.2) (h.congr (by same_draws)) (fun s => G s (H₀ s))
      (room.mono fun s room => inj s _ ((Nat.add_le_add_left (rank s _) _).trans room))
    exact (hidden_add moved (.const fun s => (e s ᵥ* of (N₀ s), H₀ s * Λ s + of (N₀ s)))
      (Easy.id.matMul (.const Λ))).congr (by same_draws)
  refine ((HiddenOff.of_hidden rest e Easy.id.snd).map_side Easy.id.fst).congr fun s => ?_
  same_law φ
  refine (ex_iid_split _ (e s · = 0) _).trans (Law.ex_congr _ fun N₀ => ?_)
  conv_lhs => simp only [Law.ex_comm _ (unif (Matrix (C s) (R s) F2))]
  refine (ex_rows_split (e s · = 0) _).trans (Law.ex_congr _ fun H₀ => ?_)
  draw N from (χ s).iid (C s)
  draw H from unif (Matrix (C s) (R s) F2)
  refine (ex_of_onto (fun (Λ : Matrix (R s) (Q s) F2) (X : Matrix (Fin (r s)) (Q s) F2) => Λ + G s H₀ * X)
    (fun _ _ _ _ => by rw [Matrix.mul_add, add_add_add_comm]) (fun Λ => ⟨Λ, 0, by simp⟩) _).trans <|
    Law.ex_congr _ fun Λ => Law.ex_congr _ fun X => congrArg φ (Prod.ext
      (funext fun i => Finset.sum_congr rfl fun j _ => ?_) (Matrix.ext fun j i => ?_))
  · by_cases zero : e s j = 0 <;> simp [zero]
  · by_cases zero : e s j = 0
    · simp only [Matrix.add_apply, of_apply, Matrix.mul_apply, zero, ite_true, mul_add, Finset.sum_add_distrib]
      abel
    · have unseen : (H₀ * (G s H₀ * X)) j i = 0 := by
        have kept := keep_mul (e s · ≠ 0) (H₀ * (G s H₀ * X)) j i
        rw [ite_eq_left zero] at kept
        rw [← kept, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kernel, Matrix.zero_mul, Matrix.zero_apply]
      simp only [Matrix.mul_apply] at unseen
      simp only [Matrix.add_apply, of_apply, Matrix.mul_apply, zero, ite_false, mul_add, Finset.sum_add_distrib,
        unseen, add_zero]

/-- A sum of few matrices of low rank has low rank. -/
theorem rank_vecMul_le {C X Y : Type} [Fintype C] [Fintype X] [Fintype Y] (e : C → F2) (N : Matrix C (X × Y) F2) {k : ℕ}
    (h : ∀ j, (asMatrix (N j)).rank ≤ k) : (asMatrix (e ᵥ* N)).rank ≤ hammingNorm e * k := by
  have sum : asMatrix (e ᵥ* N) = ∑ j, e j • asMatrix (N j) := by
    ext x y
    rw [Matrix.sum_apply]
    rfl
  rw [sum, hammingNorm_eq_sum, Finset.sum_mul]
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs with zero
  · simp [zero]
  · exact (rank_smul_le _ _).trans ((h j).trans (one_mul k).ge)

/-- The secret is hard to find from its combination of uniform matrices plus an error of low rank. The number of checks
that this needs depends on the size `λ ^ n` of a cell, and not on the number of cells. -/
theorem Shape.Exact.lowRank_noise {S : Shape} {d n w : ℕ} (exact : S.Exact (d * n + w + 2)) (weight : S.Weight w)
    (lpn : DecisionLPN Polynomially fun k => (k : ℝ) ^ (-(1 / d : ℝ))) (hd : 0 < d) (hn : 0 < n) (v : ℕ)
    (α β : ℕ → Type) [∀ s, Fintype (α s)] [∀ s, Fintype (β s)] [Few α] [Few β]
    (size : UpTo n fun s => card (α s × β s)) : ∃ μ : ∀ s, Law ((S.Col s → F2) × (Entry (2 ^ s) v (α s) (β s) → F2)),
      (∀ᶠ s in atTop, ∀ p ∈ (μ s).support, S.ok s p.1 ∧ (asMatrix p.2).rank ≤ 2 ^ ((w + (v + 4)) * s)) ∧
        Hard fun s => noisy (μ s) := by
  obtain ⟨χ, rare, hidden⟩ := exists_packed_noise (C := S.Col) lpn hd hn v size
  obtain ⟨μ, ok, hard⟩ := exact (fun s => Fin (2 ^ ((d * n + w + 1) * s)) ⊕ Fin (2 ^ ((w + 1) * s)))
    (by simp only [Fintype.card_sum]; exact ((UpTo.fin _).add (.fin _)).weaken)
  have sparse : ∀ᶠ s in atTop, ∀ e ∈ (μ s).support, hammingNorm e ≤ 2 ^ (w * s) := by
    filter_upwards [ok, weight] with s ok weight e he using weight e (ok e he)
  -- we expand the checks, and then condition on all the noises having low rank
  refine exists_hard_of_likely _ (hard_expand_off hard
    (fun s => ((χ s).iid (S.Col s)).bind fun N => law fun Λ => (Λ, of N)) fun e he => ?_) (.const 2) ?_
  · have light : UpTo w fun s => hammingNorm (e s) := sparse.mono fun s h => h _ (he s)
    refine ⟨light.negl, (hiddenOff_of_lpn (R := fun s => Fin (2 ^ ((d * n + w + 1) * s))) hidden ?_).congr
      (by same_draws)⟩
    simp only [Fintype.card_fin]
    exact ((UpTo.self (d * n)).add light).weaken
  · filter_upwards [ok, sparse, (rare.feasible_mul (Few.card S.Col)).le_const (c := 1 / 2) (by norm_num)]
      with s ok sparse rare
    rw [Nat.cast_ofNat, ← div_le_iff₀' two_pos, Law.pr_bind]
    refine Law.const_le_ex_support _ fun e he => ?_
    have all : 1 / 2 ≤ ((χ s).iid (S.Col s)).pr fun N => ∀ j, (asMatrix (N j)).rank ≤ 2 ^ ((v + 4) * s) := by
      have := Law.pr_exists_le_card_mul_const ((χ s).iid (S.Col s))
        (E := fun j N => ¬(asMatrix (N j)).rank ≤ 2 ^ ((v + 4) * s))
        fun j => (Law.pr_pi_apply (fun _ => χ s) j fun N => ¬(asMatrix N).rank ≤ 2 ^ ((v + 4) * s)).le
      simp only [← not_forall] at this
      rw [Law.pr_not] at this
      linarith
    simp only [Law.bind_map, law_map, law_const]
    rw [Law.bind_pure_comp, Law.pr_map]
    refine all.trans (Law.pr_mono _ fun N low => ⟨ok e he, (rank_vecMul_le e (of N) low).trans ?_⟩)
    rw [add_mul w, pow_add]
    exact Nat.mul_le_mul_right _ (sparse e he)

end CipherToDecoding.Rates
