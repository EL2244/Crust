import SuperlinearShares.Basic.Schemes

/-!
# Two simple schemes

They show that the condition on the errors in Theorem 10.1 is necessary, and that Theorem 12.1 is close to exact.
-/

namespace SuperlinearShares

open Finset AccessStructure

/-- All parties get the same noisy copy of the secret. -/
theorem gap_is_necessary : GapIsNecessary := by
  classical
  intro P Γ δ ε hδ hε gap
  obtain ⟨noise, nonneg, half, errs, leaks⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 / 2 ∧ p ≤ δ ∧ 1 - 2 * p ≤ ε := by
    rcases le_total δ (1 / 2) with h | h
    exacts [⟨δ, hδ, h, le_rfl, by linarith⟩, ⟨1 / 2, by norm_num, le_rfl, h, by linarith⟩]
  have le_one : noise ≤ 1 := by linarith
  let deal (s : Bool) : Law (P → Bool) := (coin noise).map fun flip _ => xor s flip
  refine ⟨.ofDealer deal, dealers_give_schemes P Bool Γ deal δ ε (fun A hA => ?_) fun A _ => ?_, fun v => ?_⟩
  · obtain ⟨v, hv⟩ : A.Nonempty := nonempty_iff_ne_empty.2 fun empty => Γ.not_empty (empty ▸ hA)
    refine ⟨fun x => x ⟨v, hv⟩, fun s => ?_⟩
    rw [Law.pr_map, Law.pr_eq, ex_coin nonneg le_one]
    cases s <;> simpa using errs
  · refine statDist_le_iff.2 (close_of_pr_le fun E => ?_)
    simp only [deal, Law.pr_eq, Law.ex_map, ex_coin nonneg le_one, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false]
    split_ifs <;> linarith
  · simpa using dealers_keep_sizes P Bool Bool deal v univ fun _ _ _ => mem_univ _

/-- **Remark 12.5.** The share of a line is a pad, and the share of a point is the secret under the pad of every line
through it. -/
theorem exists_pad_scheme {P L : Type} [Fintype P] [Fintype L] (E : Finset (P × L)) {k : ℕ} (pos : 0 < k) :
    ∃ σ : Scheme (P ⊕ L) (Fin k → Bool), σ.law.map σ.secret = unif (Fin k → Bool) ∧
      σ.IsPerfectFor (ofGraph (bipartiteGraph E)) ∧ σ.totalSize ≤ (#E + Fintype.card L) * k := by
  classical
  have : Nontrivial (Fin k → Bool) := ⟨fun _ => true, fun _ => false, fun h => by simpa using congrFun h ⟨0, pos⟩⟩
  let pads : P ⊕ L → Finset L := Sum.elim (fun p => ({ℓ | (p, ℓ) ∈ E} : Finset L)) fun ℓ => {ℓ}
  let share (s : Fin k → Bool) (r : L → Fin k → ZMod 2) (v : P ⊕ L) (ℓ : L) : Fin k → ZMod 2 :=
    if ℓ ∈ pads v then (if v.isLeft then bit ∘ s else 0) + r ℓ else 0
  have authorized (A) : (ofGraph (bipartiteGraph E)).Authorized A ↔ ∃ p ℓ, (p, ℓ) ∈ E ∧ .inl p ∈ A ∧ .inr ℓ ∈ A := by
    simp [ofGraph, bipartiteGraph]
    grind
  refine ⟨_, Scheme.ofDealer_uniform _, perfect_of_pads share (fun A hA s t r r' same => ?_) fun A hA s t => ?_, ?_⟩
  · obtain ⟨p, ℓ, edge, hp, hℓ⟩ := (authorized A).1 hA
    have pad : r ℓ = r' ℓ := by simpa [share, pads] using congrFun (same _ hℓ) ℓ
    exact (bit_injective (F := ZMod 2)).comp_left (by simpa [share, pads, edge, pad] using congrFun (same _ hp) ℓ)
  · refine ⟨fun ℓ => if .inr ℓ ∈ A then 0 else bit ∘ t - bit ∘ s, fun r v hv =>
      funext fun ℓ => ite_congr rfl (fun hℓ => ?_) fun _ => rfl⟩
    rcases v with p | ℓ'
    · have absent : .inr ℓ ∉ A := fun h => hA ((authorized A).2 ⟨p, ℓ, (mem_filter.1 hℓ).2, hv, h⟩)
      simp only [Sum.isLeft_inl, ite_true, Pi.add_apply, ite_eq_right absent]
      abel
    · obtain rfl := mem_singleton.1 hℓ
      simp [hv]
  · have size (v) : (Scheme.ofDealer fun s => law (share s)).shareSize v ≤ #(pads v) * k := by
      refine (dealers_keep_sizes _ _ _ _ v (Fintype.piFinset fun ℓ => if ℓ ∈ pads v then univ else {0})
        fun s x hx => ?_).trans_eq ?_
      · obtain ⟨r, rfl⟩ := mem_support_law.1 hx
        exact Fintype.mem_piFinset.2 fun ℓ => by by_cases h : ℓ ∈ pads v <;> simp [share, h]
      · simp [apply_ite card, Real.logb_pow]
    have edges := sum_finset_product' (f := fun _ _ => (1 : ℝ)) E univ (fun p => {ℓ | (p, ℓ) ∈ E}) (by simp)
    simp only [sum_const, nsmul_eq_mul, mul_one] at edges
    refine (sum_le_sum fun v _ => size v).trans_eq ?_
    rw [← sum_mul, Fintype.sum_sum_type, edges]
    simp [pads]

theorem Scheme.secretEntropy_of_bits {P : Type} {k : ℕ} {σ : Scheme P (Fin k → Bool)}
    (uniform : σ.law.map σ.secret = unif (Fin k → Bool)) : σ.secretEntropy = k := by
  simp [secretEntropy, uniform, Law.entropy_unif, Real.logb_pow]

theorem bipartite_upper_bound : BipartiteUpperBound := by
  refine fun P L _ _ E => ⟨fun _ => exists_pad_scheme E, ?_⟩
  obtain ⟨σ, uniform, perfect, size⟩ := exists_pad_scheme E one_pos
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨_, σ, perfect, rfl⟩) ?_
  · rintro _ ⟨K, σ, perfect, rfl⟩
    exact sum_nonneg fun v _ => div_nonneg (σ.shareEntropy_nonneg v) perfect.uncertain.le
  · simp only [Scheme.secretEntropy_of_bits uniform, Nat.cast_one, div_one, mul_one] at size ⊢
    exact (sum_le_sum fun v _ => σ.shareEntropy_le_shareSize v).trans size

end SuperlinearShares
