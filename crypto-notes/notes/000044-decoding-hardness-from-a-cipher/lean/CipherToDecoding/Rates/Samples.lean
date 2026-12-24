import CipherToDecoding.Rates.Filling

/-!
# More samples

Lemma 14.2. New equations are combinations of the given ones, with sparse noise added to their *coefficients*. The noise
and the secret are both sparse, so they seldom meet, and most of the new equations are true.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Filter Function Matrix
open Fintype (card)

/-- With one key for each coordinate, the noise hides the rows outside the support of any `e`. -/
theorem Fills.hiddenOff {J C Q : ℕ → Type} [∀ s, Fintype (J s)] [∀ s, Fintype (C s)] [∀ s, Fintype (Q s)] [Few J]
    [Few C] [Few Q] {Ξ : ∀ s, Law (Matrix (C s) (Q s) F2)} (h : Fills J Ξ fun _ => 0) :
    ∃ γ : ∀ s, Law (Matrix (J s) (Q s) F2 × Matrix (C s) (Q s) F2), (∀ s, Ξ s = (γ s).map Prod.snd) ∧
      ∀ e, HiddenOff e fun s => (γ s).bind fun c =>
        law fun H : Matrix (C s) (J s) F2 => (e s ᵥ* c.2, H * c.1 + c.2) := by
  obtain ⟨γ, marginal, fills⟩ := h
  refine ⟨γ, marginal, fun e => ⟨fun s => (γ s).bind fun c =>
    law fun H : Matrix (C s) (J s) F2 => (e s ᵥ* c.2, H * c.1 + c.2), ?_⟩⟩
  have misses (s) (U : Matrix (C s) (Q s) F2) : e s ᵥ* (keep (e s · = 0) * U) = 0 :=
    funext fun i => Finset.sum_eq_zero fun j _ => by by_cases zero : e s j = 0 <;> simp [keep_mul, zero]
  refine (alike_bind_map (fills fun s => (e s · = 0)) (fun s => unif (Matrix (C s) (J s) F2))
    (fun s H p => (e s ᵥ* p.2.2, H * p.1 + p.2.2)) fun H => (easy_vecMul (.const e) Easy.id.snd.snd).prodMk
      (((Easy.const H).matMul Easy.id.fst).add Easy.id.snd.snd)).congr (fun s => ?_) fun s => ?_
  all_goals
    same_law φ
    draw c from γ s
    simp only [vecMul_add, misses, zero_add]
  · refine (ex_of_onto (fun H A : Matrix (C s) (J s) F2 => H + keep (e s · = 0) * A)
      (fun _ _ _ _ => by rw [Matrix.mul_add, add_add_add_comm]) (fun H => ⟨H, 0, by simp⟩) _).trans ?_
    simp only [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  · simp only [add_assoc, add_comm c.2]

/-- **Lemma 14.2.** `λ ^ r` exact equations for a secret of weight `λ ^ w` give any number of equations at a noise rate
of about `λ ^ (w - r)`. -/
theorem NoiseFills.more_samples {K r w n : ℕ} (noise : NoiseFills K) {S : Shape} (weight : S.Weight w)
    (exact : S.Exact r) (room : n + w + K + 2 ≤ r) : S.Noisy n := by
  intro Q _ hQ
  obtain ⟨J, _, _, size, noise⟩ := noise (n + w + 1)
  obtain ⟨Ξ, rare, -, fills⟩ := noise S.Col Q (fun _ => ∅) (.of_forall fun _ => Nat.zero_le _)
  obtain ⟨γ, marginal, off⟩ := (fills (fun _ => 0) (.of_forall fun _ => by simp)).hiddenOff
  obtain ⟨μ, ok, hard⟩ := exact (fun s => J s ⊕ Fin (2 ^ ((w + 1) * s)))
    (by simp only [Fintype.card_sum]; exact (size.add (.fin (w + 1))).weaken)
  have sparse : ∀ᶠ s in atTop, ∀ e ∈ (μ s).support, hammingNorm e ≤ 2 ^ (w * s) := by
    filter_upwards [ok, weight] with s ok weight e he using weight e (ok e he)
  refine exists_hard_of_likely _ (hard_expand_off hard γ fun e he =>
    ⟨UpTo.negl (a := w) (sparse.mono fun s h => h _ (he s)), off e⟩) (.const 2) ?_
  filter_upwards [ok, sparse, rare, ((UpTo.self n).mul (.self w)).mul (.of_small (.const 2))] with s ok sparse rare room
  rw [Nat.cast_ofNat, ← div_le_iff₀' two_pos, Law.pr_bind]
  refine Law.const_le_ex_support _ fun e he => ?_
  have := hQ.nonempty s
  refine (likely_sparse (Ξ s) transpose e {j | e j ≠ 0} (d := 2 ^ (n * s)) (Fintype.card_pos (α := Q s))
    (fun i j => rare j i) (fun _ _ _ j _ h => by simpa using h) ?_).trans ?_
  · calc 2 * (2 ^ (n * s) * (card (Q s) * hammingNorm e))
        = card (Q s) * (2 ^ (n * s) * hammingNorm e * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (le_trans (by gcongr; exact sparse e he) room)
  · rw [marginal, Law.pr_map, Law.pr_map]
    exact Law.pr_mono _ fun c h => ⟨ok e he, by rwa [mulVec_transpose] at h⟩

end CipherToDecoding.Rates
