import PrivacyLifting.FailingEntryToys
/-! The join "a miss or a stop", and a mutant. -/
open Finset Classical
noncomputable section
namespace SearchSampler
/-- S proves a set P of matches: all of them, or J. Then it stops, misses, or holds a proved passing match for each upload. -/
theorem ends {V : Type} {ρ k l : ℕ} (a : Fin ρ → Fin k → V) (b : Fin l → V) (ok : Fin ρ → Fin l → Prop) (J : ℕ) (P : Finset (Fin ρ × Fin k × Fin l)) :
    let M := univ.filter fun x : Fin ρ × Fin k × Fin l => a x.1 x.2.1 = b x.2.2
    P ⊆ M → P = M ∨ J ≤ P.card → J ≤ M.card ∨ (∃ r, MissP (a r) b (ok r)) ∨ ∀ r, ∃ i j, (r, i, j) ∈ P ∧ ok r j ∧ a r i = b j := by
  intro M s h
  rcases h with rfl | h
  · refine Or.inr (or_iff_not_imp_left.mpr fun c r => ?_)
    by_contra d
    exact c ⟨r, fun i j o e => d ⟨i, j, mem_filter.mpr ⟨mem_univ _, e⟩, o, e⟩⟩
  · exact Or.inl (h.trans (card_le_card s))

/-- Mutant: PassFixed with an anchor that reads the word, every anchor failing with chance at most p. -/
theorem mutant_anchor_reads_word : ¬ ∀ (W V E : Type) [Fintype W] [Fintype V] [Fintype E] (h : W × W × W → V) (T : W → ℝ) (ν : E → ℝ) (t : E → W × W × W)
    (pass : W → E → Prop) (N N' n : ℕ) (τ p : ℝ), IsLaw T → IsLaw ν → 0 ≤ τ → 2 * √N' + 1 ≤ n → (∀ x, pr ν (fun e => t e = x) = both T (both T T) x) →
    (∀ a, pr ν (fun e => ¬ pass a e) ≤ p) →
    pr (both T (both (iid (both T T) N') (iid ν N))) (fun z => MissP (fun i => h (z.1, z.2.1 i)) (fun j => h (t (z.2.2 j))) (fun j => pass z.1 (z.2.2 j)))
      ≤ 4 * τ + 5 * pr (both T (iid (both T T) n)) (fun z => Rep fun i => h (z.1, z.2 i)) + Real.exp (-τ * (1 / Fintype.card V) * N * N' / 2) + 4 * p := fun hm => by
  have := hm Wd (Wd × Wd) _ (fun t => (t.1, t.2.2)) Tw _ (fun t => t) (fun a e => ¬ e.1 = a) 8388608 16 9 (1 / 16) (1 / 1024) lawT law3 (by norm_num) sq16
    (fun x => pr_point _ x) (fun a => by simp only [not_not]; rw [pr_fst' _ (law_both lawT lawT) (· = a), pr_point]; exact le_rfl)
  rw [pr_all (law_both lawT (law_both (law_iid (law_both lawT lawT) 16) (law_iid law3 8388608))) (by intro z _ _ c e; exact c (congrArg Prod.fst e).symm)] at this
  have b := numsFixed
  have x : (-(1 / 16 : ℝ) * (1 / Fintype.card (Wd × Wd)) * (8388608 : ℕ) * (16 : ℕ) / 2) = (-(1 / 16 : ℝ) * (1 / Fintype.card Wd) * (8192 : ℕ) * (16 : ℕ) / 2) := by simp; norm_num
  rw [x] at this
  simp only [Rep, Prod.mk.injEq, true_and] at this b
  linarith
end SearchSampler
