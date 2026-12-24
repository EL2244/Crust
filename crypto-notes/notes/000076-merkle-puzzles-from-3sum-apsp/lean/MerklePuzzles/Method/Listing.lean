import MerklePuzzles.Method.Disguise
import MerklePuzzles.Method.Resampling

/-!
# An inverter lists the false positives of any table (Definition 10.5 and Lemma 10.6)

This is where the worst case disappears. If `W(j)` is a nonzero combination of the masks, then some mask `R m` has a
coefficient `θ ≠ 0` in it. The table `W - θ R m` is uniform whatever `W` is, and `j` is one of its zeros modulo the
other masks. So we try every `m` and `θ`, and ask the inverter many times, on resampled and disguised copies.
-/

noncomputable section
namespace MerklePuzzles

/-- The entries of `D + 1` masks at one position. -/
abbrev Masks (F : Type) (D κ : ℕ) : Type := Fin (D + 1) → Fin (D + κ) → F

variable {F : Type} [Field F] {D κ : ℕ}

/-- The sum `u` is not zero, but it is zero modulo the sums `R` of the masks, which are independent. -/
def FalsePositive (u : Fin (D + κ) → F) (R : Masks F D κ) : Prop :=
  LinearIndependent F R ∧ u ∈ Submodule.span F (Set.range R) ∧ u ≠ 0

/-- Hide `u` under `θ` times the mask `m`, and show the other masks. -/
def masked (m : Fin (D + 1)) (θ : F) (u : Fin (D + κ) → F) (R : Masks F D κ) : Entry F D κ :=
  (u - θ • R m, fun i => R (m.succAbove i))

/-- Whatever `u` is, uniform masks give a uniform entry. -/
theorem bijective_masked (m : Fin (D + 1)) {θ : F} (nonzero : θ ≠ 0) (u : Fin (D + κ) → F) :
    Function.Bijective (masked m θ u) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun σ => m.insertNth (α := fun _ => Fin (D + κ) → F) (θ⁻¹ • (u - σ.1)) σ.2, fun R => ?_, fun σ => ?_⟩
  · exact funext ((Fin.forall_iff_succAbove m).2 (by simp [masked, smul_smul, nonzero]))
  · simp [masked, smul_smul, nonzero]

theorem sum_masked {C : Type} [Fintype C] (m : Fin (D + 1)) (θ : F) (u : C → Fin (D + κ) → F) (R : C → Masks F D κ) :
    ∑ t, masked m θ (u t) (R t) = masked m θ (∑ t, u t) (∑ t, R t) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [masked, Prod.fst_sum, Finset.sum_sub_distrib, Finset.sum_apply, Finset.smul_sum]
  · simp only [masked, Prod.snd_sum, Finset.sum_apply]

/-- A false positive is a zero of one of the masked tables. -/
theorem FalsePositive.exists_masked {u : Fin (D + κ) → F} {R : Masks F D κ} (h : FalsePositive u R) :
    ∃ m, ∃ θ ≠ 0, (masked m θ u R).1 ∈ Submodule.span F (Set.range (masked m θ u R).2) := by
  obtain ⟨-, combination, nonzero⟩ := h
  simp only [Submodule.mem_span_range_iff_exists_fun] at combination ⊢
  obtain ⟨θ, rfl⟩ := combination
  obtain ⟨m, hm⟩ : ∃ m, θ m ≠ 0 := not_forall.1 fun zero => nonzero (by simp [zero])
  refine ⟨m, θ m, hm, fun i => θ (m.succAbove i), ?_⟩
  rw [Fin.sum_univ_succAbove _ m]
  exact (add_sub_cancel_left ..).symm

namespace Hypergraph
variable [Fintype F] {J C P I : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C] [Finite P] (H : Hypergraph J C P)

/-- **Definition 10.5.** For every table `W` and hyperedge `j`, over uniform masks, the probability that `j` is a false
positive and is not listed is at most `ε`. -/
def Complete (list : Table C P (Fin (D + κ) → F) × Table C P (Masks F D κ) → Law (I → J)) (ε : ℝ) : Prop :=
  ∀ W j, ((unif (Table C P (Masks F D κ))).ex fun R =>
    (list (W, R)).pr fun l => FalsePositive (H.sum W j) (H.sum R j) ∧ ∀ i, l i ≠ j) ≤ ε

section
variable {H} {list : Table C P (Fin (D + κ) → F) × Table C P (Masks F D κ) → Law (I → J)} {ε ε' : ℝ}

theorem Complete.mono (h : H.Complete list ε) (le : ε ≤ ε') : H.Complete list ε' := fun W j => (h W j).trans le

/-- The order of the list does not matter. -/
theorem Complete.renumber (h : H.Complete list ε) {I' : Type} (e : I' ≃ I) :
    H.Complete (fun p => (list p).map fun l i => l (e i)) ε := fun W j => by
  refine le_trans (Law.ex_mono _ fun R => ?_) (h W j)
  rw [Law.pr_map]
  exact Law.pr_mono _ fun l missed => ⟨missed.1, fun i => by simpa using missed.2 (e.symm i)⟩

end

variable [Finite J] [Inhabited C] [DecidableEq C] (inverter : Table C P (Entry F D κ) × (Fin κ → F) → Law J)
  (m : ℕ) [NeZero m]

/-- The listing function. It makes `m ^ (K + 1)` attempts for each guess of a mask and its coefficient. -/
def listing (p : Table C P (Fin (D + κ) → F) × Table C P (Masks F D κ)) :
    Law ((Fin (D + 1) × F) × Fin (m ^ (Fintype.card C + 1)) → J) :=
  Law.pi fun i => (resample m fun e => masked i.1.1 i.1.2 (p.1 e) (p.2 e)).bind (H.findZero inverter)

/-- The probability that all the attempts on the index `s` miss the hyperedge `j`. -/
def missed (j : J) (s : Table C P (Entry F D κ)) : ℝ :=
  ((resample m s).bind (H.findZero inverter)).pr (· ≠ j) ^ m ^ (Fintype.card C + 1)

/-- If a hyperedge is not listed, then the attempts for any one guess have missed it. -/
theorem pr_unlisted_le (W : Table C P (Fin (D + κ) → F)) (R : Table C P (Masks F D κ)) (j : J) (k : Fin (D + 1))
    (θ : F) :
    ((H.listing inverter m (W, R)).pr fun l => ∀ i, l i ≠ j) ≤ H.missed inverter m j fun e => masked k θ (W e) (R e) :=
  have nonneg (s) : 0 ≤ H.missed inverter m j s := pow_nonneg (Law.pr_nonneg _ _) _
  have le_one (s) : H.missed inverter m j s ≤ 1 := pow_le_one₀ (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
  calc _ = ∏ g : Fin (D + 1) × F, H.missed inverter m j fun e => masked g.1 g.2 (W e) (R e) := by
        rw [listing, Law.pr_pi_forall _ fun _ j' => j' ≠ j, Fintype.prod_prod_type]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, missed]
    _ ≤ _ := by
        classical
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (k, θ))]
        exact mul_le_of_le_one_right (nonneg _) (Finset.prod_le_one₀ (fun _ _ => nonneg _) fun _ _ => le_one _)

/-- **Lemma 10.6.** If the inverter succeeds with probability `p`, then the listing function misses a false positive of
an arbitrary table with probability at most `exp (-m p / 8)`. -/
theorem listing_complete :
    H.Complete (H.listing inverter m) (Real.exp (-(m * (recovery (H.Φ F D κ) inverter / 8)))) := by
  intro W j
  -- Fix the entries `a` of the masks on `j`. They decide whether `j` is a false positive.
  rw [H.ex_plant j]
  refine Law.ex_le_const _ fun a => ?_
  simp only [sum_plant]
  by_cases positive : FalsePositive (H.sum W j) (∑ t, a t)
  swap
  · simpa only [positive, false_and, Law.pr_false, Law.ex_const] using (Real.exp_pos _).le
  -- For the right guess, `j` is a zero of the masked table, whose other entries are uniform.
  obtain ⟨k, θ, nonzero, zero⟩ := positive.exists_masked
  refine (Law.ex_mono _ fun R =>
    (Law.pr_mono _ fun _ h => h.2).trans (H.pr_unlisted_le inverter m W (H.plant j a R) j k θ)).trans ?_
  rw [H.ex_map_plant j a (fun e => bijective_masked k nonzero (W e)) (H.missed inverter m j)]
  -- So the disguise finds `j` on average over these entries, and resampling finds it for almost all of them.
  have finds := H.findZero_finds inverter j (fun t => masked k θ (W (t, H.place t j)) (a t))
    (by rw [sum_masked]; exact positive.1.comp _ Fin.succAbove_right_injective) (by rw [sum_masked]; exact zero)
  exact (H.resampling m j _ _ finds).trans_eq (by congr 1; ring)

end Hypergraph
end MerklePuzzles
