import PlantedClique.Patterns
import PlantedClique.Signals.UniformSigns
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Moments

/-!
# Signals and signed counts (Section 7)

A signal has one sparse matrix for each edge of a pattern, and adding it to noise biases the signed count. It is made
from a secret set of points at each node, with signs that cancel around every node.

One calculation shows both why the parties agree and what Eve has to compute: anyone who does not know a signal, and so
averages over it, is left with the signed count. We make this calculation in `Signals/Scrambling.lean`, in a generality
that also serves the reductions. In the words of that file, a signal is a scrambled block of ones.

A signal is drawn here from a permutation for each node and from fair coins. That this gives the law of Definition 7.2
is checked in `law_secretSet` for the sets, and in `Signals/UniformSigns.lean` for the signs.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {v m s : ℕ}

/-! ## Secret sets -/

/-- The points that a permutation sends to the first `s` places. -/
def secretSet (s : ℕ) (π : Equiv.Perm (Fin m)) : Finset (Fin m) := {i | (π i).val < s}

@[simp] theorem mem_secretSet {π : Equiv.Perm (Fin m)} {i : Fin m} : i ∈ secretSet s π ↔ (π i).val < s := by
  simp [secretSet]

theorem card_secretSet (s : ℕ) (π : Equiv.Perm (Fin m)) : #(secretSet s π) = min m s :=
  (card_equiv π (by simp)).trans Fin.card_filter_val_lt

/-- **Definition 7.2.** A uniform permutation gives a uniform set of `s` points. -/
theorem law_secretSet (h : ((univ : Finset (Fin m)).powersetCard s).Nonempty) : law (secretSet s) = unifOn _ h := by
  obtain ⟨first, rfl, preimage⟩ : ∃ first : Finset (Fin m), #first = s ∧
      ∀ π : Equiv.Perm (Fin m), secretSet s π.symm = first.image π := by
    refine ⟨secretSet s (.refl _), by simpa [card_secretSet] using h, fun π => Finset.ext fun i => ?_⟩
    obtain ⟨j, rfl⟩ := Equiv.surjective π i
    simp
  rw [← law_perm_image first h, ← funext preimage]
  exact congrArg (Law.map · _) (law_bijective Equiv.symm_bijective).symm

/-- **Lemma 7.3(c).** A secret set rarely meets a given set of `s` points in `j` or more. -/
theorem pr_secretSet_meets (hs : s ≤ m) {S : Finset (Fin m)} (hS : #S ≤ s) (j : ℕ) :
    ((unif (Equiv.Perm (Fin m))).pr fun π => j ≤ #(S ∩ secretSet s π)) ≤ ((s : ℝ) ^ 2 / m) ^ j := by
  have some : ((univ : Finset (Fin m)).powersetCard s).Nonempty := by simpa using hs
  have contains (T : Finset (Fin m)) : ((unif _).pr fun π => T ⊆ secretSet s π) ≤ ((s : ℝ) / m) ^ #T := by
    simpa only [← law_secretSet some, pr_law, card_fin] using pr_powersetCard_superset_le some (subset_univ T)
  simp only [← filter_mem_eq_inter]
  calc _ ≤ (#S).choose j * ((s : ℝ) / m) ^ j := Law.pr_le_card_le_choose_mul _ S _ fun T _ size => size ▸ contains T
    _ ≤ (s : ℝ) ^ j * ((s : ℝ) / m) ^ j := by grw [Nat.choose_le_pow, hS, Nat.cast_pow]
    _ = _ := by ring

/-! ## Signals -/

namespace Pattern

variable (H : Pattern v)

/-- The two nodes of an edge. -/
def ends (e : H.edges) (second : Bool) : Fin (v + 1) := if second then e.1.2 else e.1.1

/-- The signal with the coins `ω`. A cell between two secret sets holds the product of the signs of its points. -/
def signalOf (s : ℕ) (ω : Scrambler (Fin (v + 1)) H.edges Bool m) (e : H.edges) (c : Fin m × Fin m) : ℝ :=
  if (ω.1 e.1.1 c.1).val < s ∧ (ω.1 e.1.2 c.2).val < s then
    legSign H.ends ω.2 (e, false) c.1 * legSign H.ends ω.2 (e, true) c.2
  else 0

/-- **Definition 7.2.** A random signal with sets of `s` out of `m` points. -/
def signal (m s : ℕ) : Law (H.edges → Fin m × Fin m → ℝ) := law (H.signalOf s)

/-- A signal is ±1 between the secret sets and 0 elsewhere. -/
theorem abs_signalOf (ω : Scrambler (Fin (v + 1)) H.edges Bool m) (e : H.edges) (c : Fin m × Fin m) :
    |H.signalOf s ω e c| = if c ∈ secretSet s (ω.1 e.1.1) ×ˢ secretSet s (ω.1 e.1.2) then 1 else 0 := by
  simp [signalOf, apply_ite abs, abs_mul]

/-! ## Averaging over a signal -/

/-- Every node lies on an edge. -/
theorem exists_ends_eq (hv : 1 ≤ v) (u : Fin (v + 1)) : ∃ e d, H.ends e d = u := by
  obtain rfl | other := eq_or_ne u 0
  · exact ⟨⟨_, H.star (Fin.last v) (Fin.ne_of_val_ne (by simp; omega))⟩, false, rfl⟩
  · exact ⟨⟨_, H.star u other⟩, true, rfl⟩

/-- On each edge, a block of ones between the first `s` points of its two nodes. -/
private def blocks (m s : ℕ) (_ : H.edges) (c : Bool → Fin m) : ℝ := if ∀ d, (c d).val < s then 1 else 0

/-- A signal is a scrambled copy of these blocks. -/
private theorem signalOf_eq_scramble (ω : Scrambler (Fin (v + 1)) H.edges Bool m) (e : H.edges) (c : Bool → Fin m) :
    H.signalOf s ω e (c false, c true) = scramble H.ends ω (H.blocks m s) e c := by
  simp [signalOf, scramble, blocks, ends, mul_comm]

/-- In the blocks, the placements that count are those that stay in the first `s` points of every node. -/
private theorem placementSum_blocks (hv : 1 ≤ v) (hs : s ≤ m) :
    placementSum H.ends (H.blocks m s) = (s : ℝ) ^ (v + 1) := by
  have inside (i : Fin (v + 1) → Fin m) : (∀ e d, (i (H.ends e d)).val < s) ↔
      i ∈ Fintype.piFinset fun _ => secretSet s (.refl (Fin m)) := by
    simp only [Fintype.mem_piFinset, mem_secretSet]
    exact ⟨fun h u => let ⟨e, d, same⟩ := H.exists_ends_eq hv u; same ▸ h e d, fun h _ _ => h _⟩
  simp only [placementSum, blocks, prod_boole, mem_univ, forall_const, inside, sum_boole, filter_mem_eq_inter]
  simp [card_secretSet, hs]

/-- Lemma 7.3(a), before the count is normalized. -/
private theorem ex_signal_prod_eq (hv : 1 ≤ v) (hs : s ≤ m) (z : H.edges → Fin m × Fin m → ℝ) :
    ((H.signal m s).ex fun φ => ∏ e, φ e ⬝ᵥ z e)
      = (s / m) ^ (v + 1) * placementSum H.ends fun e c => z e (c false, c true) := by
  -- A cell is the same as a choice of one point for each of the two legs.
  have cells (x y : Fin m × Fin m → ℝ) :
      x ⬝ᵥ y = (fun c : Bool → Fin m => x (c false, c true)) ⬝ᵥ fun c => y (c false, c true) :=
    (comp_equiv_dotProduct_comp_equiv x y (.boolArrowEquivProd _)).symm
  simp only [signal, ex_law, cells, signalOf_eq_scramble]
  rw [ex_prod_scramble _ (H.exists_ends_eq hv), H.placementSum_blocks hv hs, Fintype.card_fin, div_pow]
  ring

variable {H} {φ ψ : H.edges → Fin m × Fin m → ℝ}

/-- **Lemma 7.3(a).** Averaging over a signal gives the signed count. -/
theorem ex_signal_prod (hv : 1 ≤ v) (hs : s ≤ m) (z : H.edges → Fin m × Fin m → ℝ) :
    ((H.signal m s).ex fun φ => ∏ e, φ e ⬝ᵥ z e) = (s / √m) ^ (v + 1) * H.count fun e i j => z e (i, j) := by
  rw [H.ex_signal_prod_eq hv hs, count, Real.sqrt_pow m.cast_nonneg, mul_div_left_comm, ← div_pow, div_div,
    Real.mul_self_sqrt m.cast_nonneg, mul_comm]
  rfl

/-- **Lemma 7.3(b),** for each fixed signal `ψ`. The inner products of a random signal with it have a product that is
positive on average. -/
theorem ex_signal_prod_signal (hv : 1 ≤ v) (hs : s ≤ m) (hψ : ψ ∈ (H.signal m s).support) :
    ((H.signal m s).ex fun φ => ∏ e, φ e ⬝ᵥ ψ e) = ((s : ℝ) ^ 2 / m) ^ (v + 1) := by
  obtain ⟨ω, rfl⟩ := mem_support_law.1 hψ
  simp only [H.ex_signal_prod_eq hv hs, signalOf_eq_scramble]
  rw [placementSum_scramble, H.placementSum_blocks hv hs, ← mul_pow, div_mul_eq_mul_div, sq]

/-! ## The inner products of two signals -/

theorem abs_signal_le (hφ : φ ∈ (H.signal m s).support) (e : H.edges) (c : Fin m × Fin m) : |φ e c| ≤ 1 := by
  obtain ⟨ω, rfl⟩ := mem_support_law.1 hφ
  rw [abs_signalOf]
  split_ifs <;> norm_num

/-- The number of points of the node `u` that lie in the secret sets of both signals. -/
private def common (s : ℕ) (ω ω' : Scrambler (Fin (v + 1)) H.edges Bool m) (u : Fin (v + 1)) : ℕ :=
  #(secretSet s (ω'.1 u) ∩ secretSet s (ω.1 u))

/-- Two signals are both nonzero in the cells between such points. -/
private theorem sum_abs_mul_signalOf (ω ω' : Scrambler (Fin (v + 1)) H.edges Bool m) (e : H.edges) :
    ∑ c, |H.signalOf s ω e c * H.signalOf s ω' e c| = common s ω ω' e.1.1 * common s ω ω' e.1.2 := by
  simp only [common, abs_mul, abs_signalOf, ite_zero_mul_ite_zero, mul_one, sum_boole, ← Nat.cast_mul, ← card_product]
  congr 2
  grind

/-- On each edge a signal has length `s`. -/
theorem signal_dotProduct_self (hs : s ≤ m) (hφ : φ ∈ (H.signal m s).support) (e : H.edges) :
    φ e ⬝ᵥ φ e = (s : ℝ) ^ 2 := by
  obtain ⟨ω, rfl⟩ := mem_support_law.1 hφ
  simpa only [common, abs_mul_self, inter_self, card_secretSet, min_eq_right hs, sq, dotProduct]
    using sum_abs_mul_signalOf (s := s) ω ω e

/-- Two signals rarely meet in `j` points of a node, so their inner products are rarely above j². -/
theorem pr_signal_overlap (hs : s ≤ m) (hψ : ψ ∈ (H.signal m s).support) (j : ℕ) :
    ((H.signal m s).pr fun φ => ∃ e, (j : ℝ) ^ 2 < |φ e ⬝ᵥ ψ e|) ≤ (v + 1) * ((s : ℝ) ^ 2 / m) ^ j := by
  obtain ⟨ω', rfl⟩ := mem_support_law.1 hψ
  have small {ω} (few : ∀ u, common s ω ω' u < j) (e) : |H.signalOf s ω e ⬝ᵥ H.signalOf s ω' e| ≤ (j : ℝ) ^ 2 := by
    grw [dotProduct, abs_sum_le_sum_abs, sum_abs_mul_signalOf, (few e.1.1).le, (few e.1.2).le, sq]
  have rare (u) : ((unif _).pr fun ω => j ≤ common s ω ω' u) ≤ ((s : ℝ) ^ 2 / m) ^ j := by
    let often (π : Equiv.Perm (Fin m)) := j ≤ #(secretSet s (ω'.1 u) ∩ secretSet s π)
    refine (pr_unif_fst fun π : Fin (v + 1) → _ => often (π u)).trans_le ?_
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Equiv.Perm (Fin m))) u often]
    exact pr_secretSet_meets hs ((card_secretSet _ _).trans_le (min_le_right _ _)) j
  calc _ ≤ (unif _).pr fun ω => ∃ u, j ≤ common s ω ω' u := Law.pr_mono (unif _) fun ω => by contrapose!; exact small
    _ ≤ _ := (Law.pr_exists_le_card_mul_const _ rare).trans_eq (by simp)

end Pattern

end PlantedClique
