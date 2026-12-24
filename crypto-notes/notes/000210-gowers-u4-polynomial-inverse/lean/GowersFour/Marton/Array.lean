import GowersFour.Marton.Ruzsa
import GowersFour.Background.PrimeField
/-!
# The row sums and the column sums of a square array are nearly independent

This file and the next follow Gowers, Green, Manners and Tao, *Marton's conjecture in abelian groups with bounded
torsion*.

The multidistance of `p` distributions is the entropy of their sum less their mean entropy. We try to lower it without
moving far, by passing to sums or to fibres of sums. If all these attempts fail, then in a `p × p` array of independent
samples the row sums and the column sums are nearly independent, given the total.
-/

noncomputable section

open BigOperators Law

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]

/-- The multidistance `D`. -/
def multiDist (μ : ZMod p → Law G) : ℝ := (∑ i, μ i).entropy - 𝔼 i, (μ i).entropy

/-- The distributions `μ i` are all within about `K` of a centre `ρ`, and moving them lowers their multidistance by at
most `η` times the distance moved. -/
structure Stuck (μ : ZMod p → Law G) (ρ : Law G) (K η : ℝ) : Prop where
  rate_nonneg : 0 ≤ η
  centre : d[ρ ; ρ] ≤ K
  growth_le : ∀ i, growth ρ (μ i) ≤ K
  le_entropy : ∀ i, ρ.entropy - K ≤ (μ i).entropy
  minimal : ∀ ν : ZMod p → Law G, multiDist μ ≤ multiDist ν + η * (K + 𝔼 i, d[ν i ; -ρ])

variable {μ : ZMod p → Law G} {ρ : Law G} {K η : ℝ}

theorem Stuck.nonneg (h : Stuck μ ρ K η) : 0 ≤ K := (ruzsaDist_nonneg ρ ρ).trans h.centre

/-- The attempt to pass to the fibres `(A i | B i + A i)`, for independent `A i ∼ α i` and `B i ∼ β i`. -/
theorem Stuck.fibres (h : Stuck μ ρ K η) (α β : ZMod p → Law G) {L : ℝ}
    (near : ∀ i, d[α i ; -ρ] + ((β i + α i).entropy - (β i).entropy) / 2 ≤ L) :
    multiDist μ ≤ ((pi β).prod (pi α)).condEntropy (fun w => ∑ i, w.2 i) (fun w => w.1 + w.2) -
      (𝔼 i, ((β i).entropy + (α i).entropy - (β i + α i).entropy)) + η * (K + L) := by
  let m (i : ZMod p) := (β i).prod (α i)
  let sum (w : G × G) := w.1 + w.2
  let ν (i : ZMod p) := fibre (m i) Prod.snd sum
  let sums := pi fun i => (m i).map sum
  have each (i) : (m i).condEntropy Prod.snd sum = (β i).entropy + (α i).entropy - (β i + α i).entropy := by
    rw [condEntropy, ← entropy_prod, (m i).entropy_map_congr (fun w => (w.2, w.1 + w.2)) fun w => w]
    rfl
  have total : ((pi β).prod (pi α)).condEntropy (fun w => ∑ i, w.2 i) (fun w => w.1 + w.2) =
      sums.ex fun y => (∑ i, ν i (y i)).entropy := by
    have := condEntropy_eq_ex (pi m) (fun w => ∑ i, (w i).2) fun w i => sum (w i)
    rw [← pi_map m fun _ => sum] at this
    refine Eq.trans (by rw [pi_prod]; rfl) (this.trans (ex_congr_support _ fun y hy => ?_))
    simp only [funext_iff]
    rw [pi_cond (μ := m) (E := fun i w => sum w = y i) fun i => mass_pos (mem_support_pi.1 hy i),
      pi_map_sum (fun i => (m i).cond (sum · = y i)) fun _ => Prod.snd]
    simp only [ν, fibre]
  have entropies : (sums.ex fun y => 𝔼 i, (ν i (y i)).entropy) =
      𝔼 i, ((β i).entropy + (α i).entropy - (β i + α i).entropy) :=
    (ex_expect _ _).trans <| Finset.expect_congr rfl fun i _ =>
      (ex_pi_apply (fun i => (m i).map sum) i fun y => (ν i y).entropy).trans
        ((ex_entropy_fibre (m i) Prod.snd sum).trans (each i))
  have moved : (sums.ex fun y => 𝔼 i, d[ν i (y i) ; -ρ]) ≤ L :=
    (ex_expect _ _).trans_le <| Finset.expect_le Finset.univ_nonempty fun i _ =>
      (ex_pi_apply (fun i => (m i).map sum) i fun y => d[ν i y ; -ρ]).trans_le <|
        (ex_ruzsaDist_fibre_le (m i) Prod.snd sum (-ρ)).trans (by rw [mutualInfo, each, prod_map_snd]; linarith [near i])
  have tried := sums.const_le_ex fun y => h.minimal fun i => ν i (y i)
  rw [total]
  simp only [multiDist, ex_add, ex_sub, ex_const_mul, ex_const] at tried entropies ⊢
  linarith [mul_le_mul_of_nonneg_left moved h.rate_nonneg]

/-- The chain rule, for one more column `A`. Here `B` is the sum of the earlier columns, `Z` is a statistic of them, and
`π` adds up the entries of a column. -/
theorem chain_rule {Ω V : Type} [AddCommGroup V] (P : Law Ω) (A B : Ω → V) (Z : Ω → G) (π : V → G) (g : G → G)
    (add : ∀ u v, π (u + v) = π u + π v) (indep : P.Indep (fun w => (Z w, B w)) A) :
    P.condEntropy (fun w => Z w + g (π (A w))) (fun w => π (B w + A w)) -
        P.condEntropy (fun w => Z w + g (π (A w))) (fun w => B w + A w) + (P.map fun w => π (B w + A w)).entropy ≤
      P.condEntropy Z (fun w => π (B w)) - P.condEntropy Z B + (P.map fun w => π (B w)).entropy +
        P.mutualInfo (fun w => π (A w)) fun w => B w + A w := by
  let new (w : Ω) := Z w + g (π (A w))
  let both (w : Ω) := (π (A w), Z w)
  have process := P.condMutualInfo_mono new (fun w => B w + A w) (fun w => π (B w + A w)) both (fun w => B w + A w)
    (fun w => π (B w + A w)) (fun _ _ _ _ => Iff.rfl) fun _ _ _ _ _ => ⟨congrArg fun t : G × G => t.2 + g t.1, id⟩
  have drop {α : Type} (X : Ω → α) : (P.condEntropy X fun w => (B w + A w, π (B w + A w))) =
      P.condEntropy X fun w => B w + A w := P.condEntropy_congr _ _ _ _
  have upper : (P.map fun w => (both w, π (B w + A w))).entropy ≤
      (P.map fun w => (Z w, π (B w))).entropy + (P.map fun w => π (A w)).entropy := by
    simp only [add]
    exact (P.entropy_comp_le (fun w => ((Z w, π (B w)), π (A w))) fun t => ((t.2, t.1.1), t.1.2 + t.2)).trans
      (P.entropy_pair_le _ _)
  have lower := P.condEntropy_le_given_comp Z (fun w => (B w, A w)) fun t => (π t.2, t.1 + t.2)
  have chain := P.condEntropy_pair (fun w => π (A w)) Z fun w => B w + A w
  simp only [condMutualInfo, drop] at process
  simp only [mutualInfo, condEntropy, new, both] at *
  linarith [indep.entropy_pair, (indep.comp Prod.snd fun a => a).entropy_pair, P.entropy_pair_assoc Z B A]

/-- For independent entries `x i j ∼ ν j i`, the joint distribution of `∑ i x_ij`, `∑ j x_ij` and `∑ x_ij`. -/
def moments [Module (ZMod p) G] (ν : ZMod p → ZMod p → Law G) : Law (G × G × G) :=
  ∑ j, ∑ i, (ν j i).map fun x => (i • x, j • x, x)

/-- If every column of the array is a rearrangement of `μ`, the two moments are nearly independent given the total. -/
theorem Stuck.nearly_independent [Module (ZMod p) G] (h : Stuck μ ρ K η) (σ : ZMod p → Equiv.Perm (ZMod p)) :
    (moments fun j i => μ (σ j i)).condMutualInfo (·.1) (·.2.1) (·.2.2) ≤ 2 * p ^ 2 * η * K := by
  let column (j i : ZMod p) := μ (σ j i)
  let P := pi fun j => pi (column j)
  let π (v : ZMod p → G) := ∑ i, v i
  -- The row sums over a set of columns, their distributions, and the moment of the column sums.
  let B (S : Finset (ZMod p)) (x : ZMod p → ZMod p → G) := ∑ j ∈ S, x j
  let R (S : Finset (ZMod p)) (i : ZMod p) := ∑ j ∈ S, column j i
  let Z (S : Finset (ZMod p)) (x : ZMod p → ZMod p → G) := ∑ j ∈ S, j • π (x j)
  let info (S : Finset (ZMod p)) := P.condEntropy (Z S) (fun x => π (B S x)) - P.condEntropy (Z S) (B S)
  have lawπ (ν : ZMod p → Law G) : (pi ν).map π = ∑ i, ν i := pi_map_sum ν (fun _ x => x) _
  have lawB (S) : P.map (B S) = pi (R S) := (pi_map_sum _ (fun _ x => x) S).trans (pi_sum column S).symm
  have lawπB (S) : (P.map fun x => π (B S x)) = ∑ i, R S i := by rw [← lawπ, ← lawB, Law.map_map]
  have twoK := mul_le_mul_of_nonneg_right (two_le_prime (p := p)) h.nonneg
  have growthR (S i) : growth ρ (R S i) ≤ p * K := (growth_sum_le ρ S fun j => h.growth_le _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (S.card_le_univ.trans_eq (ZMod.card p))) h.nonneg)
  have entropyR {S} (hS : S.Nonempty) (i) : ρ.entropy - K ≤ (R S i).entropy :=
    (h.le_entropy _).trans (entropy_le_sum (column · i) hS.choose_spec)
  -- Each new column adds little information, because passing to fibres does not lower the multidistance.
  have main (S : Finset (ZMod p)) (hS : S.Nonempty) :
      info S + multiDist (R S) ≤ multiDist μ + (S.card - 1) * (2 * p * η * K) := by
    have same (j) : multiDist (column j) = multiDist μ := by
      rw [multiDist, Equiv.sum_comp (σ j) μ, multiDist]
      exact congrArg _ (Fintype.expect_equiv (σ j) _ _ fun _ => rfl)
    induction hS using Finset.Nonempty.cons_induction with
    | singleton j =>
      simp only [info, Z, B, R, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
      linarith [P.condEntropy_comp_self (fun x => π (x j)) (j • ·), same j,
        P.condEntropy_nonneg (fun x => j • π (x j)) fun x => x j]
    | cons j S hj hS ih =>
      have longer (i) : R (S.cons j hj) i = R S i + column j i := (Finset.sum_cons hj).trans (add_comm _ _)
      have indep : P.Indep (fun x => (Z S x, B S x)) fun x => x j := by
        simpa only [← prod_mk_sum] using indep_sum_apply (fun j => pi (column j)) (fun j v => (j • π v, v)) hj
      have joint : (P.map fun x => (B S x, x j)) = (pi (R S)).prod (pi (column j)) :=
        Eq.trans (indep.comp Prod.snd fun a => a) (congrArg₂ Law.prod (lawB S) (pi_map_apply _ j))
      have lawA : (P.map fun x => π (x j)) = ∑ i, column j i :=
        (congrArg (Law.map · π) (pi_map_apply (fun j => pi (column j)) j)).trans (lawπ _)
      have chain := chain_rule P (· j) (B S) (Z S) π (j • ·) (fun _ _ => Finset.sum_add_distrib) indep
      have tried := h.fibres (column j) (R S) (L := 2 * p * K - K) fun i => by
        rw [ruzsaDist_neg, ← longer]
        linarith [h.growth_le (σ j i), h.le_entropy (σ j i), entropy_le_growth ρ (R (S.cons j hj) i),
          growthR (S.cons j hj) i, entropyR hS i]
      rw [← joint, condEntropy_map] at tried
      have newB (x) : B S x + x j = B (S.cons j hj) x := (add_comm _ _).trans (Finset.sum_cons hj).symm
      have newZ (x) : Z S x + j • π (x j) = Z (S.cons j hj) x := by simp only [Z, Finset.sum_cons, add_comm]
      specialize same j
      simp only [mutualInfo, newB, newZ, lawπB, lawA, ← longer, Finset.expect_add_distrib,
        Finset.expect_sub_distrib] at chain tried
      simp only [multiDist, info, Finset.card_cons, Nat.cast_succ] at ih same tried ⊢
      linarith
  -- Nor does passing to the row sums.
  have moved : 𝔼 i, d[R .univ i ; -ρ] ≤ 2 * p * K - K := Finset.expect_le Finset.univ_nonempty fun i _ => by
    linarith [ruzsaDist_neg (R .univ i) ρ, growthR .univ i, entropyR Finset.univ_nonempty i, h.nonneg]
  have final := main .univ Finset.univ_nonempty
  rw [Finset.card_univ, ZMod.card] at final
  have realize : moments column = P.map fun x => (∑ i, i • B .univ x i, Z .univ x, π (B .univ x)) := by
    simp only [moments, ← pi_map_sum]
    refine Law.map_congr _ fun x => ?_
    simp only [← prod_mk_sum, B, Z, π, Finset.sum_apply, Finset.smul_sum, Prod.mk.injEq, true_and]
    exact ⟨Finset.sum_comm, Finset.sum_comm⟩
  rw [realize, condMutualInfo_comm, condMutualInfo_map]
  refine le_trans (b := info .univ) (sub_le_sub_left
    (P.condEntropy_le_given_comp (Z .univ) (B .univ) fun v => (∑ i, i • v i, π v)) _) ?_
  linarith [h.minimal (R .univ), mul_le_mul_of_nonneg_left moved h.rate_nonneg]

end GowersFour
