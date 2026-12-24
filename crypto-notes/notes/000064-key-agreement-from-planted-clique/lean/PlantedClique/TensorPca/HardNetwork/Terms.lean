import PlantedClique.TensorPca.HardNetwork.OpenNetworks
import PlantedClique.TensorPca.HardNetwork.Secrets

/-!
# The terms of a partial contraction

Each node carries independent signs whose means are the spike `τ v ⊗ v ⊗ v`. Write these signs as the spike plus noise,
and expand the contraction by the set of nodes that take the noise. Put `s = m ^ (1/4)`. We do not normalize, so with
noise on every node a coordinate has a size of about `(s³) ^ (2 h + 1) / s`.

Each edge between the noise and the spike makes a term smaller by a factor `s`. So only two terms matter: the spike at
every node, which is the same for all networks, and the noise at every node, which is nearly uncorrelated between
different networks. The paper uses that every other term cuts the cycle twice. One cut edge is enough for us, because we
bound the length of a term and its component along the secret separately.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Finset Matrix OpenNetwork

variable {h m : ℕ} {s τ : ℝ} {v : Fin m → ℝ}

/-- The setting of Step 3. The number `s` is `m ^ (1/4)`, the secret `v` is a unit vector, the strength `τ` is at most
the threshold `s³`, and the entries of the spike can be the means of signs. -/
structure Subcritical (s τ : ℝ) (v : Fin m → ℝ) : Prop where
  one_le : 1 ≤ s
  side : (m : ℝ) = s ^ 4
  unit : v ⬝ᵥ v = 1
  weak : |τ| ≤ s ^ 3
  flat : ∀ c, |spike τ v c| ≤ 1

theorem Subcritical.pos (h : Subcritical s τ v) : 0 < s := one_pos.trans_le h.one_le

/-- A flat secret is in this setting. -/
theorem Flat.subcritical [NeZero m] (flat : Flat v) (weak : |τ| ≤ threshold m) : Subcritical (√(√m)) τ v where
  one_le := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos m)))
  side := by rw [pow_mul _ 2 2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt m.cast_nonneg]
  unit := dotProduct_self_of_unit flat.1
  weak := weak.trans_eq (threshold_eq m)
  flat := flat.abs_spike_le_one weak

/-- Signs with the means `μ` on every node, all independent. -/
abbrev onNodes (h : ℕ) (μ : Triple m → ℝ) : Law (Node h → Triple m → Bool) := (signs μ).iid (Node h)

/-- The noise in the signs `y`, or else their means `μ`. -/
def piece (μ : Triple m → ℝ) (noise : Bool) (y : Triple m → Bool) (c : Triple m) : ℝ :=
  if noise then sgn (y c) - μ c else μ c

/-- The term in which the nodes of `S` take the noise and the others take the means. -/
def OpenNetwork.term (H : OpenNetwork h) (μ : Triple m → ℝ) (S : Node h → Bool) (y : Node h → Triple m → Bool) :
    Fin m → ℝ :=
  H.contract fun u => piece μ (S u) (y u)

/-- The terms add up to the contraction. -/
theorem sum_term (H : OpenNetwork h) (μ : Triple m → ℝ) (y : Node h → Triple m → Bool) (x : Fin m) :
    ∑ S, H.term μ S y x = H.contract (fun u c => sgn (y u c)) x :=
  (H.contract_sum (fun u b => piece μ b (y u)) x).symm.trans (by simp [piece])

/-- With the spike at every node, the contraction is a multiple of the secret. -/
theorem term_spike (H : OpenNetwork h) (unit : v ⬝ᵥ v = 1) (y : Node h → Triple m → Bool) (x : Fin m) :
    H.term (spike τ v) (fun _ => false) y x = τ ^ (2 * h + 1) * v x :=
  (H.contract_const_mul τ (fun _ c => ∏ d, v (c d)) x).trans (by simp [H.contract_cubes fun _ => v, unit])

/-! ## Second moments -/

/-- The entries of the noise are uncorrelated, and have variance at most 1. -/
theorem abs_ex_noise_mul_le {μ : Triple m → ℝ} (flat : ∀ c, |μ c| ≤ 1) (c c' : Triple m) :
    |(signs μ).ex fun y => piece μ true y c * piece μ true y c'| ≤ if c = c' then 1 else 0 := by
  split_ifs with same
  · subst same
    simp only [piece, ite_true, signs]
    rw [Law.ex_pi_apply (fun c => randomSign (μ c)) c fun b => (sgn b - μ c) * (sgn b - μ c), ex_randomSign,
      clip_of_abs_le (flat c), sgn_true, sgn_false]
    exact abs_le.2 ⟨by linarith [(sq_le_one_iff_abs_le_one _).2 (flat c)], by linarith [sq_nonneg (μ c)]⟩
  · have independent := Law.ex_pi_prod_finset (fun c => randomSign (μ c)) {c, c'} fun c b => sgn b - μ c
    simpa [prod_pair same, Law.ex_sub, clip_of_abs_le (flat c), piece, signs] using independent

/-- The second moments of the noise and of the spike are both products over the three legs. These are their factors,
scaled to length 1: the identity matrix, and `v vᵀ` in absolute value. -/
def profile (s : ℝ) (v : Fin m → ℝ) (noise : Bool) (x : Fin m × Fin m) : ℝ :=
  if noise then if x.1 = x.2 then 1 / s ^ 2 else 0 else |v x.1 * v x.2|

theorem profile_nonneg (s : ℝ) (v : Fin m → ℝ) (b : Bool) (x : Fin m × Fin m) : 0 ≤ profile s v b x := by
  unfold profile; positivity

/-- The factor that an edge contributes, given whether each of its ends takes the noise. -/
def edgeCost (s : ℝ) (b b' : Bool) : ℝ := if b = b' then 1 else 1 / s ^ 2

/-- The counterpart of (Cut). Count the open leg as an edge whose far end is of the kind `b`. Unless every node is of
that kind too, some edge joins the two kinds. -/
theorem prod_edgeCost_le (large : 1 ≤ s) (H : OpenNetwork h) {S : Node h → Bool} {b : Bool} (mixed : S ≠ fun _ => b) :
    edgeCost s b (S none) * ∏ e, edgeCost s (S (H.ends e).1) (S (H.ends e).2) ≤ 1 / s ^ 2 := by
  have nonneg (b b') : 0 ≤ edgeCost s b b' := by unfold edgeCost; positivity
  have le_one (b b') : edgeCost s b b' ≤ 1 := by
    unfold edgeCost; split_ifs; exacts [le_rfl, div_le_one_of_le₀ (one_le_pow₀ large) (sq_nonneg _)]
  have one_cut {b b'} (differ : b ≠ b') (others : Finset (Edge h)) :
      edgeCost s b b' * ∏ e ∈ others, edgeCost s (S (H.ends e).1) (S (H.ends e).2) ≤ 1 / s ^ 2 :=
    (mul_le_of_le_one_right (nonneg ..) (prod_le_one₀ (fun _ _ => nonneg ..) fun _ _ => le_one ..)).trans_eq
      (ite_eq_right differ)
  obtain rfl | root := eq_or_ne b (S none)
  · obtain ⟨u, differ⟩ := Function.ne_iff.1 mixed
    obtain ⟨e, crosses⟩ := H.exists_cut_edge S differ
    rw [edgeCost, ite_eq_left rfl, one_mul, ← mul_prod_erase _ _ (mem_univ e)]
    exact one_cut crosses _
  · exact one_cut root _

namespace Subcritical

variable (below : Subcritical s τ v) (H : OpenNetwork h) {S : Node h → Bool}

include below

/-- The two profiles have length 1, and are nearly orthogonal. -/
theorem profile_dotProduct (b b' : Bool) : profile s v b ⬝ᵥ profile s v b' = edgeCost s b b' := by
  have unit : ∑ x, |v x| * |v x| = 1 := by simpa only [abs_mul_abs_self, dotProduct] using below.unit
  have := below.pos
  cases b <;> cases b' <;> simp only [dotProduct, profile, edgeCost, Fintype.sum_prod_type, abs_mul, Bool.false_eq_true,
    Bool.true_eq_false, ite_true, ite_false, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ]
  · simp only [mul_mul_mul_comm |v _| |v _| |v _|, ← sum_mul_sum, unit, mul_one]
  · rw [← sum_mul, unit, one_mul]
  · rw [← mul_sum, unit, mul_one]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, below.side]
    field_simp

/-- The second moments on one node are at most a product of three profiles. -/
theorem abs_ex_piece_mul_le (b : Bool) (c c' : Triple m) :
    |(signs (spike τ v)).ex fun y => piece (spike τ v) b y c * piece (spike τ v) b y c'|
      ≤ (s ^ 3) ^ 2 * ∏ d, profile s v b (c d, c' d) := by
  have := below.pos
  have nonneg : 0 ≤ ∏ d, profile s v b (c d, c' d) := prod_nonneg fun _ _ => profile_nonneg ..
  cases b
  · calc _ = |τ| ^ 2 * ∏ d, profile s v false (c d, c' d) := by
          simp only [piece, profile, spike, Bool.false_eq_true, ite_false, Law.ex_const, Fin.prod_univ_three, abs_mul]
          ring
      _ ≤ _ := by grw [below.weak]
  · refine (abs_ex_noise_mul_le below.flat c c').trans ?_
    split_ifs with same
    · simp only [same, profile, ite_true, Fin.prod_univ_three]
      exact le_of_eq (by field_simp)
    · positivity

/-- So the second moments of a term are at most a product over the edges. -/
theorem abs_ex_term_mul_le (S : Node h → Bool) (x : Fin m × Fin m) :
    |(onNodes h (spike τ v)).ex fun y => H.term (spike τ v) S y x.1 * H.term (spike τ v) S y x.2|
      ≤ ((s ^ 3) ^ 2) ^ (2 * h + 1) * (profile s v (S none) x * ∏ e, edgeCost s (S (H.ends e).1) (S (H.ends e).2)) := by
  simp only [term, contract_mul_contract, ← below.profile_dotProduct]
  rw [← H.contract_cubes fun u => profile s v (S u), ← contract_const_mul,
    H.ex_contract _ fun u y (c : Fin 3 → Fin m × Fin m) =>
      piece (spike τ v) (S u) y (fun d => (c d).1) * piece (spike τ v) (S u) y fun d => (c d).2]
  exact H.abs_contract_le (fun u _ => below.abs_ex_piece_mul_le (S u) _ _) x

/-- Close the open leg with one of the two profiles. Unless every node is of that kind too, this loses a factor `s²`. -/
theorem sum_profile_mul_le {b : Bool} (mixed : S ≠ fun _ => b) :
    ∑ x, profile s v b x * |(onNodes h (spike τ v)).ex fun y =>
      H.term (spike τ v) S y x.1 * H.term (spike τ v) S y x.2| ≤ ((s ^ 3) ^ (2 * h + 1) / s) ^ 2 :=
  calc _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (below.abs_ex_term_mul_le H S x) (profile_nonneg ..)
    _ = ((s ^ 3) ^ 2) ^ (2 * h + 1) * (edgeCost s b (S none) * ∏ e, edgeCost s (S (H.ends e).1) (S (H.ends e).2)) := by
      rw [← below.profile_dotProduct b, dotProduct, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ((s ^ 3) ^ 2) ^ (2 * h + 1) * (1 / s ^ 2) := by grw [prod_edgeCost_le below.one_le H mixed]
    _ = _ := by rw [div_pow, pow_right_comm _ 2, mul_one_div]

/-- A term with any noise in it has a small component along the secret. -/
theorem ex_term_dotProduct_sq_le (noisy : S ≠ fun _ => false) :
    ((onNodes h (spike τ v)).ex fun y => (v ⬝ᵥ H.term (spike τ v) S y) ^ 2) ≤ ((s ^ 3) ^ (2 * h + 1) / s) ^ 2 := by
  refine le_trans ?_ (below.sum_profile_mul_le H noisy)
  simp only [dotProduct, sq, sum_mul_sum, Law.ex_sum, Fintype.sum_prod_type, mul_mul_mul_comm (v _) (H.term _ _ _ _),
    Law.ex_const_mul]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => (le_abs_self _).trans_eq (abs_mul _ _)

/-- A term with any spike in it is short. -/
theorem ex_term_sq_le (spiked : S ≠ fun _ => true) :
    ((onNodes h (spike τ v)).ex fun y => ∑ x, H.term (spike τ v) S y x ^ 2) ≤ ((s ^ 3) ^ (2 * h + 1)) ^ 2 := by
  have bound := below.sum_profile_mul_le H spiked
  simp only [profile, ite_true, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ] at bound
  rw [← mul_sum, one_div_mul_eq_div, div_pow, div_le_div_iff_of_pos_right (pow_pos below.pos 2)] at bound
  rw [Law.ex_sum]
  exact (sum_le_sum fun x _ => by simpa only [sq] using le_abs_self _).trans bound

/-- With noise at every node, different networks have correlation at most `1 / m`. -/
theorem ex_noise_mul_le [DecidableEq (OpenNetwork h)] (H' : OpenNetwork h) (x : Fin m) :
    ((onNodes h (spike τ v)).ex fun y =>
      H.term (spike τ v) (fun _ => true) y x * H'.term (spike τ v) (fun _ => true) y x)
        ≤ (m : ℝ) ^ (3 * h + 1) * ((if H = H' then 1 else 0) + 1 / m) := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 x.pos
  have terms : Fintype.card (Edge h → Fin m) = m ^ (3 * h + 1) := by simp; congr 1; omega
  -- Two products of noise are uncorrelated unless they have the same entry on every node.
  have each (i i' : Edge h → Fin m) : ((onNodes h (spike τ v)).ex fun y =>
      ∏ u, piece (spike τ v) true (y u) (H.entry i x u) * piece (spike τ v) true (y u) (H'.entry i' x u))
        ≤ if i = i' then if ∀ u, H.entry i x u = H'.entry i' x u then 1 else 0 else 0 := by
    rw [Law.ex_pi_prod _ fun u y => piece _ true y (H.entry i x u) * piece _ true y (H'.entry i' x u), ← ite_and]
    simp only [and_iff_right_of_imp eq_of_entry_eq, ← Fintype.prod_boole]
    exact le_of_abs_le (by grw [abs_prod, abs_ex_noise_mul_le below.flat])
  -- So it remains to count the terms that the two networks have in common.
  simp only [term, contract, sum_mul_sum, ← prod_mul_distrib, Law.ex_sum]
  grw [each]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_boole]
  split_ifs with same
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    exact_mod_cast (card_le_univ _).trans_eq terms
  · have few := card_common_terms_le same x
    rw [Fintype.card_fin, terms] at few
    rw [zero_add, mul_one_div, le_div_iff₀ pos]
    exact_mod_cast few

end Subcritical

end PlantedClique.Pca.HardNetwork
