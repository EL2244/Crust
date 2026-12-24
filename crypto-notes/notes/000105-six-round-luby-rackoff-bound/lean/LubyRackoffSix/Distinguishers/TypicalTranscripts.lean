import LubyRackoffSix.Rounds
import Shared.Cryptography.Ideal.Permutations
import Shared.Probability.Coupling

/-!
# A typical transcript has few alike pairs

The pairs counted by `T₁*` and `T₆*` agree in a statistic that involves both the plaintext and the ciphertext. An attacker
chooses only one side of each query, so in the ideal world such an agreement happens only by chance.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Cryptography

variable {G H U X V : Type} [DecidableEq U]

/-! ## The queries to one user -/

theorem length_atKey (user : U) (τ : List ((U × Bool × X) × X)) :
    (atKey user τ).length = (τ.map fun e => if e.1.1 = user then 1 else 0).sum := by
  induction τ with
  | nil => rfl
  | cons e τ ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    by_cases h : e.1.1 = user <;> simp [atKey, h, add_comm]

theorem sum_length_atKey [Fintype U] (τ : List ((U × Bool × X) × X)) : ∑ user, (atKey user τ).length = τ.length := by
  simp only [length_atKey]
  induction τ with
  | nil => simp
  | cons e τ ih => simp [sum_add_distrib, ih, add_comm]

/-- The distinguisher sends at most `n` queries to the user. -/
abbrev AsksUserAtMost (D : QueryAlg (U × Bool × X) X Bool) (user : U) (n : ℕ) : Prop :=
  D.CostsAtMost (fun query => if query.1 = user then 1 else 0) n

theorem AsksUserAtMost.length_le {D : QueryAlg (U × Bool × X) X Bool} {user : U} {n : ℕ} (hD : AsksUserAtMost D user n)
    (O : U × Bool × X → X) : (atKey user (D.trace O)).length ≤ n := by
  rw [length_atKey, QueryAlg.trace, List.map_map]
  exact hD.sum_le O

/-! ## Statistics that an attacker cannot steer -/

section
variable [DecidableEq X] {v : X × X → V} {p : ℝ} {n : ℕ} {τ : List ((Bool × X) × X)}

/-- The number of ordered pairs of distinct plaintext-ciphertext pairs in the transcript that agree in `v`. -/
def agreementsIn (v : X × X → V) (τ : List ((Bool × X) × X)) : ℕ := agreements fun e : knownPairs τ => v e

private theorem agreementsIn_eq_sum (v : X × X → V) (τ : List ((Bool × X) × X)) :
    (agreementsIn v τ : ℝ) = ∑ e ∈ knownPairs τ, ∑ e' ∈ knownPairs τ, 𝟙[e ≠ e' ∧ v e = v e'] := by
  rw [agreementsIn, agreements_eq_sum, ← sum_coe_sort (knownPairs τ)]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_coe_sort (knownPairs τ)]
  exact sum_congr rfl fun e' _ => ind_congr (by rw [Ne, Subtype.ext_iff])

/-- A query adds only the agreements of the pair that it reveals, if that pair is new. -/
private theorem agreementsIn_snoc (e : (Bool × X) × X) : (agreementsIn v (τ ++ [e]) : ℝ) ≤
    agreementsIn v τ + 2 * ∑ old ∈ knownPairs τ, 𝟙[pairOf e ∉ knownPairs τ ∧ v (pairOf e) = v old] := by
  rw [agreementsIn_eq_sum, agreementsIn_eq_sum, knownPairs_snoc]
  by_cases new : pairOf e ∈ knownPairs τ
  · simp [new]
  have row : ∑ old ∈ knownPairs τ, 𝟙[pairOf e ≠ old ∧ v (pairOf e) = v old] ≤ ∑ old ∈ knownPairs τ, 𝟙[v (pairOf e) = v old] :=
    sum_le_sum fun _ _ => ind_mono And.right
  have col : ∑ old ∈ knownPairs τ, 𝟙[old ≠ pairOf e ∧ v old = v (pairOf e)] ≤ ∑ old ∈ knownPairs τ, 𝟙[v (pairOf e) = v old] :=
    sum_le_sum fun _ _ => ind_mono fun h => h.2.symm
  simp only [sum_insert new, sum_add_distrib, new, not_false_eq_true, true_and]
  rw [ind_neg fun h => h.1 rfl]
  linarith

variable [Fintype X] [Nonempty X]

/-- For any query in either direction, a uniform answer gives `v` a prescribed value with probability at most `p`. -/
def Unsteerable (v : X × X → V) (p : ℝ) : Prop := ∀ query c, ((unif X).pr fun answer => v (pairOf (query, answer)) = c) ≤ p

/-- While at most half of a permutation is known, its next answer is at most twice as predictable as a uniform one. -/
theorem Unsteerable.pr_new_le (hv : Unsteerable v p) (hτ : Possible (idealPermutation X) τ) (short : τ.length ≤ n)
    (room : 2 * n ≤ Fintype.card X) (query : Bool × X) (c : V) :
    ((given (idealPermutation X) τ).pr fun O => pairOf (query, O query) ∉ knownPairs τ ∧ v (pairOf (query, O query)) = c) ≤
      2 * p := by
  have pos : 0 < Fintype.card X := Fintype.card_pos
  have half : (1 / (Fintype.card X - n : ℕ) : ℝ) ≤ 1 / Fintype.card X * 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 pos)]
    exact_mod_cast (by omega : 1 * Fintype.card X ≤ 1 * 2 * (Fintype.card X - n))
  calc ((given (idealPermutation X) τ).map (· query)).ex
        (fun y => 𝟙[pairOf (query, y) ∉ knownPairs τ ∧ v (pairOf (query, y)) = c])
      ≤ (unif X).ex fun y => 2 * 𝟙[pairOf (query, y) ∉ knownPairs τ ∧ v (pairOf (query, y)) = c] := by
        refine Law.ex_le_ex_of_mass_mul_le fun y => ?_
        rw [← mul_assoc, mul_comm _ 𝟙[_], mul_comm _ 𝟙[_], mass_unif]
        exact ind_mul_le_ind_mul fun h => (pr_given_idealPermutation_le hτ short (by omega) h.1).trans half
    _ ≤ 2 * p := by
        rw [Law.ex_const_mul, ex_ind]
        exact mul_le_mul_of_nonneg_left ((Law.pr_mono _ fun _ => And.right).trans (hv query c)) zero_le_two

/-- On average, one more query adds at most `4np` agreements. -/
theorem Unsteerable.ex_snoc_le (hv : Unsteerable v p) (hτ : Possible (idealPermutation X) τ) (short : τ.length ≤ n)
    (room : 2 * n ≤ Fintype.card X) (query : Bool × X) :
    ((given (idealPermutation X) τ).ex fun O => agreementsIn v (τ ++ [(query, O query)])) ≤ agreementsIn v τ + 4 * n * p := by
  have nonneg : 0 ≤ p := (Law.pr_nonneg _ _).trans (hv query (v (query.2, query.2)))
  have known : ((knownPairs τ).card : ℝ) ≤ n := Nat.cast_le.2 ((card_knownPairs_le τ).trans short)
  have each := sum_le_sum fun old (_ : old ∈ knownPairs τ) => hv.pr_new_le hτ short room query (v old)
  rw [sum_const, nsmul_eq_mul] at each
  have mean := (given (idealPermutation X) τ).ex_mono fun O => agreementsIn_snoc (v := v) (τ := τ) (query, O query)
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sum] at mean
  simp only [ex_ind] at mean
  linarith [mul_le_mul_of_nonneg_right known nonneg]

/-- The same for a whole attack: the mean number of agreements at one user is at most `4np` for each query to that user. -/
theorem Unsteerable.ex_agreementsIn_le [Finite U] (hv : Unsteerable v p) (room : 2 * n ≤ Fintype.card X)
    {D : QueryAlg (U × Bool × X) X Bool} {user : U} (hD : AsksUserAtMost D user n) :
    ((idealCipher U X).ex fun O => agreementsIn v (atKey user (D.trace O))) ≤
      4 * n * p * (idealCipher U X).ex fun O => (atKey user (D.trace O)).length := by
  let excess (τ : List ((U × Bool × X) × X)) : ℝ := agreementsIn v (atKey user τ) - 4 * n * p * (atKey user τ).length
  rw [← sub_nonpos, ← Law.ex_const_mul, ← Law.ex_sub]
  refine (hD.ex_le_potential (φ := excess) (fun _ => excess) (fun _ _ _ _ => le_rfl) ?_).trans
    (by simp [excess, agreementsIn_eq_sum, atKey, knownPairs])
  rintro m τ ⟨u, query⟩ hτ total
  obtain rfl | other := eq_or_ne u user
  · have snoc (y : X) : atKey u (τ ++ [((u, query), y)]) = atKey u τ ++ [(query, y)] := by simp [atKey]
    obtain ⟨possible, marginal⟩ := given_idealCipher hτ u
    have step := hv.ex_snoc_le possible (by rw [length_atKey]; omega) room query
    rw [← marginal, Law.ex_map] at step
    simp only [excess, snoc, Law.ex_sub, List.length_append, List.length_singleton, Law.ex_const, Nat.cast_succ]
    linarith
  · have snoc (y : X) : atKey user (τ ++ [((u, query), y)]) = atKey user τ := by simp [atKey, other]
    simp only [excess, snoc, Law.ex_const, le_refl]

end

/-! ## The two statistics of six rounds -/

variable [Group G] [Group H] [Fintype G] [Fintype H]

/-- The statistic `(x₁, x₆⁻¹ x₀)` of `T₁*`. -/
def frontStatistic (e : (G × H) × G × H) : H × G := (e.1.2, e.2.1⁻¹ * e.1.1)

/-- The statistic `(x₆, x₁⁻¹ x₇)` of `T₆*`. -/
def backStatistic (e : (G × H) × G × H) : G × H := (e.2.1, e.1.2⁻¹ * e.2.2)

private theorem pr_le_of_fst {E : G × H → Prop} (g : G) (h : ∀ y, E y → y.1 = g) : (unif (G × H)).pr E ≤ 1 / halfSize G H := by
  refine (Law.pr_mono _ h).trans ?_
  rw [pr_unif_fst (· = g), pr_unif_eq]
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 halfSize_pos) (Nat.cast_le.2 halfSize_le_left)

private theorem pr_le_of_snd {E : G × H → Prop} (g : H) (h : ∀ y, E y → y.2 = g) : (unif (G × H)).pr E ≤ 1 / halfSize G H := by
  refine (Law.pr_mono _ h).trans ?_
  rw [pr_unif_snd (· = g), pr_unif_eq]
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 halfSize_pos) (Nat.cast_le.2 halfSize_le_right)

/-- A value of the statistic prescribes `x₁` in an inverse query and `x₆` in a forward query. -/
theorem unsteerable_front : Unsteerable (frontStatistic (G := G) (H := H)) (1 / halfSize G H) := by
  rintro ⟨_ | _, x⟩ c
  · exact pr_le_of_snd c.1 (by rintro y rfl; rfl)
  · exact pr_le_of_fst (x.1 * c.2⁻¹) (by rintro y rfl; simp [frontStatistic])

theorem unsteerable_back : Unsteerable (backStatistic (G := G) (H := H)) (1 / halfSize G H) := by
  rintro ⟨_ | _, x⟩ c
  · exact pr_le_of_snd (x.2 * c.2⁻¹) (by rintro y rfl; simp [backStatistic])
  · exact pr_le_of_fst c.1 (by rintro y rfl; rfl)

variable [DecidableEq G] [DecidableEq H]

/-- The number `T₁* + T₆*` of a transcript. -/
def chanceAgreements (τ : List ((Bool × G × H) × G × H)) : ℕ := agreementsIn frontStatistic τ + agreementsIn backStatistic τ

/-- **The mean of `T*` in the ideal world** is at most `8 qmax / N` for each query. -/
theorem ex_chanceAgreements_le [Finite U] {qmax : ℕ} (few : 24 * qmax ≤ halfSize G H)
    {D : QueryAlg (U × Bool × G × H) (G × H) Bool} {user : U} (hD : AsksUserAtMost D user qmax) :
    ((idealCipher U (G × H)).ex fun O => chanceAgreements (atKey user (D.trace O))) ≤
      8 * qmax / halfSize G H * (idealCipher U (G × H)).ex fun O => (atKey user (D.trace O)).length := by
  have room : 2 * qmax ≤ Fintype.card (G × H) := by
    have : halfSize G H ≤ Fintype.card G * Fintype.card H := halfSize_le_left.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
    rw [Fintype.card_prod]
    omega
  simp only [chanceAgreements, Nat.cast_add, Law.ex_add]
  exact (add_le_add (unsteerable_front.ex_agreementsIn_le room hD) (unsteerable_back.ex_agreementsIn_le room hD)).trans_eq
    (by ring)

end LubyRackoffSix
