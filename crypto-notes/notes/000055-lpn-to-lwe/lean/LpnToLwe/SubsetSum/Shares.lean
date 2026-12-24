import LpnToLwe.Errors.Rows
import LpnToLwe.Relation.Definition
import Shared.Cryptography.Noise.UniformMatrices
import Shared.LinearAlgebra.Subspaces

/-!
# From a relation to a shared instance

Lemma 18.6. Each column of the relation becomes a share. The matrix may stop looking random to someone who knows one of
these columns, or knows that the relation holds. So we show only hidden random sums of its rows. Two independent sets
of such sums are pseudorandom together, and so one set is pseudorandom given any short piece of information.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset Matrix Function

variable {X Z Θ K ι ι' κ : Type} [AddCommGroup X] [AddCommGroup Z] [Fintype ι] [Fintype ι'] {S J : ℕ} {ε δ : ℝ}

/-- If conditioning on an event of probability `p` leaves the advantage below `δ / p`, then a leak with few values does
little harm. -/
theorem AffIndist.leak [Fintype K] {ρ : Law Θ} {μ : Θ → Law X} {ν : Law X} (hδ : 0 ≤ δ)
    (h : ∀ E, 0 < ρ.pr E → (ρ.cond E).bind μ ≋[S, δ / ρ.pr E] ν) (leak : Θ → K) (shown : K → Z) :
    (ρ.bind fun θ => (μ θ).map (shown (leak θ), ·)) ≋[S, Fintype.card K * δ]
      (ρ.map fun θ => shown (leak θ)).prod ν := by
  have given (k : K) : ((ρ.cond (leak · = k)).bind μ).map (shown k, ·)
      ≋[S, if 0 < ρ.pr (leak · = k) then δ / ρ.pr (leak · = k) else 1] ν.map (shown k, ·) := by
    split_ifs with possible
    exacts [(h _ possible).map _, (close_one _ _).affIndist]
  refine ((AffIndist.bind_ex (ρ.map leak) given).congr (μ' := ρ.bind fun θ => (μ θ).map (shown (leak θ), ·))
    (Law.ext' fun φ => ρ.ex_ex_cond leak fun k θ => (μ θ).ex fun x => φ (shown k, x)) rfl).le ?_
  rw [Law.ex_eq_sum_mass]
  refine (sum_le_sum (g := fun _ => δ) fun k _ => ?_).trans (by simp)
  rw [Law.mass_map]
  split_ifs with possible
  exacts [(mul_div_cancel₀ _ possible.ne').le, by linarith]

/-! ## Hidden sums of rows -/

/-- The sum of the rows of `Y` that `a` selects. -/
def sumOfRows (Y : ι' → X) (a : ι' → F2) : X := ∑ r, ((a r).val : ℤ) • Y r

/-- Selections that are independent modulo 2 are independent modulo every power of two. -/
theorem sumOfRows_surjective (torsion : ∀ x : X, (2 : ℤ) ^ J • x = 0) {A : Matrix ι ι' F2}
    (independent : ∀ s, Aᵀ *ᵥ s = 0 → s = 0) : Surjective fun (Y : ι' → X) i => sumOfRows Y (A i) := by
  classical
  have solve (k : ι) : ∃ B : ι' → ℤ, ∀ i, 2 ∣ (if i = k then 1 else 0) - ∑ r, ((A i r).val : ℤ) * B r := by
    obtain ⟨x, hx⟩ : ∃ x, A *ᵥ x = Pi.single k 1 := by
      rw [Matrix.exists_mulVec_eq_iff]
      exact fun s hs => by simp [independent s (by rwa [mulVec_transpose])]
    refine ⟨fun r => (x r).val, fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_⟩
    simpa [mulVec, dotProduct, Pi.single_apply, sub_eq_zero] using (congrFun hx i).symm
  choose B N inverse using solve
  have step (Z : ι → X) (i) : sumOfRows (fun r => ∑ k, B k r • Z k) (A i) + (2 : ℤ) • ∑ k, N k i • Z k = Z i := by
    simp only [sumOfRows, smul_sum, smul_smul, ← inverse, sub_smul, sum_sub_distrib, sum_smul]
    rw [sum_comm, add_sub_cancel]
    simp
  -- So `B` is a right inverse up to the map `2 N`, which is nilpotent.
  let error : Module.End ℤ (ι → X) := .pi fun i => ∑ k, N k i • LinearMap.proj k
  have nilpotent : IsNilpotent ((2 : ℤ) • error) :=
    ⟨J, (smul_pow _ _ _).trans (LinearMap.ext fun _ => funext fun _ => torsion _)⟩
  refine ((Module.End.isUnit_iff _).1 nilpotent.isUnit_one_sub).2.forall.2 fun Z => ?_
  exact ⟨_, funext fun i => (eq_sub_of_add_eq (step Z i)).trans (by simp [error, two_smul])⟩

/-- Random sums of pseudorandom rows are pseudorandom, if there are well fewer sums than rows. -/
theorem AffIndist.sumsOfRows [Finite X] (torsion : ∀ x : X, (2 : ℤ) ^ J • x = 0) {μ : Law (ι' → X)}
    (h : μ ≋[S, ε] unif _) (ι : Type) [Fintype ι] :
    (μ.bind fun Y => (law (sumOfRows Y)).iid ι) ≋[S, ε + 2 ^ Fintype.card ι / 2 ^ Fintype.card ι'] unif _ := by
  have close := (Close.of_bad (unif (Matrix ι ι' F2)) (bad := fun A => ¬∀ s, Aᵀ *ᵥ s = 0 → s = 0) fun A hA =>
    Noise.law_additive (fun _ _ => by ext; simp only [sumOfRows, Pi.add_apply, smul_add, sum_add_distrib])
      (sumOfRows_surjective torsion (not_not.1 hA))).mono Noise.pr_dependent_rows
  rw [Law.bind_const, ZMod.card, Nat.cast_ofNat] at close
  have sums := h.reduce (unif (Matrix ι ι' F2)) (fun A Y i => sumOfRows Y (A i)) fun A => by unfold sumOfRows; fun_prop
  exact (sums.congr (Law.bind_congr μ fun Y => law_pi_eq_pi fun _ : ι => sumOfRows Y) (Law.bind_comm _ _ _)).trans
    close.affIndist

variable {Q : ℕ} [NeZero Q] [Fintype κ]

variable (ι) in
/-- A system whose equations are independent random sums of the equations of `Y`. -/
def hiddenSums (Y : Matrix ι' κ (ZMod Q) × (ι' → ZMod Q)) : Law (Matrix ι κ (ZMod Q) × (ι → ZMod Q)) :=
  ((law (sumOfRows (rows Y))).iid ι).map rows.symm

/-- It keeps all solutions of `Y`. -/
theorem hiddenSums_solves {Y : Matrix ι' κ (ZMod Q) × (ι' → ZMod Q)} {x : κ → ZMod Q} (solved : Y.1 *ᵥ x = Y.2) :
    ∀ H ∈ (hiddenSums ι Y).support, H.1 *ᵥ x = H.2 := fun H hH => by
  obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 hH
  ext k
  obtain ⟨a, ha⟩ := mem_support_law.1 (Law.mem_support_pi.1 hr k)
  show (r k).1 ⬝ᵥ _ = (r k).2
  simp only [← ha, sumOfRows, Prod.fst_sum, Prod.snd_sum, sum_dotProduct, Prod.smul_fst, smul_dotProduct]
  exact sum_congr rfl fun s _ => congrArg (((a s).val : ℤ) • ·) (congrFun solved s)

/-- If `Y` is pseudorandom, then the sums are pseudorandom given a likely event `R` and any further event `E`. -/
theorem AffIndist.hiddenSums_cond {μ : Law (Matrix ι' κ (ZMod (2 ^ J)) × (ι' → ZMod (2 ^ J)))}
    (hard : μ ≋[2 * S + 1, ε] unif _) (hδ : 0 ≤ δ)
    (small : 48 * (ε + 2 ^ (2 * Fintype.card ι) / 2 ^ Fintype.card ι') ≤ δ ^ 2) {R} (often : 1 / 2 ≤ μ.pr R) (E)
    (hE : 0 < (μ.cond R).pr E) : ((μ.cond R).cond E).bind (hiddenSums ι) ≋[S, δ / 2 / (μ.cond R).pr E] unif _ := by
  have possible : 0 < μ.pr R := by linarith
  have both := μ.pr_mul_pr_cond R E ▸ mul_pos possible hE
  rw [Law.cond_cond both]
  refine (AffIndist.cond_half (ρ := μ) (ν := fun Y => law (sumOfRows (rows Y)))
    ((hard.map_equiv rows).sumsOfRows (J := J) (fun x => ?_) (ι ⊕ ι)) both (by positivity) ?_).map_equiv rows.symm
  · rw [← Int.cast_smul_eq_zsmul (ZMod (2 ^ J)), show ((2 ^ J : ℤ) : ZMod (2 ^ J)) = 0 by
      exact_mod_cast ZMod.natCast_self (2 ^ J), zero_smul]
  · rw [← Law.pr_mul_pr_cond, Fintype.card_sum, ← two_mul]
    calc _ ≤ (δ / 2) ^ 2 * (1 / 4) / 1 := by linarith
      _ ≤ (δ / 2) ^ 2 * μ.pr R / (μ.cond R).pr E := by
        gcongr
        exacts [by linarith, Law.pr_le_one _ _]
      _ = _ := by field_simp

/-! ## The shares -/

open Classical in
/-- The secret of a share selects one column, or none. -/
def oneColumn (c : Option κ) (c' : κ) : ZMod Q := if c = some c' then 1 else 0

omit [NeZero Q] in
theorem weight_oneColumn (c : Option κ) : weight (oneColumn (Q := Q) c) ≤ 1 := by
  classical
  calc _ ≤ ∑ c', if c = some c' then (1 : ℕ∞) else 0 := sum_le_sum fun c' _ => by
        by_cases h : c = some c' <;> simp only [oneColumn, h, ite_true, ite_false, le_rfl]
        split_ifs <;> simp
    _ ≤ 1 := by cases c <;> simp

omit [NeZero Q] [Fintype ι'] in
/-- A sum of at most `W` columns can be written with exactly `W` summands, each a column or nothing. -/
theorem IsSumOfColumns.exists_summands {W : ℕ} {Y : Matrix ι' κ (ZMod Q) × (ι' → ZMod Q)} (h : IsSumOfColumns W Y) :
    ∃ pick : Fin W → Option κ, Y.1 *ᵥ ∑ i, oneColumn (pick i) = Y.2 := by
  classical
  refine (mem_nsmul_insert_zero_range.1 h).imp fun pick total => ?_
  rw [← total, mulVec_sum]
  exact sum_congr rfl fun i _ => funext fun r => by cases pick i <;> simp [mulVec, dotProduct, oneColumn]

omit [NeZero Q] [Fintype ι] [Fintype κ] in
/-- What the attacker sees of a set of at most one share. -/
theorem exists_shown {W : ℕ} (pick : Fin W → Option κ) {F : Finset (Fin W)} (hF : #F ≤ 1) :
    ∃ c, ∑ i ∈ F, (oneColumn (Q := Q) (pick i), (0 : ι → ZMod Q)) = (oneColumn c, 0) := by
  rcases F.eq_empty_or_nonempty with rfl | nonempty
  · exact ⟨none, by ext <;> simp [oneColumn]⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hF nonempty.card_pos)
    exact ⟨_, sum_singleton _ _⟩

/-- **Lemma 18.6.** A relation among `W` columns gives an instance with `W` shares of weight 1 and no errors. -/
theorem HasRelation.hasInstance {L W : ℕ} (h : HasRelation (2 ^ J) ι' (2 * S + 1) ε L W (1 / 2)) (hL : 1 ≤ L)
    (hδ : 0 ≤ δ) (small : 48 * (ε + 2 ^ (2 * Fintype.card ι) / 2 ^ Fintype.card ι') ≤ δ ^ 2) :
    HasInstance (2 ^ J) ι S δ W 1 L 0 1 := by
  obtain ⟨κ, _, μ, length, hard, often⟩ := h
  replace often : 1 / 2 ≤ μ.pr (IsSumOfColumns W) := by linarith
  have summands (Y) : ∃ pick : Fin W → Option κ,
      Y ∈ (μ.cond (IsSumOfColumns W)).support → Y.1 *ᵥ ∑ i, oneColumn (pick i) = Y.2 := by
    by_cases hY : Y ∈ (μ.cond (IsSumOfColumns W)).support
    · exact ((Law.mem_support_cond (by linarith)).1 hY).2.exists_summands.imp fun _ h _ => h
    · exact ⟨fun _ => none, fun h => (hY h).elim⟩
  choose pick solves using summands
  refine ⟨⟨κ, Fin W, (μ.cond (IsSumOfColumns W)).bind fun Y => (hiddenSums ι Y).map fun H =>
    (H.1, fun i => (oneColumn (pick Y i), 0))⟩, (Fintype.card_fin W).le, length, fun F hF => ?secure,
    fun F _ => ?noise, fun F hF p hp => ?weight⟩
  case secure =>
    choose leak shown using fun Y => exists_shown (Q := 2 ^ J) (ι := ι) (pick Y) hF
    refine ((AffIndist.leak (by positivity) (hard.hiddenSums_cond hδ small often) leak
      fun c => (oneColumn (Q := 2 ^ J) c, (0 : ι → ZMod (2 ^ J)))).congr ?_ ?_).le ?_
    · exact Law.bind_congr_support _ fun Y hY => Law.map_congr_support (hiddenSums ι Y) fun H hH => by
        simp only [shown, add_zero, ← mulVec_sum, hiddenSums_solves (solves Y hY) H hH]
    · simp only [Law.bind_map, Law.map_map, shown, Law.map_const, Law.bind_pure_comp]
    · have : (Fintype.card (Option κ) : ℝ) ≤ 2 * L := by rw [Fintype.card_option]; norm_cast; omega
      linarith [mul_le_mul_of_nonneg_right this hδ]
  case noise => simpa [SharedInstance.error, zero_law] using NoiseLevel.zero
  case weight =>
    obtain ⟨Y, -, hp⟩ := Law.mem_support_bind.1 hp
    obtain ⟨H, -, rfl⟩ := Law.mem_support_map.1 hp
    obtain ⟨c, shown⟩ := exists_shown (Q := 2 ^ J) (ι := ι) (pick Y) hF
    rw [← Prod.fst_sum, shown]
    exact weight_oneColumn c

end LpnToLwe
