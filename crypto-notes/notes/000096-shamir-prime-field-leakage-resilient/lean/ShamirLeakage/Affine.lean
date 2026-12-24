import ShamirLeakage.Affine.Codes
import ShamirLeakage.Affine.Pieces
import ShamirLeakage.Relations.Count

/-!
# The coefficients are affine (Lemma 15.3)

First almost every party is confined to one piece of its graph (`exists_common_pieces`). The pieces are tied together by
the relations that their values form, so almost every party can then be confined to one line (`Tied.exists_affine`).
-/

namespace ShamirLeakage

open Finset Polynomial

namespace Affine

/-- A constant loss at each party keeps the density of a set at `2 ^ (-O(k))`. -/
theorem density_trans {h g g' M n j d k : ℕ} (dense : h ≤ M ^ k * g) (loss : g ≤ n ^ j * g') (hj : j ≤ (d + 1) * k) :
    h ≤ (M * (n + 1) ^ (d + 1)) ^ k * g' := by
  grw [dense, loss, mul_pow, ← pow_mul, mul_assoc]
  gcongr <;> omega

/-- A large enough constant gain, at a constant fraction of the parties, beats any `2 ^ O(k)`. -/
theorem pow_le_gain {B w : ℕ} (hB : 0 < B) (hw : 0 < w) (k : ℕ) : B ^ k ≤ (B ^ w) ^ (k / w + 1) := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hB (Nat.lt_mul_div_succ k hw).le

/-- The constants of the proof, each chosen after the one before. The pieces have parameter `K` and leave out a set of
density `1 / σ`. The directions that keep to them have density `M ^ (-k)`, and `L` is the bound on the spread. -/
structure Constants (d E σ κ K M L E' : ℕ) : Prop where
  σ_eq : σ = (2 * 2 ^ (d + 1) * 2 ^ E) ^ (1000 * (d + 1))
  κ_eq : κ = 2 * (σ * (2 ^ E) ^ 2) ^ 4
  K_eq : K = 2 ^ 14 * σ * κ ^ 6
  M_eq : M = 2 ^ E * 2 * (K + 1 + 1) ^ (d + 1)
  L_eq : L = K ^ 3 + (M ^ 4 * 2 + 1) ^ (1000 * (d + 1))
  le_E' : M * (4 * K * L + 1) ^ (d + 1) ≤ 2 ^ E'

theorem Constants.affineHolds {d E σ κ K M L E' k : ℕ} (constants : Constants d E σ κ K M L E')
    (large : d * κ ^ 2 ^ d + 4 * L + 8 ≤ k)
    (lists : ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k → ListsGiveFew I k (K ^ 7 * L + 1)) :
    AffineHolds d E E' k := by
  classical
  intro p _ I config Z Q r hZ hr hQ degQ good top likely isTop relation
  have hp := config.lt_prime
  have hs : k / (1000 * (d + 1)) ≤ k / 1000 := Nat.div_le_div_left (by omega) (by omega)
  have two : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  set s := k / (1000 * (d + 1))
  set J := {z ∈ I | Q.eval z ≠ 0}
  have parties : #J ≤ (d + 1) * k := (card_filter_le _ _).trans config.card_le_mul
  have independent : IndependentEntries (direction Z r) J (s + 1) :=
    independent_direction (fun z hz => hZ z (mem_filter.1 hz).1) (by omega)
  have dense := (pr_randomMultiple_iff good).1 likely
  set G : Finset (degreeLT (ZMod p) r) := {g | good (Z * g.val)}
  -- Almost every party keeps to one piece of its graph.
  obtain ⟨G₁, sub₁, T₁, few₁, loss₁, pieces⟩ := exists_common_pieces (K := K) (σ := σ) (G := G)
    (top := fun g z => top z (direction Z r g z)) independent
    (fun z hz => constants.K_eq ▸ nearlyCovered_of_top (isTop z (mem_filter.1 hz).1 (mem_filter.1 hz).2) constants.κ_eq
      (by omega) (forall_mem_image.2 fun g hg => ⟨_, ⟨_, (mem_filter.1 hg).2, rfl⟩, rfl⟩)) <|
    calc _ ≤ 2 ^ k * (2 ^ ((d + 1) * k) * ((2 ^ E) ^ k * #G)) :=
          Nat.mul_le_mul two (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos parties) dense)
      _ = (2 * 2 ^ (d + 1) * 2 ^ E) ^ k * #G := by simp only [mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := constants.σ_eq ▸ Nat.mul_le_mul_right _ (pow_le_gain (by positivity) (by positivity) k)
  have dense₁ : Fintype.card (degreeLT (ZMod p) r) ≤ M ^ k * #G₁ := by
    refine constants.M_eq ▸ density_trans (dense.trans ?_) le_rfl parties
    rw [mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ (loss₁.trans (Nat.mul_le_mul_right _ two))
  -- The values at those parties still form a relation, with the others moved into the modulus.
  choose! Γ piece entry using pieces
  have tied : Tied (direction Z r) (linearRelations I (J \ T₁) (Q * vanishing T₁) k) (J \ T₁) K Γ G₁
      fun g z => if z ∈ J \ T₁ then top z (direction Z r g z) else 0 :=
    ⟨piece, fun z hz g hg => by simpa only [ite_eq_left hz] using entry z hz g hg, fun g hg =>
      ⟨((relation _ (mem_filter.1 (sub₁ hg)).2).mono (dvd_mul_right _ _) le_rfl).congr fun z hz ne =>
        ite_eq_left (by simpa [J, hz] using ne), fun z hz => ite_eq_right hz⟩⟩
  have recover : ListRecoverable (linearRelations I (J \ T₁) (Q * vanishing T₁) k) (J \ T₁) s (K ^ 7 * L) (2 ^ k) :=
    listRecoverable_linearRelations (lists p I config) (by omega) (by omega) (mul_ne_zero hQ (vanishing_ne_zero T₁))
      (natDegree_mul_le.trans (by rw [natDegree_vanishing]; omega)) fun z hz => by simpa [J, and_assoc] using hz
  have gap : (M ^ k) ^ 4 * 2 ^ k < L ^ (s + 1) :=
    calc _ = (M ^ 4 * 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul']
      _ < (M ^ 4 * 2 + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      _ ≤ ((M ^ 4 * 2 + 1) ^ (1000 * (d + 1))) ^ (s + 1) := pow_le_gain (by positivity) (by positivity) k
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.le_add_left _ (K ^ 3)).trans constants.L_eq.ge) _
  -- So almost all of them keep to one line.
  obtain ⟨G₂, sub₂, T₂, few₂, loss₂, lines⟩ := tied.exists_affine (independent.mono sdiff_subset) recover dense₁
    (constants.L_eq ▸ Nat.le_add_right ..) gap (by omega)
  choose! c c' line using lines
  refine ⟨T₁ ∪ T₂, c, c', (card_union_le _ _).trans (by omega), (pr_randomMultiple_iff _).2 <|
    (density_trans dense₁ loss₂ ((card_le_card (sdiff_subset.trans sdiff_subset)).trans parties)).trans <|
      Nat.mul_le_mul (Nat.pow_le_pow_left constants.le_E' k) (card_le_card fun g hg => ?_)⟩
  refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 (sub₁ (sub₂ hg))).2, fun z hz ne out => ?_⟩
  rw [mem_union, not_or] at out
  have kept : z ∈ J \ T₁ := mem_sdiff.2 ⟨mem_filter.2 ⟨hz, ne⟩, out.1⟩
  exact (ite_eq_left kept).symm.trans (line z (mem_sdiff.2 ⟨kept, out.2⟩) g hg)

/-- All the constants are of size `2 ^ (E 2 ^ O(d))`. -/
theorem exists_constants : ∃ σ κ K M L E' : ℕ → ℕ → ℕ, BelowK κ ∧ BelowK K ∧ BelowK L ∧ Moderate E' ∧
    ∀ d E, Constants d E (σ d E) (κ d E) (K d E) (M d E) (L d E) (E' d E) := by
  have name (F : ℕ → ℕ → ℕ) (h : BelowK F) : ∃ F', BelowK F' ∧ ∀ d E, F' d E = F d E := ⟨F, h, fun _ _ => rfl⟩
  obtain ⟨σ, _, hσ⟩ := name (fun d E => (2 * 2 ^ (d + 1) * 2 ^ E) ^ (1000 * (d + 1))) (by size_class)
  obtain ⟨κ, smallκ, hκ⟩ := name (fun d E => 2 * (σ d E * (2 ^ E) ^ 2) ^ 4) (by size_class)
  obtain ⟨K, smallK, hK⟩ := name (fun d E => 2 ^ 14 * σ d E * κ d E ^ 6) (by size_class)
  obtain ⟨M, _, hM⟩ := name (fun d E => 2 ^ E * 2 * (K d E + 1 + 1) ^ (d + 1)) (by size_class)
  obtain ⟨L, smallL, hL⟩ := name (fun d E => K d E ^ 3 + (M d E ^ 4 * 2 + 1) ^ (1000 * (d + 1))) (by size_class)
  obtain ⟨E', moderate, hE'⟩ : BelowK fun d E => M d E * (4 * K d E * L d E + 1) ^ (d + 1) := by size_class
  exact ⟨σ, κ, K, M, L, E', smallκ, smallK, smallL, moderate,
    fun d E => ⟨hσ d E, hκ d E, hK d E, hM d E, hL d E, hE' d E⟩⟩

end Affine

/-- **Lemma 15.3.** Top coefficients that are tied together by relations are affine at almost all parties. -/
theorem coefficients_are_affine : ∃ E', Moderate E' ∧ ForLargeK fun d E k => AffineHolds d E (E' d E) k := by
  obtain ⟨σ, κ, K, M, L, E', _, _, _, moderate, constants⟩ := Affine.exists_constants
  refine ⟨E', moderate, ?_⟩
  for_large_k [ForLargeK.le fun d E => d * κ d E ^ 2 ^ d + 4 * L d E + 8,
    lists_give_few fun d E => K d E ^ 7 * L d E + 1]
  exact fun d E k ⟨large, lists⟩ => (constants d E).affineHolds large lists

end ShamirLeakage
