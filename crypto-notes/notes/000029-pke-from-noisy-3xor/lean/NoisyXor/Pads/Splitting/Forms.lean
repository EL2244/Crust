import NoisyXor.Pads.Splitting.Splits
import ThreeXors.Pads.Splitting.SplittingAtTwoScales

/-! # Short sums of products split

These are the identities of Three XORs, applied to the sets of one node. Two sets split products of a few factors, and one
more set reduces many factors to few. Three XORs spends six sets on its two kinds of products. We make do with five, at the
price of a larger `ω`, and so keep one set for the errors. -/

noncomputable section
namespace NoisyXor.Pads.Splitting
open Finset Pke Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators Pke.LocalGenerators.Nd Pke.Halving

variable {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] {ω z g τ : ℕ}

/-- A set has enough columns for the splitting identity, if `N` bounds the sizes `y`, `a` and `b` of the earlier sets. -/
theorem enough_columns {y a b N : ℕ} (hg : 2 ≤ g) (hz : 0 < z) (room : g ^ (8 * g) * (τ + 1) ≤ ω)
    (ha : 10 * (ω * (ω * z)) + y + a ≤ N) (hb : 10 * (ω * (ω * z)) + y + b ≤ N) :
    4 * g ^ ((g + 1) * 1 + 2) * (τ * (a + ω * z) + ω * z + 8 * (ω * (ω * z)) + y + g * b + g + z + 1) ≤ ω * N := by
  have hω : 0 < ω := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by omega)) τ.succ_pos) room
  have z_le : z ≤ ω * z := Nat.le_mul_of_pos_left _ hω
  have u_le : ω * z ≤ ω * (ω * z) := Nat.le_mul_of_pos_left _ hω
  generalize ω * (ω * z) = ℓ at *
  have terms : τ * (a + ω * z) ≤ τ * (g * N) :=
    Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_mul_of_pos_left N (by omega)))
  have rest := Nat.mul_le_mul_left g hb
  rw [show g * (10 * ℓ + y + b) = 10 * (g * ℓ) + g * y + g * b by ring] at rest
  have : g ≤ g * ℓ := Nat.le_mul_of_pos_right _ (by omega)
  have : 2 * ℓ ≤ g * ℓ := Nat.mul_le_mul_right _ hg
  have : 2 * y ≤ g * y := Nat.mul_le_mul_right _ hg
  have factor : 4 * g ^ ((g + 1) * 1 + 2) * g ≤ g ^ (8 * g) :=
    calc _ ≤ g ^ 2 * g ^ ((g + 1) * 1 + 2) * g :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg 2))
      _ ≤ _ := by rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ 4 * g ^ ((g + 1) * 1 + 2) * (τ * (g * N) + g * N) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * g ^ ((g + 1) * 1 + 2) * g * (τ + 1) * N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ factor).trans room)

namespace InnerNode
variable (ν : InnerNode X ω z) (hg : 2 ≤ g) (hz : 0 < z) (room : g ^ (8 * g) * (τ + 1) ≤ ω)
  (few : Fintype.card A * Fintype.card B ≤ 2 ^ (8 * (ω * (ω * z))))
include hg hz room few

/-- The sets `i` and `i'` split sums of products of at most `g` factors. The number of products may be exponential in the
size of an earlier set `i₀`. -/
theorem split_few_factors {i₀ i i' : Fin 6} (first : i₀ < i) (second : i < i') (L : Type) [Fintype L] [Nonempty L]
    (factors : Fintype.card L ≤ g) (S : Keys.Node.Index g 1 → Finset X) :
    ∃ Z : L → (X → F2) → Finset X, IsRule (ν.set i) (ν.set i') Z ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 ^ (τ * (#(ν.set i₀) + ω * z) + ω * z) →
        ∀ φ : A → B → I → L → Table X, (∀ α β ι l, Free (Z l) (φ α β ι l)) →
          Splits ν.below ν.remainders S fun α β => ∑ ι, ∏ l, φ α β ι l := by
  let pair (k : Fin (1 + 1)) : Fin 6 := if k = 0 then i else i'
  have two (k : Fin (1 + 1)) : k = 0 ∨ k = 1 := by revert k; decide
  have earlier (k) : 10 * (ω * (ω * z)) + #ν.below + ∑ k' ∈ Iio k, #(ν.set (pair k')) ≤ ν.before (pair k) := by
    rcases two k with rfl | rfl
    · rw [show Iio (0 : Fin (1 + 1)) = ∅ by decide, sum_empty]
      exact ν.below_le i
    · rw [show Iio (1 : Fin (1 + 1)) = {0} by decide, sum_singleton]
      exact ν.set_le second
  have after (k) : i₀ < pair k := by rcases two k with rfl | rfl; exacts [first, lt_trans first second]
  have distinct : Pairwise fun k k' => Disjoint (ν.set (pair k)) (ν.set (pair k')) := fun k k' ne => by
    rcases two k with rfl | rfl <;> rcases two k' with rfl | rfl
    exacts [(ne rfl).elim, ν.disjoint (ne_of_lt second), ν.disjoint (ne_of_gt second), (ne rfl).elim]
  obtain ⟨Z, rule, splits⟩ := nodeMv (A := A) (B := B) (Pl := L) (La := τ * (#(ν.set i₀) + ω * z) + ω * z) (t := z)
    ν.below (ν.set i) (fun k => ν.set (pair k)) (fun k => ν.columns (pair k)) (fun k => ν.col (pair k)) ∅ S (by omega)
    (fun _ => ν.disjoint_below _) distinct few
    (fun k => (enough_columns hg hz room (ν.set_le (after k)) (earlier k)).trans (ν.wide _))
    (fun d => by rw [Fin.exists_fin_one]; rfl) (by rwa [pow_one])
  refine ⟨Z, rule, fun I _ count φ blind => ?_⟩
  obtain ⟨P, Q, hP, hQ, rest⟩ := splits I count φ blind
  simp only [empty_union, zeroOn, piecewise_empty] at hP hQ rest
  exact ⟨P, Q, hP, hQ, fun α β => thin_le ∅ ν.set ν.col z pair (rest α β)⟩

/-- The sets 1, 2 and 3 split sums of products of many factors. Set 3 reduces the number of factors (`Players`), and the
other two split what results. -/
theorem split_many_factors {Many Few : Type} [Fintype Many] [Fintype Few] [Nonempty Few] {cost terms : ℕ}
    (reduce : Players Many Few cost terms) (factors : Fintype.card Few ≤ g) (cheap : cost ≤ ω) (short : terms ≤ ω * z)
    (many : Fintype.card Many ≤ ω * z) (S : Keys.Node.Index g 1 → Finset X) :
    ∃ D : Many → (X → F2) → Finset X, IsRule (ν.set 1 ∪ ν.set 2) (ν.set 3) D ∧
      ∀ f : A → B → Table X, (∀ α β, IsForm D (τ * (#(ν.set 0) + ω * z)) (f α β)) → Splits ν.below ν.remainders S f := by
  classical
  obtain ⟨H, rule, splits⟩ := ν.split_few_factors hg hz room few (i₀ := 0) (i := 1) (i' := 2) (by decide) (by decide)
    Few factors S
  have hω : 0 < ω := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by omega)) τ.succ_pos) room
  have wide : cost * (#(ν.set 2) + Fintype.card Many + z + 1) ≤ ν.columns 3 := by
    have := ν.set_le (i' := 2) (i := 3) (by decide)
    have := Nat.le_mul_of_pos_left z hω
    have := Nat.le_mul_of_pos_left (ω * z) hω
    exact (Nat.mul_le_mul cheap (by omega)).trans (ν.wide 3)
  have apart {i i' : Fin 6} (ne : i ≠ i') : Disjoint (ν.set i) (ν.set i') := ν.disjoint ne
  -- The parts of set 2 depend on the coordinates `w` in set 1, so the factors are reduced for each `w` separately.
  choose D hD fewer using fun w : ν.set 1 → F2 => reduce X (ν.set 2) (ν.set 3) (ν.columns 3) z (ν.col 3)
    (fun l => H l (BiasedNoise.Node.overwrite (ν.set 1) w 0)) (fun l => rule.subset l _) (rule.disjoint _)
    (apart (by decide)) wide
  refine ⟨_, .glue hD, fun f form => ?_⟩
  choose φ blind eq using form
  choose γ blind' near using fun α β ι (w : ν.set 1 → F2) =>
    fewer w (fun l x => φ α β ι l (BiasedNoise.Node.overwrite (ν.set 1) w x))
      fun l => (blind α β ι l).overwrite (fun w => (hD w).reads l) (apart (by decide)) w
  refine (splits (Fin (2 ^ (τ * (#(ν.set 0) + ω * z))) × Fin (2 ^ terms)) ?_
    (fun α β ι l x => γ α β ι.1 ((ν.set 1).restrict x) ι.2 l x)
    fun α β ι l => rule.free_glue (apart (by decide)) (l := l) (g := fun w => γ α β ι.1 w ι.2 l)
      fun w => blind' α β ι.1 w ι.2 l).congr fun α β => ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (Nat.add_le_add_left short _)
  refine thin_le ∅ ν.set ν.col z (fun _ : Unit => 3) ?_
  convert sum_mem fun ι (_ : ι ∈ univ) => glue_mem_thin (apart (i := 1) (i' := 3) (by decide)) fun w => near α β ι w using 1
  funext x
  rw [eq α β]
  simp only [Fintype.sum_prod_type, Pi.add_apply, Finset.sum_apply, Finset.prod_apply, overwrite_restrict, sum_add_distrib]

end InnerNode
end NoisyXor.Pads.Splitting
