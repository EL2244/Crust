import ThreeXors.Background.Garbling.NetsFromCircuits
import ThreeXors.Pads.Tree.IndicesOfTwoSplittings
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.Tree.PadsFromSplitNodes
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # Splitting a lookup matrix at a node

At every inner node, tables read from a lookup matrix split into products at prescribed cuts, plus leftovers that are
blind to the paths of the children (`lookups_split_at_node`). As in the proof of Proposition 18.25, this uses six
segments that the node has not used. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Halving
open Finset Pke.Keys Pke.Keys.Shape Pke.BiasedNoise.Node Pke.LocalGenerators

/-- The two highest segments have enough columns for the referee's part. Its exponent is about `τ` times the size `G` of
a lower segment, so a further factor `W > τ` in the number of columns suffices. -/
theorem room {G R R' b La e τ u0 a g t W : ℕ} (hG : G ≤ R) (hR : R' ≤ R) (c4 : b + 1 ≤ u0) (c5 : La + e ≤ u0)
    (c3 : τ + 1 ≤ W) :
    (G + b + 1) * τ + La + e + a + R' + g + t + 1 ≤ W * (u0 + a + R + g + t + 1) := by
  have h1 : (G + b + 1) * τ ≤ (u0 + a + R + g + t + 1) * τ := Nat.mul_le_mul_right _ (by omega)
  calc _ ≤ (τ + 1) * (u0 + a + R + g + t + 1) := by
        rw [add_mul τ, mul_comm τ]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ c3

/-- Read the lookup matrix as an array of tables, in which the coordinates in a moving window `Z x` give the address,
and the others, with `addr al be`, give the row. For a suitable `Z` this array splits at the inner node `ν₀`. The bound
on the circuits for the factors is the trivial one, that of a table of all their values. -/
theorem lookups_split_at_node (NS : Halving.SplitsAtAnyCut) (GS : Halving.LookupsHaveTwoPartForm) {L Pl : Type}
    [Fintype L] [Nonempty L] [Fintype Pl] [Nonempty Pl] {τ : Shape} {C : Codes} {n : ℕ} (floor : Fin n → τ.Floor)
    (label : Fin n → C.Label) (col : Fin n → τ.Node → ∀ φ, Fin (τ.cols φ)) {g u0 a cost terms t' K b La ν e lam Bq : ℕ}
    (h6 : 6 ≤ τ.h) (pl : Players L Pl cost terms) (hg : 2 ≤ g) (hu : Fintype.card Pl ≤ g ^ 2)
    (wide : ∀ φ, 4 * g ^ ((g + 1) * τ.h + 2) *
      (u0 + a + g * #{x | τ.rank (floor x) < τ.rank φ} + g + τ.t + 1) ≤ τ.cols φ)
    (c1 : Bq + e + terms ≤ u0) (l3 : Fintype.card L ≤ u0) (c2 : cost ≤ g ^ g) (c3 : t' + 1 ≤ g ^ g)
    (c4 : b + 1 ≤ u0) (c5 : La + e ≤ u0) (hν : ν ≤ 2 ^ e) (un : u0 ≤ n)
    (sc : ∀ f, b + 1 ≤ f → f ≤ 2 * n → Halving.TwoPartDecomposition K f L (f * t') Bq)
    {A B : Type} [Fintype A] [Fintype B] (hAB : Fintype.card A * Fintype.card B ≤ 2 ^ a) (addr : A → B → V n)
    (ptr : V lam → Fin ν → V n → Fin K → V b) (lab : V lam → Fin ν → V n → V La) (Φ : V La → V K → F2)
    (Sd : V lam → Fin ν → V n × V n → V b → F2)
    (ν₀ : τ.Node) (hν₀ : (system floor label col).depth ν₀ < (system floor label col).last) (D : Finset (Fin n))
    (S : Keys.Node.Index g τ.h → Finset (Fin n)) :
    ∃ (Z : V n → Finset (Fin n)) (P : _) (Q : _), (system floor label col).IsSplit
      (fun al be k x => ∑ i, Φ (lab k i (zeroOn (Z x)ᶜ x))
        fun c => Sd k i (addr al be, zeroOn (Z x) x) (ptr k i (zeroOn (Z x)ᶜ x) c))
      (Fintype.card (V lam) * (len (V lam) + 2 * len (Table (Fin n)))) ν₀ D S P Q := by
  classical
  set σ := system floor label col
  -- Six segments F i of the node's tier that it has not used.
  obtain ⟨b₀, G₀, hG₀, hb, unused₀⟩ := exists_unused ν₀ hν₀
  let G (i : Fin 6) := G₀ (Fin.castLE (by omega) i)
  have hG : StrictMono G := fun i j h => hG₀ h
  have unused (i) : (b₀, G i) ∉ ν₀.1.map Sigma.fst := unused₀ _
  have below {x} : x ∈ σ.below ν₀ ↔ (floor x).1 < b₀ := by
    rw [mem_system_below, Below, Fin.lt_def]
    omega
  let F (i) : Finset (Fin n) := {x | floor x = (b₀, G i)}
  have hF {i x} : x ∈ F i ↔ floor x = (b₀, G i) := mem_filter_univ x
  have hYF (i) : Disjoint (σ.below ν₀) (F i) :=
    disjoint_left.2 fun x hx hx' => (below.1 hx).ne (congrArg Prod.fst (hF.1 hx'))
  have hFF : Pairwise fun i i' => Disjoint (F i) (F i') := fun i i' ne =>
    disjoint_left.2 fun x hx hx' => ne (hG.injective (Prod.ext_iff.1 ((hF.1 hx).symm.trans (hF.1 hx'))).2)
  have g0 : 0 < g := by omega
  -- The lower tiers and the earlier of these segments all have smaller rank than F i.
  have count (i) : #(σ.below ν₀) + g * ∑ i' ∈ Iio i, #(F i') ≤ g * #{x | τ.rank (floor x) < τ.rank (b₀, G i)} :=
    Keys.Fix.card_add_mul_sum_le g0 hYF hFF (fun x hx => (mem_filter_univ x).2 (rank_lt_of_block_lt (below.1 hx)))
      fun i' hi x hx => (mem_filter_univ x).2 (hF.1 hx ▸ Nat.add_lt_add_left (hG (mem_Iio.1 hi)) _)
  have one {i j : Fin 6} (h : j < i) : #(F j) ≤ g * #{x | τ.rank (floor x) < τ.rank (b₀, G i)} := by
    have a1 : #(F j) ≤ ∑ i' ∈ Iio i, #(F i') :=
      single_le_sum (f := fun i' => #(F i')) (fun _ _ => Nat.zero_le _) (mem_Iio.2 h)
    have a2 : ∑ i' ∈ Iio i, #(F i') ≤ g * ∑ i' ∈ Iio i, #(F i') := Nat.le_mul_of_pos_left _ g0
    have := count i
    omega
  have pw {i j : ℕ} (h : i ≤ j) : g ^ i ≤ g ^ j := Nat.pow_le_pow_right g0 h
  have hh : (g + 1) * 6 ≤ (g + 1) * τ.h := Nat.mul_le_mul_left _ h6
  have cF : #(F 3) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  -- So each segment has enough columns, and we get the rules Dl and Z at the two scales.
  obtain ⟨Dl, Z, rD, rZ, fac⟩ := NS (Fin n) (V lam) A B L Pl g (Bq + e)
    ((#(F 3) + b + 1) * t' + La + e) a τ.t cost terms (σ.below ν₀) F (fun i => τ.cols (b₀, G i))
    (fun i x => col x ν₀ (b₀, G i)) (D ∪ σ.path ν₀) (fun j => S (combineIndices h6 j)) pl hg hu hYF hFF hAB
    (fun i _ => le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (pw (by omega))) (by have := count i; omega))
       (wide (b₀, G i)))
    (le_trans (Nat.mul_le_mul (c2.trans ((pw (by omega)).trans (Nat.le_mul_of_pos_left _ four_pos)))
      (by have := one (show (2 : Fin 6) < 3 by decide); omega)) (wide (b₀, G 3)))
    (fun i hi => by
      refine le_trans ?_ (wide (b₀, G i))
      have a1 := room (a := a) (g := g) (t := τ.t) (one (show (3 : Fin 6) < i from lt_of_lt_of_le (by decide) hi))
        (count i) c4 c5 c3
      have a2 : g ^ ((g + 1) * 1 + 2) * g ^ g ≤ g ^ ((g + 1) * τ.h + 2) := by rw [← pow_add]; exact pw (by omega)
      calc _ ≤ 4 * g ^ ((g + 1) * 1 + 2) * (g ^ g * _) := Nat.mul_le_mul_left _ (le_trans (le_of_eq (by omega)) a1)
        _ = 4 * (g ^ ((g + 1) * 1 + 2) * g ^ g) * _ := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a2))
  -- For these rules the tables read from the matrix are two-part forms, so they split.
  have dj {i j : Fin 6} (h : i ≠ j) : Disjoint (F i) (F j) := hFF h
  obtain ⟨P, Q, hP, hQ, rest⟩ := fac (fun al be k x => ∑ i, Φ (lab k i (zeroOn (Z 1 x)ᶜ x))
      fun c => Sd k i (addr al be, zeroOn (Z 1 x) x) (ptr k i (zeroOn (Z 1 x)ᶜ x) c)) fun al be k =>
    GS n K b La ν e _ Bq L _ _ _ _ Dl Z (ptr k) (lab k) Φ (fun i row => Sd k i (addr al be, row)) rD rZ
      (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dj (by decide), dj (by decide)⟩, dj (by decide)⟩)
      (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dj (by decide), dj (by decide)⟩, dj (by decide)⟩)
      (dj (by decide)) (dj (by decide)) (dj (by decide)) hν (sc _ (by omega) (by omega))
  -- Move the products to the node's index set, with zero at the other indices.
  have inj := combineIndices_injective (g := g) h6
  refine ⟨Z 1, Function.extend (combineIndices h6) P 0, Function.extend (combineIndices h6) Q 0,
    fun j al k => ?_, fun j be k => ?_, fun j al => HasCirc.table _, fun j be => HasCirc.table _, fun al be k => ?_⟩
  · by_cases hj : ∃ j₀, combineIndices h6 j₀ = j
    · obtain ⟨j₀, rfl⟩ := hj
      rw [inj.extend_apply]
      refine Bl.mono (hP j₀ al k) ?_
      grind [System.la]
    · rw [Function.extend_apply' _ _ _ hj]
      exact zero_mem _
  · by_cases hj : ∃ j₀, combineIndices h6 j₀ = j
    · obtain ⟨j₀, rfl⟩ := hj
      rw [inj.extend_apply]
      refine Bl.mono (hQ j₀ be k) ?_
      grind [System.la]
    · rw [Function.extend_apply' _ _ _ hj]
      exact zero_mem _
  · have sum : ∑ j, P j al k * Q j be k =
        ∑ j, Function.extend (combineIndices h6) P 0 j al k * Function.extend (combineIndices h6) Q 0 j be k :=
      Fintype.sum_of_injective (combineIndices h6) inj _ _
        (fun j hj => by rw [Function.extend_apply' _ _ _ hj]; exact zero_mul _)
        fun j => by rw [inj.extend_apply, inj.extend_apply]
    rw [← sum]
    -- The columns that a leftover is blind to are a step, and so lie on the path of a child.
    refine SetLike.le_def.1 ?_ (rest al be k)
    refine iSup_le fun i => iSup₂_le fun T hT => le_iSup₂_of_le (child ν₀ ⟨(b₀, G i), T, hT⟩ (unused i) hb) rfl
      (Bl_antitone fun x => ?_)
    simp only [mem_union, Keys.Node.columns, mem_filter, hF, σ, mem_path_child, or_assoc]
    exact id

end Pke.Halving
