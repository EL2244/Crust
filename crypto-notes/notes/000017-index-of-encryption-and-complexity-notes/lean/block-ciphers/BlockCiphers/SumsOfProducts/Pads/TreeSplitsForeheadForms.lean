import BlockCiphers.SumsOfProducts.Pads.SplittingAtAnyCut
import BlockCiphers.SumsOfProducts.Pads.SplittingOverSetSystems
import ThreeXors.Pads.Tree.CompatibleSegments

/-! If the tree's segments (`floor`) have enough columns, then every small enough array of tables in
number-on-the-forehead form splits at each non-leaf node as `f = W + ∑ P_j Q_j`, at any cuts (`Shape.splitsAll`).
The remainder `W` is a sum of tables blind to windows of the next depth. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Shape

open Finset

private theorem card_add_mul_sum_le {X ι : Type} [DecidableEq X] {Y R : Finset X} {G : ι → Finset X} {I : Finset ι}
    {g : ℕ} (hg : 0 < g) (hY : ∀ i, Disjoint Y (G i)) (hG : Pairwise fun i i' => Disjoint (G i) (G i')) (hYR : Y ⊆ R)
    (hGR : ∀ i ∈ I, G i ⊆ R) : #Y + g * ∑ i ∈ I, #(G i) ≤ g * #R :=
  calc _ ≤ g * (#Y + ∑ i ∈ I, #(G i)) := by
        rw [mul_add]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hg) _
    _ = g * #(Y ∪ I.biUnion G) := by
        rw [card_union_of_disjoint (disjoint_biUnion_right _ _ _ |>.2 fun i _ => hY i),
          card_biUnion fun i _ i' _ e => hG e]
    _ ≤ g * #R := Nat.mul_le_mul_left _ (card_le_card (union_subset hYR (biUnion_subset.2 hGR)))

theorem splitsAll {τ : Shape} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] (floor : X → τ.Floor)
    (label : X → C.Label) (col : X → τ.Node → ∀ φ, Fin (τ.cols φ)) {g La a n : ℕ} (hg : 0 < g)
    (hX : Fintype.card X = n) (players : g ^ τ.h ≤ n) (cols : ∀ φ, τ.cols φ ≤ n)
    (wide : ∀ φ, 4 * g ^ ((g + 1) * τ.h + 2) *
      (La + a + g * #{x | τ.rank (floor x) < τ.rank φ} + g + τ.t + 1) ≤ τ.cols φ) :
    (system floor label col).SplitsAll (Node.Index g τ.h) (Fin τ.h → Fin g) La a
      fun s => 4 ^ n * (n * (s + 1) + 3) := by
  intro A B Key _ _ _ f s hAB hf ν hν D S
  set σ := system floor label col
  obtain ⟨b, G, hG, hb, unused⟩ := exists_unused ν hν
  have below {x} : x ∈ σ.below ν ↔ (floor x).1 < b := by
    rw [mem_system_below, Below, Fin.lt_def]
    omega
  let F (i) : Finset X := {x | floor x = (b, G i)}
  have hF {i x} : x ∈ F i ↔ floor x = (b, G i) := mem_filter_univ x
  have hYF (i) : Disjoint (σ.below ν) (F i) :=
    disjoint_left.2 fun x hx hx' => (below.1 hx).ne (congrArg Prod.fst (hF.1 hx'))
  have hFF : Pairwise fun i i' => Disjoint (F i) (F i') := fun i i' ne =>
    disjoint_left.2 fun x hx hx' => ne (hG.injective (Prod.ext_iff.1 ((hF.1 hx).symm.trans (hF.1 hx'))).2)
  have count (i) : #(σ.below ν) + g * ∑ i' ∈ Iio i, #(F i') ≤ g * #{x | τ.rank (floor x) < τ.rank (b, G i)} :=
    card_add_mul_sum_le hg hYF hFF (fun x hx => (mem_filter_univ x).2 (rank_lt_of_block_lt (below.1 hx)))
      fun i' hi x hx => (mem_filter_univ x).2 (hF.1 hx ▸ Nat.add_lt_add_left (hG (mem_Iio.1 hi)) _)
  obtain ⟨P, Q, hP, hQ, cP, cQ, rest⟩ := Node.nodeStatement (t := τ.t) (σ.below ν) F (fun i => τ.cols (b, G i))
    (fun i x => col x ν (b, G i)) f (D ∪ σ.path ν) S hg hYF hFF hAB
    (fun i => (Nat.mul_le_mul_left _ (by have := count i; omega)).trans (wide (b, G i))) hf
  have size : 2 ^ (Fintype.card X + τ.cols (b, G (Fin.last τ.h))) * (g ^ τ.h * (s + 1) + 3) ≤
      4 ^ n * (n * (s + 1) + 3) := by
    rw [hX, show 4 ^ n = 2 ^ (n + n) by rw [← two_mul, pow_mul]; rfl]
    gcongr
    exact cols _
  refine ⟨P, Q, fun j al k => Bl.mono (hP j al k) ?_, fun j be k => Bl.mono (hQ j be k) ?_,
    fun j al => (cP j al).mono size, fun j be => (cQ j be).mono size, fun al be k => SetLike.le_def.1 ?_ (rest al be k)⟩
  · grind [System.la]
  · grind [System.la]
  · refine iSup_le fun i => iSup₂_le fun T hT => le_iSup₂_of_le (child ν ⟨(b, G i), T, hT⟩ (unused i) hb) rfl
      (Bl_antitone fun x => ?_)
    simp only [mem_union, Node.columns, mem_filter, hF, σ, mem_path_child, or_assoc]
    exact id

end Pke.Keys.Shape
