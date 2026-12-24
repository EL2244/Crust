import NoisyXor.Pads.Splitting.Splits
import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromSplitNodes
import ThreeXors.Pads.Tree.PadsFromSplitNodes

/-! # Pads from arrays that split

This is the one way in which we use the notion of pads: the tree has pads if, at each inner node, some pseudorandom array
always splits. The lemma is `holdsK` of Three XORs. Here we only find the six sets of a node. -/

noncomputable section
namespace NoisyXor.Pads.Splitting
open Finset Pke Pke.GeneralProof Pke.Keys Pke.Keys.Shape Pke.BiasedNoise Pke.BiasedNoise.Node

variable {ω z n : ℕ}

/-- An inner node has six segments that its path has not used. Any `z` columns of one of them lead to a child. -/
theorem exists_innerNode {τ : Shape} {floor : Fin n → τ.Floor} (spare : τ.h = 5)
    (wide : ∀ φ, ω * (10 * (ω * (ω * τ.t)) + #{x | τ.rank (floor x) < τ.rank φ}) ≤ τ.cols φ) {C : Codes}
    (label : Fin n → C.Label) (col : Fin n → τ.Node → ∀ φ, Fin (τ.cols φ)) (node : τ.Node)
    (inner : (system floor label col).depth node < (system floor label col).last) :
    ∃ ν : InnerNode (Fin n) ω τ.t, ν.below = (system floor label col).below node ∧ ∀ D,
      Keys.Node.thin (D ∪ (system floor label col).path node) ν.set ν.col τ.t ≤
        ⨆ (next : τ.Node) (_ : (system floor label col).depth next = (system floor label col).depth node + 1),
          Bl (D ∪ (system floor label col).path next) := by
  classical
  obtain ⟨tier, free, increasing, htier, unused⟩ := exists_unused node inner
  let segment (i : Fin 6) : τ.Floor := (tier, free (Fin.castLE (by omega) i))
  let Y := (system floor label col).below node
  let set (i) : Finset (Fin n) := {x | floor x = segment i}
  let earlier (i) : Finset (Fin n) := {x | τ.rank (floor x) < τ.rank (segment i)}
  have mem_Y {x} : x ∈ Y ↔ (floor x).1 < tier := by
    rw [mem_system_below, Below, Fin.lt_def]
    omega
  have mem_set {i x} : x ∈ set i ↔ floor x = segment i := mem_filter_univ x
  have apart (i) : Disjoint Y (set i) :=
    disjoint_left.2 fun x hx hx' => (mem_Y.1 hx).ne (congrArg Prod.fst (mem_set.1 hx'))
  have Y_earlier (i) : Y ⊆ earlier i := fun x hx => (mem_filter_univ x).2 (rank_lt_of_block_lt (mem_Y.1 hx))
  have set_earlier {i' i : Fin 6} (h : i' < i) : set i' ⊆ earlier i := fun x hx =>
    (mem_filter_univ x).2 (mem_set.1 hx ▸ Nat.add_lt_add_left (increasing (show Fin.castLE _ i' < Fin.castLE _ i from h)) _)
  refine ⟨⟨Y, set, fun i => τ.cols (segment i), fun i x => col x node (segment i),
    fun i => 10 * (ω * (ω * τ.t)) + #(earlier i), apart, fun i i' ne => ?_, fun i => wide (segment i),
    fun i => Nat.add_le_add_left (card_le_card (Y_earlier i)) _, fun {i' i} h => ?_⟩, rfl, fun D => ?_⟩
  · exact disjoint_left.2 fun x hx hx' => ne (Fin.ext (Fin.mk.inj
      (increasing.injective (Prod.ext_iff.1 ((mem_set.1 hx).symm.trans (mem_set.1 hx'))).2)))
  · rw [add_assoc, ← card_union_of_disjoint (apart i')]
    exact Nat.add_le_add_left (card_le_card (union_subset (Y_earlier i) (set_earlier h))) _
  · refine iSup_le fun i => iSup₂_le fun T hT =>
      le_iSup₂_of_le (child node ⟨segment i, T, hT⟩ (unused _) htier) rfl (Bl_antitone fun x => ?_)
    simp only [mem_union, Keys.Node.columns, mem_filter, mem_set, mem_path_child, or_assoc]
    exact id

theorem pads_of_splitting {κ s : ℕ} {ε : ℝ} (fit : ∀ (hω : 0 < ω) (hz : 0 < z), Fit κ hω hz n) (nonneg : 0 ≤ ε)
    (split : ∀ (ν : InnerNode (Fin n) ω z) (S : Fin ω → Finset (Fin n)),
      ∃ (r : ℕ) (F : Fin (r + 1) → V (4 * (ω * (ω * z))) × V (4 * (ω * (ω * z))) → Table (Fin n)),
        Pseudorandom s ε F ∧ ∀ k, Splits ν.below ν.remainders S fun α β => F k (α, β)) :
    PadsI κ ω z n s (2 ^ (ω * z) * ε) := by
  classical
  intro hω hz C label col d hd
  have few : Fintype.card ((system (floor κ hω hz n) label col).Inner d) ≤ 2 ^ (ω * z) :=
    (Fintype.card_subtype_le _).trans (fit hω hz).card_node
  suffices main : HoldsK ((system (floor κ hω hz n) label col).padTree (Fin ω) d 0) (4 * (ω * (ω * z))) s
      (Fintype.card ((system (floor κ hω hz n) label col).Inner d) * ε) from fun D S =>
    let ⟨Ω, finite, nonempty, P, Q, hP, hQ, hidden⟩ := main D S
    ⟨Ω, finite, nonempty, P, Q, hP, hQ,
      Indist.mono hidden le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast few) nonneg)⟩
  refine holdsK (fun node inner D S => ?_) hd
  obtain ⟨ν, below, children⟩ := exists_innerNode (ω := ω) (τ := shape κ hω hz) rfl (fit hω hz).wide label col node inner
  obtain ⟨r, F, pseudorandom, splits⟩ := split ν S
  choose P Q hP hQ rest using splits
  refine ⟨Fin (r + 1), inferInstance, inferInstance, F,
    fun k j α x => P k j α (zeroOn (D ∪ (system (floor κ hω hz n) label col).path node) x),
    fun k j β x => Q k j β (zeroOn (D ∪ (system (floor κ hω hz n) label col).path node) x), pseudorandom,
    fun k j α => Bl.mono (Bl.comp_zeroOn (hP k j α) _) ?_, fun k j β => Bl.mono (Bl.comp_zeroOn (hQ k j β) _) ?_,
    fun k i => children D ?_⟩
  · erw [below]; grind [System.la]
  · erw [below]; grind [System.la]
  · convert Keys.Node.comp_zeroOn_mem_thin (rest k i.1 i.2) (D ∪ (system (floor κ hω hz n) label col).path node) using 1
    · rfl
    · funext x
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply]

end NoisyXor.Pads.Splitting
