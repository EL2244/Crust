import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromSplitNodes
import ThreeXors.Pads.Splitting.SplittingAtTwoScales
import ThreeXors.Pads.Tree.PadsFromSplitNodes

/-! # Pads from two-part forms

This is Proposition 18.25. At each inner node, a pseudorandom array of two-part forms is split on six segments that the
node has not used: four for the products of many factors, and two higher ones for the products of two. Each leftover is
blind to the path of a child, so Lemma 18.12 gives pads. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.Keys.Shape Pke.BiasedNoise Pke.BiasedNoise.Node Pke.Halving

/-- Proposition 18.25 for any tree with at most 2^(ω z) nodes in which a node leaves five segments of each tier unused
and every segment has enough columns. The number t' is the paper's τ. -/
theorem pads_of_forms_on_any_tree {ω z n t' Λ s : ℕ} {ε : ℝ} {L : Type} [Fintype L] {τ : Shape}
    {floor : Fin n → τ.Floor} (hω : 0 < ω) (hz : 0 < z) (ht : τ.t = z) (h5 : τ.h = 5)
    (nodes : Fintype.card τ.Node ≤ 2 ^ (ω * z))
    (wide : ∀ φ, ω * (10 * (ω * (ω * z)) + #{x | τ.rank (floor x) < τ.rank φ}) ≤ τ.cols φ) (r₅ : 0 < Fintype.card L)
    (r₆ : 2 ^ (256 * ((Fintype.card L).log2 + 2) ^ 3) * (t' + 1) ≤ ω) (r₇ : Λ + 256 * (Fintype.card L + 1) ^ 3 ≤ ω * z)
    (H : ∀ (G : Fin 4 → Finset (Fin n)) (D : L → V n → Finset (Fin n)) (Z : Fin 2 → V n → Finset (Fin n)),
      (Pairwise fun a b => Disjoint (G a) (G b)) → IsRule (G 0) (G 1) D → IsRule (G 2) (G 3) Z →
      ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω)
        (F : Ω → V (4 * (ω * (ω * z))) × V (4 * (ω * (ω * z))) → Table (Fin n)),
        Pseudorandom s ε F ∧ ∀ k i, LocalGenerators.TwoForm D Z Λ (t' * (#(G 1) + ω * z)) (F k i))
    {C : Codes} (label : Fin n → C.Label) (col : Fin n → τ.Node → ∀ φ, Fin (τ.cols φ)) (d : ℕ)
    (hd : d ≤ (system floor label col).last) :
    HoldsK ((system floor label col).padTree (Fin ω) d 0) (4 * (ω * (ω * z))) s (2 ^ (ω * z) * ε) := by
  classical
  have ε0 : 0 ≤ ε := by
    obtain ⟨Ω, _, _, F, hF, -⟩ := H (fun _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ _ => disjoint_empty_left _)
      ⟨fun _ _ _ _ => rfl, fun _ _ => empty_subset _, fun _ _ _ _ => disjoint_empty_left _⟩
      ⟨fun _ _ _ _ => rfl, fun _ _ => empty_subset _, fun _ _ _ _ => disjoint_empty_left _⟩
    exact hF.nonneg
  -- Reduce the factors to those indexed by Pl, and choose g with g² ≥ #Pl.
  obtain ⟨Pl, _, _, cP, pl⟩ := players L ((Fintype.card L).log2 + 1) Nat.lt_log2_self
    ((Nat.log2_lt r₅.ne').2 Nat.lt_two_pow_self)
  obtain ⟨g, hg, enough_copies, few_columns, few_products⟩ :=
    exists_number_of_copies (P := ((Fintype.card L).log2 + 2) ^ 3) (Nat.pow_pos (by omega))
  have cube : Fintype.card L + 1 ≤ (Fintype.card L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  change Players L Pl (2 ^ (256 * ((Fintype.card L).log2 + 2) ^ 3)) _ at pl
  generalize 2 ^ (256 * ((Fintype.card L).log2 + 2) ^ 3) = cost at *
  generalize (Fintype.card L + 1) ^ 3 = terms at *
  have cω : cost ≤ ω := (Nat.le_mul_of_pos_right _ t'.succ_pos).trans r₆
  have zu : z ≤ ω * z := Nat.le_mul_of_pos_left _ hω
  have ul : ω * z ≤ ω * (ω * z) := Nat.le_mul_of_pos_left _ hω
  -- The products of the two parts number at most ω together.
  obtain ⟨emb⟩ : Nonempty (Keys.Node.Index g 2 ⊕ Keys.Node.Index g 1 ↪ Fin ω) :=
      Function.Embedding.nonempty_of_card_le (by
    have a := Keys.Node.card_index_le g 2
    have b := Keys.Node.card_index_le g 1
    rw [Fintype.card_sum, Fintype.card_fin]; omega)
  -- By Lemma 18.12 it suffices to split a pseudorandom array at each of the at most 2^(ω z) inner nodes.
  have inner : Fintype.card ((system floor label col).Inner d) ≤ 2 ^ (ω * z) := (Fintype.card_subtype_le _).trans nodes
  set σ := system floor label col
  suffices main : HoldsK (σ.padTree (Fin ω) d 0) (4 * (ω * (ω * z))) s (Fintype.card (σ.Inner d) * ε) from fun D S =>
    let ⟨Ω, i, j, P, Q, a, b, c⟩ := main D S
    ⟨Ω, i, j, P, Q, a, b, Indist.mono c le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast inner) ε0)⟩
  refine holdsK (fun ν₀ hν₀ D S => ?_) hd
  -- Fix a node ν₀. It has not used the six segments F 0, …, F 5 of its tier b₀ (Lemma 18.15(a)).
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
  -- Each of them has many more columns than there are coordinates in the earlier ones and below ν₀.
  have sub {i i' : Fin 6} (h : i' < i) : F i' ⊆ ({x | τ.rank (floor x) < τ.rank (b₀, G i)} : Finset _) :=
    fun x hx => (mem_filter_univ x).2 (hF.1 hx ▸ Nat.add_lt_add_left (hG h) _)
  have count (i) : #(σ.below ν₀) + g * ∑ i' ∈ Iio i, #(F i') ≤ g * #{x | τ.rank (floor x) < τ.rank (b₀, G i)} :=
    Keys.Fix.card_add_mul_sum_le g0 hYF hFF (fun x hx => (mem_filter_univ x).2 (rank_lt_of_block_lt (below.1 hx)))
      fun i' hi => sub (mem_Iio.1 hi)
  have gl : g ≤ g * (ω * (ω * z)) := Nat.le_mul_of_pos_right _ (by omega)
  have gl' : 2 * (ω * (ω * z)) ≤ g * (ω * (ω * z)) := Nat.mul_le_mul_right _ hg
  have base (i) : ω * z + 8 * (ω * (ω * z)) + #(σ.below ν₀) + g * ∑ i' ∈ Iio i, #(F i') + g + τ.t + 1 ≤
      g * (10 * (ω * (ω * z)) + #{x | τ.rank (floor x) < τ.rank (b₀, G i)}) := by
    have := count i
    rw [mul_add g, mul_left_comm g]
    omega
  -- So there are rules Dl, with sets in F 3, and Z, with sets in F 5, for which every array of two-part forms splits.
  -- The last three arguments bound the columns that are needed on F 0 to F 2, on F 3, and on F 4 and F 5.
  obtain ⟨Dl, Z, rD, rZ, fac⟩ := nodeSt (Fin n) Unit (V (4 * (ω * (ω * z)))) (V (4 * (ω * (ω * z)))) L Pl g Λ
    (t' * (#(F 3) + ω * z)) (8 * (ω * (ω * z))) τ.t cost _ (σ.below ν₀) F (fun i => τ.cols (b₀, G i))
    (fun i x => col x ν₀ (b₀, G i)) (D ∪ σ.path ν₀) (fun j => S (emb j)) pl hg (cP.trans enough_copies) hYF hFF
    (by simp [← pow_add, show 4 * (ω * (ω * z)) + 4 * (ω * (ω * z)) = 8 * (ω * (ω * z)) by omega])
    (fun i _ => le_trans ((Nat.mul_le_mul_left _ (le_trans (by omega) (base i))).trans
      ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (few_columns.trans cω)))) (wide (b₀, G i)))
    (le_trans (Nat.mul_le_mul cω (by have := card_le_card (sub (show (2 : Fin 6) < 3 by decide)); omega))
      (wide (b₀, G 3)))
    (fun i hi => by
      refine le_trans ?_ (wide (b₀, G i))
      have a0 := card_le_card (sub (show (3 : Fin 6) < i from lt_of_lt_of_le (by decide) hi))
      have a1 := base i
      have a3 : #(F 3) + ω * z ≤ g * (10 * (ω * (ω * z)) + #{x | τ.rank (floor x) < τ.rank (b₀, G i)}) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ g0)
      generalize 10 * (ω * (ω * z)) + #{x | τ.rank (floor x) < τ.rank (b₀, G i)} = N at *
      have a4 := Nat.mul_le_mul_left t' a3
      have a2 : g ^ ((g + 1) * 1 + 2) ≤ g ^ ((g + 1) * 2 + 2) := Nat.pow_le_pow_right g0 (by omega)
      calc _ ≤ 4 * g ^ ((g + 1) * 2 + 2) * (t' * (g * N) + g * N) :=
             Nat.mul_le_mul (Nat.mul_le_mul_left _ a2) (by omega)
        _ = 4 * g ^ ((g + 1) * 2 + 2) * g * (t' + 1) * N := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ few_columns).trans r₆))
  -- Take the pseudorandom array for these rules, and split it for each key.
  have dj {i j : Fin 6} (h : i ≠ j) : Disjoint (F i) (F j) := hFF h
  have dj3 {i : Fin 6} (h : 0 ≠ i ∧ 1 ≠ i ∧ 2 ≠ i) : Disjoint (F 0 ∪ F 1 ∪ F 2) (F i) :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dj h.1, dj h.2.1⟩, dj h.2.2⟩
  obtain ⟨Ω, fin, ne, f, prf, form⟩ :=
      H (fun a => if a = 0 then F 0 ∪ F 1 ∪ F 2 else F (a.addNat 2)) Dl Z (fun a b ne => by
    have out {a : Fin 4} (h : a ≠ 0) : Disjoint (F 0 ∪ F 1 ∪ F 2) (F (a.addNat 2)) := dj3 (by revert a; decide)
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ite_true, ite_false]
    · exact (ne (ha.trans hb.symm)).elim
    · exact out hb
    · exact (out ha).symm
    · exact dj fun e => ne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))) rD rZ
  choose P Q hP hQ rest using fun k => fac (fun al be _ => f k (al, be)) fun al be _ => form k (al, be)
  have inj := emb.injective
  refine ⟨Ω, fin, ne, f, fun k => Function.extend emb (fun j a => P k j a ()) 0,
    fun k => Function.extend emb (fun j a => Q k j a ()) 0,
    prf, fun k j al => ?_, fun k j be => ?_, fun k i => ?_⟩ <;> beta_reduce
  -- The factors are blind to the two sides of their cuts. The unused indices get zero tables.
  · by_cases hj : ∃ j₀, emb j₀ = j
    · obtain ⟨j₀, rfl⟩ := hj
      rw [inj.extend_apply]
      refine Bl.mono (hP k j₀ al ()) ?_
      grind [System.la]
    · rw [Function.extend_apply' _ _ _ hj]
      exact zero_mem _
  · by_cases hj : ∃ j₀, emb j₀ = j
    · obtain ⟨j₀, rfl⟩ := hj
      rw [inj.extend_apply]
      refine Bl.mono (hQ k j₀ be ()) ?_
      grind [System.la]
    · rw [Function.extend_apply' _ _ _ hj]
      exact zero_mem _
  -- Each leftover is blind to z columns of one of the six segments, and so to the path of a child.
  · have sum : ∑ j, P k j i.1 () * Q k j i.2 () = ∑ j, Function.extend emb (fun j a => P k j a ()) 0 j i.1 *
        Function.extend emb (fun j a => Q k j a ()) 0 j i.2 :=
      Fintype.sum_of_injective emb inj _ _
        (fun j hj => by rw [Function.extend_apply' _ _ _ hj]; exact zero_mul _)
        fun j => by rw [inj.extend_apply, inj.extend_apply]
    rw [← sum]
    refine SetLike.le_def.1 ?_ (rest k i.1 i.2 ())
    refine iSup_le fun i => iSup₂_le fun T hT => le_iSup₂_of_le (child ν₀ ⟨(b₀, G i), T, hT⟩ (unused i) hb) rfl
      (Bl_antitone fun x => ?_)
    simp only [mem_union, Keys.Node.columns, mem_filter, hF, σ, mem_path_child, or_assoc]
    exact id

/-- The paper's tree has few enough nodes and enough columns, by Theorem 18.14. -/
theorem formsSt (Fi : TreeFitsCoordinates) : TwoPartFormsGivePads :=
  fun κ j z n _ _ _ _ _ _ ⟨r₁, r₂, _, r₄, r₅, r₆, r₇⟩ H hω hz _ label col d hd =>
  have fit := Fi κ j z n hz r₁ r₂ r₄
  pads_of_forms_on_any_tree hω hz rfl rfl fit.card_node fit.wide r₅ r₆ r₇ H label col d hd

end Pke.GeneralProof
