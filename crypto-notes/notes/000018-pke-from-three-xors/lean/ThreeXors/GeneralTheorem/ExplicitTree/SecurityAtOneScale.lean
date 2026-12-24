import ThreeXors.GeneralTheorem.ExplicitTree.SeedsAsBitStrings
import ThreeXors.GeneralTheorem.Parameters.LossesAndPadding
import ThreeXors.IndependentFactors.Rows.RowsArePseudorandom
import ThreeXors.IndependentFactors.Shifts.Reduction.InvarianceFromHintProblem
import ThreeXors.ThreeObjects.HintProblem.LabelsFromOutputBlocks

/-! # The row schemes and the quadratic generators are secure

This is Lemma 29.6, without its clause on the circuit pair. It runs the reductions of Sections 16, 20 and 21 one after
the other and adds up their losses. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.GeneralProof
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.WeakPrfs Pke.WeakPrfs.Lin

/-- A form of Lemma 29.6 for any tree with at most 2^u nodes and at most 2^u products at a node. The weak pseudorandom
function and the hint problem give hard labels and gate systems at level 5 L. With the pads, these give the row schemes
at level 3 L (Theorem 20.11), and those give the generators at level L (Theorem 21.35). -/
theorem lawsJ : ∃ K k₀ y₀ : ℕ,
    ∀ {k n u w D y L lam : ℕ} {τ : Shape} {floor : Fin n → τ.Floor} {J : Type} [Fintype J] [Nonempty J],
    0 < τ.half → Fintype.card τ.Node ≤ 2 ^ u → Fintype.card J ≤ 2 ^ u → 10 * (k * u) ≤ n →
    0 < k → y₀ ≤ y → w ≤ y → k₀ * y ≤ u → 22 * (w + 6) ≤ u → K * n ≤ L →
    HasWeakPrf n w D (8 * L) → HintHardAt y (8 * L) →
    ∀ {C : Codes} (label : Fin n → C.Label) (col : Fin n → τ.Node → ∀ φ, Fin (τ.cols φ)),
    (∀ d ≤ (Shape.system floor label col).last, ∃ size,
      ((Shape.system floor label col).padTree J d lam).Holds (4 * (k * u)) size
        (2 ^ (9 * L)) (1 / 2 ^ (9 * L) + lv (9 * L))) →
    PadsAndRows (Shape.system floor label col) J (Fin (2 ^ u)) (Fin (2 ^ (8 * u))) lam (4 * (k * u)) (2 ^ L) (lv L) ∧
    ∀ {Src : Type} {b : ℕ} (top : (shapeLevels floor label col).B = b + 1)
      (Φ : Quad.Frame τ.Node J (Fin (2 ^ u)) (Fin (2 ^ (8 * u))) C b) (Sr : Sources C b Src),
      Φ.len ≤ k → Fintype.card C.Chunk ≤ 2 ^ u →
        (Sr.cutLaw Φ lam (shapeLevels floor label col) top).Holds (2 ^ L) (lv L) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The constants of the four reductions.
  obtain ⟨k₀, y₀, -, labels⟩ := Lin.labels
  obtain ⟨K₂, carries⟩ := Lin.carriesAll_of_weakPrf
  obtain ⟨k₁, rowLaw⟩ := rowStatement'
  obtain ⟨k₂, cutLaw⟩ := Quad.exists_law_holds
  obtain ⟨K, hK⟩ : ∃ K, K = K₂ + 7 := ⟨_, rfl⟩
  refine ⟨K * k₁ + K * k₂ + K₂ + 1, k₀, y₀,
    fun {k n u w D y L lam τ floor J _ _} half card_node card_index short hk hy hw few hu hL
      ⟨l, π, G, hl, hπ, _, prog, prf⟩ hint C label col pads => ?_⟩
  rw [add_mul, add_mul, add_mul, one_mul] at hL
  have : u ≤ k * u := Nat.le_mul_of_pos_left _ hk
  have hn : 3 ≤ n := by omega
  have carries := @carries n u w hu (by omega)
  have two : 1 / 2 ^ (9 * L) + lv (9 * L) ≤ lv (5 * L) := by
    have a := NoisyTools.err_add_err (5 * L)
    have b := NoisyTools.err_le (show 5 * L + 1 ≤ 9 * L by omega)
    rw [← NoisyTools.err_eq]
    exact (add_le_add b b).trans_eq a
  -- Labels φ with 2^u hidden bits, whose hint problem is hard at level 5 L.
  obtain ⟨r, v, φ, v₀, size, progs, -, hard⟩ := labels (y := y) (L := 5 * L) G hy (hl.trans (pow hw))
    (hπ.trans (pow hw)) (pow hw) (by omega) (by omega) prf prog hint
  replace size := size.trans (pow few)
  obtain ⟨φ, v₀, progs, reduce⟩ := exists_padded_progs (v' := 2 ^ u) v₀ (le_trans (by omega) size)
    (by omega) progs
  replace hard := mt (reduce _ _) hard
  have hR : len (V r) ≤ 2 ^ n := by simpa using le_trans (by omega) (size.trans (pow (show _ ≤ n by omega)))
  have hV := (Fintype.card_fin (2 ^ u)).le
  -- All sizes are at most 2^(K n), and a loss of a power of this number costs at most 2 L in the level.
  have gates_small : 2 ^ (K₂ * n) ≤ 2 ^ (K * n) := pow (Nat.mul_le_mul_right _ (by omega))
  have counts_small : 2 ^ (7 * n) ≤ 2 ^ (K * n) := pow (Nat.mul_le_mul_right _ (by omega))
  have points_small : 2 ^ n ≤ 2 ^ (K * n) := le_trans (pow (by omega)) counts_small
  have generator_loss := loss (a := L) (b := 3 * L) (X := (2 ^ (K * n)) ^ k₂) (x := K * k₂ * n)
    (by rw [← pow_mul]; exact pow (le_of_eq (by ring))) (by omega)
  have rows_loss := loss (a := 3 * L) (b := 5 * L) (X := (2 ^ (K * n)) ^ k₁) (x := K * k₁ * n)
    (by rw [← pow_mul]; exact pow (le_of_eq (by ring))) (by omega)
  have from_3L : 2 ^ L ≤ 2 ^ (3 * L) ∧ lv (3 * L) ≤ lv L := ⟨pow (by omega), lv_le (by omega)⟩
  have from_5L : 2 ^ (3 * L) ≤ 2 ^ (5 * L) ∧ lv (5 * L) ≤ lv (3 * L) := ⟨pow (by omega), lv_le (by omega)⟩
  have gates_loss := loss (a := 5 * L) (b := 8 * L) (x := n) le_rfl (by omega)
  have gates_room := loss (a := 5 * L) (b := 8 * L) (x := K₂ * n) le_rfl (by omega)
  have from_8L : lv (8 * L) ≤ lv (5 * L) := lv_le (by omega)
  -- Pads and gate systems at level 5 L.
  have pad (d hd) := (pads d hd).choose_spec.mono le_rfl (s' := 2 ^ (5 * L)) (pow (by omega)) two
  have car {Car : Type} [Fintype Car] (pair : Car → Fin (2 ^ u) × Fin (2 ^ u))
      (h : Fintype.card Car ≤ 2 ^ (7 * u)) :
      CarriesAll φ (Fin n) Car pair (Fintype.card (Fin (2 ^ (8 * u)))) (2 ^ (K * n)) (2 ^ (5 * L)) (lv (5 * L)) :=
    (carries G φ pair _ (2 ^ (5 * L)) _ hR (hV.trans (pow (by omega))) (h.trans (pow (by omega))) hl hπ progs prog prf
      (by omega)).mono ((Nat.mul_le_mul_left _ h).trans (by rw [← pow_add, Fintype.card_fin]; exact pow (by omega)))
      gates_small le_rfl gates_loss.2
  -- The row schemes at level 3 L.
  have node (d) := (Shape.system floor label col).card_padTree_node card_node card_index d lam
  have rows (d) (hd : d ≤ (Shape.system floor label col).last) (D Sg S) (hD : Disjoint D Sg) :
      (rows ((Shape.system floor label col).padTree J d lam) (Fin (2 ^ u)) (Fin (2 ^ (8 * u))) D Sg S).Holds
        (4 * (k * u)) (2 ^ (3 * L)) (lv (3 * L)) := by
    have item : Fintype.card (Item ((Shape.system floor label col).padTree J d lam) (Fin (2 ^ u))) ≤ 2 ^ (4 * u) := by
      simp only [Fintype.card_prod]
      exact (Nat.mul_le_mul (Nat.mul_le_mul hV hV) (node d)).trans_eq (by ring)
    refine (rowLaw _ φ v₀ (s' := 2 ^ (3 * L)) (pad d hd) (car _ (item.trans (pow (by omega)))) hard
      (le_trans ?_ counts_small) (by omega) D Sg S hD).mono le_rfl
      (by simpa only [Nat.cast_pow] using rows_loss.2)
    exact count_le _ hn (by omega) (item.trans (pow (by omega))) ((node d).trans (pow (by omega)))
      (((Shape.system floor label col).card_padTree_leaf (J := J) d lam).trans (card_node.trans (pow (by omega))))
      (hV.trans (pow (by omega))) (by rw [Fintype.card_fin]; exact pow (by omega))
  -- It remains to treat the quadratic generators, which need all of the above at level 3 L.
  refine ⟨⟨fun d hd => ⟨_, (pad d hd).mono le_rfl (by omega) (from_5L.2.trans from_3L.2)⟩,
    fun d hd D Sg S hD => (rows d hd D Sg S hD).mono (by omega) from_3L.2⟩,
    fun top Φ Sr hlen chunk so name S => ?_⟩
  have supply : Quad.Supply (Shape.system floor label col) J (Fin (2 ^ (8 * u))) lam φ v₀ (4 * (k * u))
      (2 ^ (K * n)) (2 ^ (3 * L)) (lv (3 * L)) :=
    { inner := Nonempty.intro
        (⟨(Shape.system floor label col).root, Nat.mul_pos (Nat.mul_pos two_pos half) τ.steps_pos⟩,
           Classical.arbitrary J)
      pad := ⟨_, _, (pad _ le_rfl).mono le_rfl (by omega) from_5L.2⟩
      rows := rows
      carries := (car _ (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        refine ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (node _) (node _)))).trans_eq
          (show _ = 2 ^ (6 * u + 1) by ring)).trans (pow (by omega)))).mono le_rfl le_rfl (by omega) from_5L.2
      hard := fun h => hard (h.mono (by omega) from_5L.2) }
  -- There are few names, so the reduction for the quadratic generator applies.
  have words {l : ℕ} (hl : l ≤ Φ.len) : Fintype.card C.Chunk ^ l ≤ 2 ^ (k * u) :=
    (pow_le_pow_mul chunk l).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (hl.trans hlen))))
  have main := cutLaw Φ lam (σ := Sr.system Φ (Shape.system floor label col) so name S)
    ((shapeLevels floor label col).relabel _) (s' := 2 ^ L) top (supply.relabel _)
    ((words Φ.le_len).trans (pow (by omega))) (by simpa using points_small)
    ((words le_rfl).trans ((pow (by omega)).trans points_small)) (by omega)
  exact Indist.mono main le_rfl (by simpa only [Nat.cast_pow] using generator_loss.2)

/-- Write the keys of the pads as strings of bits, and apply `lawsJ`. -/
theorem lawsSt : HypothesisGivesHardData := by
  obtain ⟨K, k₀, y₀, laws⟩ := lawsJ
  refine ⟨K, k₀, y₀, fun {ka m k w D y L} B hk km hy hw few hu hL pads prf hint => ?_⟩
  obtain ⟨lam, pads⟩ := pads.exists_key_length B.ωp B.zp (9 * L)
  have ku : k * (B.ω * B.z) ≤ B.ω * (B.ω * B.z) := Nat.mul_le_mul_right _ (km.trans B.le)
  have short := B.fit.short
  exact ⟨lam, fun label col => laws (Nat.succ_pos _) B.fit.card_node
    ((Fintype.card_fin _).le.trans ((Nat.le_mul_of_pos_right _ B.zp).trans Nat.lt_two_pow_self.le))
    (by omega) hk hy hw few hu hL (prf.mono (by omega)) (hint.mono (by omega)) label col
    (pads _ (Nat.mul_le_mul_left 4 ku) label col)⟩

end Pke.GeneralProof
