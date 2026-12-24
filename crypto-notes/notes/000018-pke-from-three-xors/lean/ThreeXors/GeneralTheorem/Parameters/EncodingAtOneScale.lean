import ThreeXors.Compression.Decoding.CubicProgramSizeBound
import ThreeXors.Compression.NoiseSystem.SecureSystemFromPads
import ThreeXors.Compression.RunningTime.ComputedEncodingTables
import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.Parameters.FamiliesOfSizedTrees
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings
import ThreeXors.ThreeObjects.HintProblem.LabelsFromOutputBlocks

/-! # A noisy encoding from a public random string

The string determines a set system and the reference labels, which are tested as in Proposition 29.10. They give a noise
system (Theorem 28.1), and the noise system gives an encoding that compresses (Section 13). The encoding is secure if
the data are hard. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Finset Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Unif Time Pke.WeakPrfs
  Pke.WeakPrfs.Lin

/-- The one-element type is the vector space of the strings of length 0. -/
instance linearBitsUnit : LinearBits Unit :=
  { bit_add := fun i => i.elim, surj := fun _ => ⟨(), funext fun i => i.elim⟩ }

/-- The condition for security may be strengthened. -/
theorem HasNoisyEncoding.mono {α : Type} {e : α → Unif.Tree} {n p ℓ J L : α → ℕ} {ok ok' : α → Prop}
    (h : HasNoisyEncoding e n p ℓ J L ok) (i : ∀ a, ok' a → ok a) : HasNoisyEncoding e n p ℓ J L ok' :=
  let ⟨w, Q, n₁, n₂, d, σ, Ω, K, K', A, R, X, hw, hp, hQ, tables, rare, good⟩ := h
  ⟨w, Q, n₁, n₂, d, σ, Ω, K, K', A, R, X, hw, hp, hQ, tables, rare, fun x =>
    ⟨(good x).1, (good x).2.1, (good x).2.2.1, (good x).2.2.2.1, fun o => (good x).2.2.2.2 (i _ o)⟩⟩

/-- **A noise system gives a noisy encoding** (Lemma 13.4 and Theorem 13.5). If the noise has bias 2^-q and compression
exponent l, then the encoding has bias 2^(-30 (q + 1)) and saves a factor 2^(l - 30 (q + 1)). Security loses a
polynomial factor Y. -/
theorem tabs_of_blocks {α : Type} {e : α → Unif.Tree} {n q p l ℓ J L S w : α → ℕ} {ok : α → Prop}
    {Q : (Σ a, V (w a)) → Prop} {d σ Z : {x // Q x} → ℕ}
    {C : ∀ x : {x // Q x}, BlockSystem (Fin (n x.1.1)) (q x.1.1) (d x) (σ x) (Z x)} [∀ x, BlockCodes (C x)]
    (hw : PTime e w) (hp : PTime e fun a => 2 ^ p a) (hQ : PDec (ext e fun a => V (w a)) Q)
    (blocks : UBlockSystem (sub (ext e fun a => V (w a)) Q) C) (rare : ∀ a, Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩)
    (big : ∀ a, 30 * (q a + 1) ≤ p a) (room : ∀ a, 30 * (q a + 1) + ℓ a ≤ l a)
    (good : ∀ x, 0 < σ x ∧ σ x * d x * 2 ^ l x.1.1 ≤ 2 ^ n x.1.1 ∧ (ok x.1.1 → (C x).Secure (S x.1.1) (1 / S x.1.1))) :
    ∃ Y, PBound e Y ∧ HasNoisyEncoding e n p ℓ J L fun a => ok a ∧ (2 ^ L a + 1) * Y a ≤ S a := by
  -- Split the coordinates into rows and columns, and write the seeds as strings.
  obtain ⟨r, r', c, n₁, n₂, D, χ, chart, hc, hD⟩ := blocks.exists_chart
  -- The loss Y bounds the 7 · 2^n hybrids and the size c of the reduction, for all public strings at once.
  obtain ⟨i, hi⟩ := ((PBound.const 7).mul blocks.points).add hc
  have size : PBound (ext e fun a => V (w a)) fun x => (ext e (fun a => V (w a)) x).size := .size
  obtain ⟨Y, hY, le⟩ := ((size.add (.const 1)).pow i).exists_forall_le (PSpace.cube hw).bounded
  refine ⟨Y, hY, w, Q, n₁, n₂, D, _, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, fun x => (χ x).tables, hw, hp, hQ, chart.uTables blocks,
    rare, fun x => ?_⟩
  obtain ⟨hσ, small, secure⟩ := good x
  have card := (χ x).add_eq_card
  refine ⟨card.le.trans (Fintype.card_fin _).le, (χ x).tables_correct (by have := big x.1.1; omega),
    by positivity, ?_, fun ⟨o, gap⟩ => ?_⟩
  -- Compression.
  · rw [card, Fintype.card_fin]
    refine le_trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ((χ _).lens_le (hD _))).trans
      (cubic_size_mul_le hσ _))) (le_trans ?_ small)
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (room _))
  -- Security.
  · replace gap : (2 ^ L x.1.1 + 1) * (7 * 2 ^ Fintype.card (Fin (n x.1.1)) + c x) ≤ S x.1.1 :=
      le_trans (Nat.mul_le_mul_left _ ((hi x).trans (le x.1))) gap
    have points := Nat.two_pow_pos (Fintype.card (Fin (n x.1.1)))
    have lev := Nat.two_pow_pos (L x.1.1)
    have secure' := (χ _).tables_secure (S' := 2 ^ L x.1.1) (secure o) (by nlinarith)
    have error : (7 * 2 ^ Fintype.card (Fin (n x.1.1)) : ℝ) * (1 / S x.1.1) ≤ lv (L x.1.1) :=
      mul_one_div_le_one_div lev (by exact_mod_cast le_trans (by nlinarith) gap)
    exact ⟨secure'.coin.mono le_rfl error, fun k' P P' same => (secure'.table k' P P' same).mono le_rfl error⟩

/-- **Hard data give a noisy encoding,** a form of part (i) of Proposition 29.10. The conditions on the numbers are
those for public data (Definition 27.19), where the circuit pair Γ has size M and total depth D, and those of
`tabs_of_blocks`. The left part of the public string gives the set system and the right part the reference labels. The
test checks that the system has large intersections and that the labels are universal. -/
theorem tabs : ∃ k c : ℕ, 0 < k ∧
    ∀ {m : ℕ} {α : Type} {e : α → Unif.Tree} {B : α → Base Sig.ka m} {D M J p ℓ L L' lam : α → ℕ}
      {Γ : α → Pass.Circuits (Sig.R + 2)},
    k ≤ m → UBase e B → PTime e D → PTime e J → PTime e (fun a => 2 ^ p a) → Pass.UCircuits e Γ →
    (∀ a, c * (D a + 1) ≤ (B a).u ∧ (M a + D a + 2) ^ (c * (D a + 1)) ≤ 2 ^ (B a).u ∧ (Γ a).Fits (M a) (D a) ∧
      30 * (c * (B a).u * (D a + 1) + 1) ≤ p a ∧ 30 * (c * (B a).u * (D a + 1) + 1) + ℓ a ≤ (B a).ω * (B a).u) →
    ∃ Y, PBound e Y ∧ HasNoisyEncoding e (fun a => (B a).n) p ℓ J L fun a =>
      (c * (B a).n ≤ L' a ∧ (B a).Laws k (lam a) (3 * L' a) ∧
        HardCircuit (Γ a) (4 ^ (B a).n) (2 ^ (3 * L' a)) (lv (3 * L' a))) ∧
      (2 ^ L a + 1) * Y a ≤ 2 ^ L' a := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The constants of Theorem 28.1.
  obtain ⟨k, _, hk, cells, system⟩ := exists_uBlockSystem'
  obtain ⟨b, labels⟩ := drawn_labels Sig.nR k 5
  obtain ⟨c, small, system⟩ := system b
  refine ⟨k, c, Nat.zero_lt_of_lt hk, fun {m α e B D M J p ℓ L L' lam Γ} km h hD hJ hp hΓ valid => ?_⟩
  -- Draw the set system from w₁ bits, and the reference labels from w₂ bits.
  have hC := uCodes_sig (b := Sig.ht) (k := k) h.halves
  obtain ⟨w₁, label, col, hw₁, hσ, rare₁⟩ := h.exists_drawn hC hJ.succ (hk.trans_le km)
  obtain ⟨w₂, ids, hw₂, hids, rare₂⟩ := labels hC h.shape.nodes h.u hJ.succ
  have codes (a) := small (B a).u ((Nat.le_mul_of_pos_right c (Nat.succ_pos _)).trans (valid a).1)
  have codes' (a) := small_mono (codes a) km
  have hK (a) : Sig.ka * (1 + 4) < (B a).ω := hk.trans_le (km.trans (B a).le)
  -- The test: the system has large intersections, and every short consistent term is satisfied by a reference label.
  let σ (x : Σ a, V (w₁ a + w₂ a)) := Shape.system (B x.1).floor (label x.1 (left x.2)) (col x.1 (left x.2))
  let Q (x : Σ a, V (w₁ a + w₂ a)) := (σ x).Meets Sig.ka (10 * ((B x.1).ω * (B x.1).u)) ∧
    ∀ t : Finset (Lit (B x.1).τ.Node (Sig.codes Sig.ht k ((B x.1).u / 2))), NoClash t → #t ≤ Sig.nR →
      ∃ i, ∀ l ∈ t, l.Holds (ids x.1 (right x.2) i)
  have hσ' : USystem (ext e fun a => V (w₁ a + w₂ a)) σ := hσ⟪fun x => ⟨x.1, left x.2⟩⟫
  have hids' : PTime (ext e fun a => V (w₁ a + w₂ a)) fun x => ids x.1 (right x.2) := hids⟪fun x => ⟨x.1, right x.2⟩⟫
  have down : PTree (sub (ext e fun a => V (w₁ a + w₂ a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have h' := h.pull _ down
  -- For the strings that pass it, Theorem 28.1 gives a noise system C.
  obtain ⟨s, z, Z, C, _, computed, good⟩ := system (l := fun x : {x // Q x} => (B x.1.1).ω * (B x.1.1).u)
    (p := fun x => c * (B x.1.1).u * (D x.1.1 + 1)) (M := fun x => M x.1.1) (lam := fun x => lam x.1.1)
    (Λ := fun x => shapeLevels (B x.1.1).floor (label x.1.1 (left x.1.2)) (col x.1.1 (left x.1.2)))
    (fun _ => rfl) h'.chunks (hσ'.pull _ ptree_sub) (h'.shape.uLevels _ _ h'.floor) h'.index h'.points.pbound
    (hD.pull _ down) h'.chunks hids'.restrict (hΓ.pull _ down)
    fun ⟨⟨a, x⟩, meets, rich⟩ => ⟨rfl, (valid a).1, (valid a).2.1, Nat.mul_le_mul_right _ (km.trans (B a).le),
      (B a).fit.card_node, (B a).fit.card_index, le_rfl, Nat.mul_pos Sig.ka.succ_pos (B a).τ.steps_pos, meets,
      (B a).fit.finrank_le (hK a) (codes' a) meets, rich, (valid a).2.2.1⟩
  -- The noise system gives the encoding.
  refine tabs_of_blocks (q := fun a => c * (B a).u * (D a + 1)) (l := fun a => (B a).ω * (B a).u)
    (S := fun a => 2 ^ L' a) (hw₁.addNat hw₂) hp
    (.and (hσ'.meets _ ((PTime.const 10).mulNat (h.ω.mulNat h.u)).weaken) (pdec_rich hσ'.lit hids' _)) computed
    (fun a => ?_) (fun a => (valid a).2.2.2.1) (fun a => (valid a).2.2.2.2)
    fun x => ⟨(good x).1, (good x).2.1, fun o => ?_⟩
  -- Each half of the test fails with probability at most 2^-(J + 1).
  · have rare := ((Rare.prod (X := V (w₂ a)) fun _ => rare₁ a (codes' a)).comp_equiv
      (Equiv.prodComm ..)).or (Rare.prod (X := V (w₁ a)) fun _ => rare₂ a
        (lt_of_lt_of_le (by decide) (B a).fit.chunk) (codes a).area cells
        (card_lit_lt (codes' a) (B a).fit.card_node (B a).fit.parts (B a).fit.chunk))
    exact (rare.comp_equiv (Fin.appendEquiv ..).symm).mono fun y bad => not_and_or.1 bad
  -- Hard data at level 3 L' make the noise system secure at level L'.
  · have cube : (2 ^ L' x.1.1) ^ 3 = 2 ^ (3 * L' x.1.1) := by rw [← pow_mul, mul_comm]
    have less : (1 : ℝ) / ((2 ^ L' x.1.1 : ℕ) : ℝ) ^ 3 = lv (3 * L' x.1.1) := by unfold lv; rw [← cube]; push_cast; rfl
    exact (good x).2.2 _ (pow o.1) (by rw [less, cube]; exact (o.2.1 _ _).1)
      (fun Φ Sr hlen => by rw [less, cube]; exact (o.2.1 _ _).2 _ Φ Sr hlen (codes _).chunk)
      (by rw [less, cube]; exact o.2.2)

end Pke.Schemes
