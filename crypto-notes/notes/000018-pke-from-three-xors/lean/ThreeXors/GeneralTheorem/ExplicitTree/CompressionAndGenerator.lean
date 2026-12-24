import ThreeXors.GeneralTheorem.ExplicitTree.DrawingThePublicFamily
import ThreeXors.GeneralTheorem.Parameters.EncodingAtOneScale
import ThreeXors.IndependentFactors.RunningTime.OneBitStretchAtCut

/-! # An encoding and a generator from a public random string

These are the two parts of Proposition 29.10, with the hardness of the data as their hypothesis. The string determines a
set system, which is tested for large intersections. The encoding comes from the noise system of Theorem 28.1, and the
generator from one quadratic generator (Lemma 13.15(b)). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Finset Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Unif Time Pke.WeakPrfs
  Pke.WeakPrfs.Lin
open Pke.Schemes (drawn_labels small_mono tabs_of_blocks)

/-- The left part of the public string gives the set system and the right part the reference labels. The test checks
that the system has large intersections and that the labels are universal. Theorem 28.1 then gives a noise system, and
`tabs_of_blocks` the encoding. -/
theorem tabsSt : HardDataGiveEncoding := by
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
      (B a).fit.card_node, (B a).card_index, le_rfl, Nat.mul_pos Sig.ka.succ_pos (B a).τ.steps_pos, meets,
      Shape.finrank_le_of_meets (hK a) (codes' a) (B a).three_le_u (B a).parts_le (B a).fit.card_node meets, rich,
      (valid a).2.2.1⟩
  -- The noise system gives the encoding.
  refine tabs_of_blocks (q := fun a => c * (B a).u * (D a + 1)) (l := fun a => (B a).ω * (B a).u)
    (S := fun a => 2 ^ L' a) (hw₁.addNat hw₂) hp
    (.and (hσ'.meets _ ((PTime.const 10).mulNat (h.ω.mulNat h.u)).weaken) (pdec_rich hσ'.lit hids' _)) computed
    (fun a => ?_) (fun a => (valid a).2.2.2.1) (fun a => (valid a).2.2.2.2)
    fun x => ⟨(good x).1, (good x).2.1, fun o => ?_⟩
  -- Each half of the test fails with probability at most 2^-(J + 1).
  · have rare := ((Rare.prod (X := V (w₂ a)) fun _ => rare₁ a (codes' a)).comp_equiv
      (Equiv.prodComm ..)).or (Rare.prod (X := V (w₁ a)) fun _ => rare₂ a
        (lt_of_lt_of_le (by decide) (B a).three_le_u) (codes a).area cells
        (card_lit_lt (codes' a) (B a).fit.card_node (B a).parts_le (B a).three_le_u))
    exact (rare.comp_equiv (Fin.appendEquiv ..).symm).mono fun y bad => not_and_or.1 bad
  -- Hard data at level 3 L' make the noise system secure at level L'.
  · have cube : (2 ^ L' x.1.1) ^ 3 = 2 ^ (3 * L' x.1.1) := by rw [← pow_mul, mul_comm]
    have less : (1 : ℝ) / ((2 ^ L' x.1.1 : ℕ) : ℝ) ^ 3 = lv (3 * L' x.1.1) := by unfold lv; rw [← cube]; push_cast; rfl
    exact (good x).2.2 _ (pow o.1) (by rw [less, cube]; exact (o.2.1 _ _).1)
      (fun Φ Sr hlen => by rw [less, cube]; exact (o.2.1 _ _).2 _ Φ Sr hlen (codes _).chunk)
      (by rw [less, cube]; exact o.2.2)

/-- Every window of the quadratic generator contains a term of at most 42 literals, and so has 10ωu coordinates. Since
there are few windows, the seed is shorter than a table. -/
theorem gensSt : HardDataGiveGenerator := by
  intro ka k m _ hka hk cells long km α e B J L L' lam h hJ wide le
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Draw a set system for a small signature, and test it for large intersections.
  obtain ⟨w, label, col, hw, hσ, rare⟩ :=
    h.exists_drawn (uCodes_sig (b := 2 * ka + 1) (k := k) h.halves) hJ (hk.trans_le km)
  have few (a) : k ≤ 2 ^ ((B a).u / 2) := le_trans (by have := wide a; omega) Nat.lt_two_pow_self.le
  have codes (a) : (Sig.codes (2 * ka + 1) k ((B a).u / 2)).Small m 1 (B a).u :=
    Sig.small_codes km (cells.trans_le km) (Nat.div_le_self ..) ((Nat.mul_le_mul_right _ (cells.le.trans
      (few a))).trans ((pow_add ..).ge.trans (pow (by omega))))
  let Q (x : Σ a, V (w a)) :=
    (Shape.system (B x.1).floor (label x.1 x.2) (col x.1 x.2)).Meets ka (10 * ((B x.1).ω * (B x.1).u))
  have down : PTree (sub (ext e fun a => V (w a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have h' := h.pull _ down
  -- The index sets are small enough to be named by a few chunks. This gives a skeleton Φ.
  have third (x : {x // Q x}) {i i' : ℕ} (h : 3 * i ≤ i') : 2 ^ (i * (B x.1.1).u) ≤ 2 ^ (i' * ((B x.1.1).u / 2)) :=
    pow (le_trans (Nat.mul_le_mul_left i (by have := wide x.1.1; omega))
      ((mul_assoc i 3 _).ge.trans (Nat.mul_le_mul_right _ (mul_comm i 3 ▸ h))))
  obtain ⟨Φ, hΦ, frame⟩ := exists_uframe_sig (b := 2 * ka + 1) (k := k) (m := 24) (by omega)
    (h'.u.divNat (.const 2)) h'.halves h'.shape.nodes h'.index (.fin h'.chunks) (.fin (h'.chunks.two_pow_mul 8))
    (fun x => (B x.1.1).fit.card_node.trans (by simpa using third x (i := 1) le_rfl))
    (fun x => (B x.1.1).card_index.trans (by simpa using third x (i := 1) (by omega)))
    (fun x => by simpa using third x (i := 1) (by omega)) (fun x => by simpa using third x (i := 8) le_rfl) long
    fun x => few _
  have len (x) : (Φ x).len ≤ k := (frame x).2.2.2.trans_le long
  -- Any one quadratic generator of the family gives G.
  obtain ⟨N, c, G, step, safe⟩ := exists_uStep_of_cutLaw
    ((uSources_sig h'.halves (.const false) (.const false)).cutWindows hΦ (hσ.pull _ ptree_sub)
      (h'.shape.uLevels _ _ h'.floor) (fun x => lam x.1.1) fun _ => rfl)
    h'.n h'.points.pbound (.const (β := Sig.Ow _) none)
    (.lam (f := fun x _ => (Φ x).tag true) (.const (Fin k)) (hΦ.tag.app _ _ (.const true)).weaken)
  refine ⟨w, Q, N, c, G, hw, hσ.meets _ ((PTime.const 10).mulNat (h.ω.mulNat h.u)).weaken, step,
    fun a => rare a (codes a),
    fun ⟨⟨a, y⟩, meets⟩ laws => Pseudorandom.mono ?_ (pow (le a)) (lv_le (le a))⟩
  -- G stretches, because there are at most 2^(u + k u) windows, each of at least 10ωu coordinates.
  have high : k * (B a).u ≤ (B a).ω * (B a).u := Nat.mul_le_mul_right _ (km.trans (B a).le)
  have pos : (B a).u ≤ k * (B a).u := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hk)
  have := wide a
  refine safe ⟨⟨a, y⟩, meets⟩ _ ((B a).u + k * (B a).u) (10 * ((B a).ω * (B a).u)) ?_ (by omega) hka meets _ _
    ((laws _ _).2 _ _ _ (len _) (codes a).chunk)
  have types := Quad.card_ty_le (2 * ka + 1)
  have big := long.trans (few a)
  have := Nat.lt_two_pow_self (n := 2 * ka + 1)
  rw [Fintype.card_fun, Fintype.card_fin (Φ _).len, pow_add]
  exact Nat.mul_le_mul (le_trans (by unfold Sig.frameLen at big; omega) (pow (Nat.div_le_self _ 2)))
    ((pow_le_pow_mul (codes a).chunk _).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (len _)))))

end Pke.GeneralProof
