import NearLinearGoldreich.Scheme.Drawing
import NearLinearGoldreich.Scheme.Pads
import ThreeXors.GeneralTheorem.Parameters.ConstantsAtOneScale

/-! # Compression at one scale (Corollary 12.6 (i))

Three XORs builds a noise system on every set system with large intersections (`exists_uBlockSystem'`), and compresses
tables with it (`tabs_of_blocks`). We check the numerical conditions for our tree. The weak pseudorandom function has
width 2^(3z) and depth z, and the hint problem has 2^(5z) hidden bits. -/
noncomputable section
namespace NearLinearGoldreich.Scheme
open Filter Finset Pke Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Time Pke.Split Pke.Unif
  Pke.WeakPrfs Pke.WeakPrfs.Lin
open Pke.Schemes (drawn_labels small_mono tabs_of_blocks HasNoisyEncoding Hidden imp_ex circU uCircuits_hidden)

/-- **Lemma 12.5,** the circuit pair. Its shape is public and fits the signature, whose constant is b. Its gates can be
chosen so that it is hard, if (Shallow) and (Hint) hold. -/
theorem circuit_pair (b : ℕ) : ∃ K : ℕ, ∀ {κ c g m : ℕ} {α : Type} {e : α → Unif.Tree} {B : α → Scale κ c g m} (L : α → ℕ), K ≤ m →
    Computed e B → ∃ (M : α → ℕ) (Γ : α → Pass.Circuits (Sig.R + 2)), Pass.UCircuits e Γ ∧ ∀ a,
      b * (2 * ((B a).z + 11) + 1) ≤ (B a).z ^ 4 ∧
      (M a + 2 * ((B a).z + 11) + 2) ^ (b * (2 * ((B a).z + 11) + 1)) ≤ 2 ^ (B a).z ^ 4 ∧ (Γ a).Fits (M a) (2 * ((B a).z + 11)) ∧
      ((B a).z ^ g ≤ L a ∧ Conditions c g (B a).z (2 * L a) → HardCircuit (Γ a) (4 ^ (B a).z ^ g) (2 ^ L a) (lv (L a))) := by
  obtain ⟨k, y₀, two, hard⟩ := circU (Sig.R + 2)
  have room : ∀ᶠ z : ℕ in atTop, 2 * (k * (5 * z)) * (b * (2 * (z + 11) + 1)) + b * (2 * (z + 11) + 1) + k * (5 * z) ≤ z ^ 4 := by
    growth
  obtain ⟨z₀, room⟩ := eventually_atTop.1 room
  refine ⟨z₀ + y₀ + Sig.R + 20, fun {κ c g m α e B} L large h => ?_⟩
  have z (a) := (B a).large
  have u (a) := (B a).pow_four_le
  replace room (a) := room (B a).z (by have := z a; omega)
  have wide (a) : 2 * (5 * (B a).z) ≤ k * (5 * (B a).z) := Nat.mul_le_mul_right _ two
  choose H hard using fun a => imp_ex (Hidden.zero (Sig.R + 2) (3 * (B a).z) (k * (5 * (B a).z)))
    (p := (B a).z ^ g ≤ L a ∧ Conditions c g (B a).z (2 * L a)) fun ⟨high, holds⟩ =>
      have := z a; have := u a; have := room a
      hard (n := (B a).z ^ g) (D := (B a).z) (y := 5 * (B a).z) (L := L a) (by omega) (by omega) le_rfl (by omega) (by omega)
        holds.shallow holds.hint
  refine ⟨fun a => (2 ^ (k * (5 * (B a).z))) ^ 2 - (2 * ((B a).z + 11) + 2), _, uCircuits_hidden H
    (h.two_pow ((PTime.const 3).mulNat h.z) fun a => by have := u a; have := room a; have := wide a; omega)
    (h.two_pow ((PTime.const k).mulNat ((PTime.const 5).mulNat h.z)) fun a => by have := u a; have := room a; omega)
    (h.z.addNat (.const 11)), fun a => ?_⟩
  have := z a; have := room a; have := wide a
  have fits := (H a).fits (c := b) (D := (B a).z) (u := (B a).z ^ 4) (by omega) (le_trans (by omega) Nat.lt_two_pow_self.le) (by omega)
  exact ⟨by omega, fits.1, fits.2, hard a⟩

/-- The bias of the noise is 2^-O(z⁵), which leaves at least half of the saving z⁶. -/
theorem bias_le {b z : ℕ} (large : 180 * b + 60 ≤ z) :
    30 * (b * z ^ 4 * (2 * (z + 11) + 1) + 1) ≤ (90 * b + 30) * z ^ 5 ∧ 2 * ((90 * b + 30) * z ^ 5) ≤ z ^ 6 := by
  constructor
  · exact (Nat.mul_le_mul_left 30 (Nat.add_le_add (Nat.mul_le_mul_left _ (show _ ≤ 3 * z by omega))
      (Nat.pow_pos (by omega) : 0 < z ^ 5))).trans_eq (by ring)
  · exact le_of_eq_of_le (by ring) ((Nat.mul_le_mul_left (z ^ 5) large).trans_eq (pow_succ z 5).symm)

/-- **Corollary 12.6 (i).** Almost every public string gives a noisy encoding of tables on z^g coordinates, with bias
2^-O(z⁵), that compresses by a factor 2^(z⁶/2). It is secure if the three conditions hold. The reduction loses a
factor Y that is polynomial in the length of the code. -/
theorem compression : ∃ K P : ℕ, ∀ {c g m : ℕ} {α : Type} {e : α → Unif.Tree} {B : α → Scale Sig.ka c g m} {J : α → ℕ} (L : α → ℕ),
    K ≤ m → Computed e B → PTime e J → ∃ Y, PBound e Y ∧
      HasNoisyEncoding e (fun a => (B a).z ^ g) (fun a => P * (B a).z ^ 5) (fun a => (B a).z ^ 6 / 2) J L fun a =>
        (K * (B a).z ^ g ≤ L a ∧ Conditions c g (B a).z (60 * L a)) ∧ (2 ^ L a + 1) * Y a ≤ 2 ^ (2 * L a) := by
  obtain ⟨k, _, hk, cells, system⟩ := exists_uBlockSystem'
  obtain ⟨r, references⟩ := drawn_labels Sig.nR k 5
  obtain ⟨b, small, system⟩ := system r
  obtain ⟨K₁, tools⟩ := tools_of_conditions
  obtain ⟨K₂, circuits⟩ := circuit_pair b
  refine ⟨K₁ + K₂ + k + 180 * b + 60, 90 * b + 30, fun {c g m α e B J} L large h hJ => ?_⟩
  have km : k ≤ m := by omega
  have bias (a) := bias_le (b := b) (z := (B a).z) (by have := (B a).large; omega)
  -- The circuit pair and the keys of the pads.
  obtain ⟨M, Γ, hΓ, pair⟩ := circuits (fun a => 3 * (2 * L a)) (by omega) h
  choose lam tools using fun a => imp_ex 0 (p := K₁ * (B a).z ^ g ≤ L a ∧ Conditions c g (B a).z (60 * L a)) fun ⟨high, holds⟩ =>
    tools (L := 3 * (2 * L a)) (B a) (Nat.zero_lt_of_lt hk) km (by omega) (by omega) (holds.mono (by omega))
  -- The set system and the reference labels, and the test Q that they have to pass.
  have hC := uCodes_sig (b := Sig.ht) (k := k) h.halves
  obtain ⟨w₁, label, col, hw₁, hσ, rare₁⟩ := h.exists_drawn hC hJ.succ (hk.trans_le km)
  obtain ⟨w₂, ids, hw₂, hids, rare₂⟩ := references hC h.tree.nodes (h.z.powConst 4) hJ.succ
  have codes (a) := small ((B a).z ^ 4) ((Nat.le_mul_of_pos_right b (Nat.succ_pos _)).trans (pair a).1)
  let σ (x : Σ a, V (w₁ a + w₂ a)) := Shape.system (B x.1).segment (label x.1 (left x.2)) (col x.1 (left x.2))
  let Q (x : Σ a, V (w₁ a + w₂ a)) := (σ x).Meets Sig.ka (10 * (B x.1).z ^ 6) ∧
    ∀ t : Finset (Lit (B x.1).tree.Node (Sig.codes Sig.ht k ((B x.1).z ^ 4 / 2))), NoClash t → #t ≤ Sig.nR →
      ∃ i, ∀ l ∈ t, l.Holds (ids x.1 (right x.2) i)
  have hσ' : USystem (ext e fun a => V (w₁ a + w₂ a)) σ := hσ⟪fun x => ⟨x.1, left x.2⟩⟫
  have hids' : PTime (ext e fun a => V (w₁ a + w₂ a)) fun x => ids x.1 (right x.2) := hids⟪fun x => ⟨x.1, right x.2⟩⟫
  have down : PTree (sub (ext e fun a => V (w₁ a + w₂ a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have h' := h.pull _ down
  -- The noise system.
  obtain ⟨_, _, _, noise, _, computed, good⟩ := system (l := fun x : {x // Q x} => (B x.1.1).z ^ 6)
    (p := fun x => b * (B x.1.1).z ^ 4 * (2 * ((B x.1.1).z + 11) + 1)) (M := fun x => M x.1.1) (lam := fun x => lam x.1.1)
    (Λ := fun x => shapeLevels (B x.1.1).segment (label x.1.1 (left x.1.2)) (col x.1.1 (left x.1.2))) (fun _ => rfl) h'.chunks
    (hσ'.pull _ ptree_sub) (h'.tree.uLevels _ _ h'.segment) (.fin h'.chunks) h'.points.pbound
    ((PTime.const 2).mulNat (h'.z.addNat (.const 11))) h'.chunks hids'.restrict (hΓ.pull _ down)
    fun ⟨⟨a, x⟩, meets, rich⟩ => ⟨rfl, (pair a).1, (pair a).2.1, (B a).mul_le km, (B a).card_node, (Fintype.card_fin _).le, le_rfl,
      Nat.mul_pos Sig.ka.succ_pos (B a).tree.steps_pos, meets,
      (B a).small_dimension (small_mono (codes a) km) (hk.trans_le km) meets, rich, (pair a).2.2.1⟩
  refine tabs_of_blocks (n := fun a => (B a).z ^ g) (q := fun a => b * (B a).z ^ 4 * (2 * ((B a).z + 11) + 1))
    (l := fun a => (B a).z ^ 6) (S := fun a => 2 ^ (2 * L a)) (hw₁.addNat hw₂)
    (h.two_pow ((PTime.const _).mulNat (h.z.powConst 5)) fun a => by have := bias a; have := (B a).short; omega)
    (.and (hσ'.meets _ ((PTime.const 10).mulNat (h.z.powConst 6)).weaken) (pdec_rich hσ'.lit hids' _)) computed
    (fun a => ?_) (fun a => (bias a).1) (fun a => by have := bias a; omega) fun x => ⟨(good x).1, (good x).2.1, fun ⟨high, holds⟩ => ?_⟩
  · have rare := ((Rare.prod (X := V (w₂ a)) fun _ => rare₁ a (small_mono (codes a) km)).comp_equiv
      (Equiv.prodComm ..)).or (Rare.prod (X := V (w₁ a)) fun _ => rare₂ a (Nat.pow_pos (B a).pos) (codes a).area cells
        (card_lit_lt (small_mono (codes a) km) (B a).card_node (B a).le_two_pow (B a).three_le))
    exact (rare.comp_equiv (Fin.appendEquiv ..).symm).mono fun y bad => not_and_or.1 bad
  · simp only [add_mul, mul_assoc] at high
    have cube : (2 ^ (2 * L x.1.1)) ^ 3 = 2 ^ (3 * (2 * L x.1.1)) := by rw [← pow_mul, mul_comm]
    have less : (1 : ℝ) / ((2 ^ (2 * L x.1.1) : ℕ) : ℝ) ^ 3 = lv (3 * (2 * L x.1.1)) := by unfold lv; rw [← cube]; push_cast; rfl
    have tools := tools x.1.1 ⟨by omega, holds⟩ (label x.1.1 (left x.1.2)) (col x.1.1 (left x.1.2))
    exact (good x).2.2 _ (Nat.pow_le_pow_right two_pos (by omega)) (by rw [less, cube]; exact tools.1)
      (fun Φ Sr hlen => by rw [less, cube]; exact tools.2 _ Φ Sr hlen (codes _).chunk)
      (by rw [less, cube]; exact (pair x.1.1).2.2.2 ⟨by omega, holds.mono (by omega)⟩)

end NearLinearGoldreich.Scheme
