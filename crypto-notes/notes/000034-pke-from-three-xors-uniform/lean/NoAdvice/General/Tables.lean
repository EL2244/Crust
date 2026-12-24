import NoAdvice.Compression.FromTools
import NoAdvice.Compression.Tables
import NoAdvice.General.Family
import ThreeXors.GeneralTheorem.Parameters.EncodingAtOneScale

/-! # The noisy tables at one scale

A public string that passes a test describes a set system, hence a noise system, hence noisy tables. The construction
and the count of its sizes are those of Three XORs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Filter Finset Pke Pke.Schemes Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Unif Time Pke.WeakPrfs
  Pke.WeakPrfs.Lin

/-- A noise system that saves the factor 2^l gives noisy tables that save a little less. -/
theorem draws_tables_of_system {α : Type} {e : α → Unif.Tree} {n q p l ℓ J : α → ℕ} {ok : Premise α}
    (S : TestedString e J) {d σ Z : S.Passed → ℕ}
    {C : ∀ x : S.Passed, BlockSystem (Fin (n x.1.1)) (q x.1.1) (d x) (σ x) (Z x)} (_ : ∀ x, BlockCodes (C x))
    (blocks : UBlockSystem S.code C) (big : ∀ a, 30 * (q a + 1) ≤ p a) (room : ∀ a, 30 * (q a + 1) + ℓ a ≤ l a)
    (saves : ∀ x, 0 < σ x ∧ σ x * d x * 2 ^ l x.1.1 ≤ 2 ^ n x.1.1)
      (secure : ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → S.Passed), (PTree e' fun x => S.code (ψ x)) →
      (ok e' fun x => (ψ x).1.1) → SecureSystem e' fun x => C (ψ x)) : Nonempty (DrawnTables e n p ℓ J ok) := by
  obtain ⟨r, r', c, n₁, n₂, D, χ, chart, hD, hides⟩ := Compression.exists_tables blocks
  refine ⟨S, n₁, n₂, D, _, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, fun x => (χ x).tables, chart.uTables blocks,
    fun x => ((χ x).add_eq_card.trans (Fintype.card_fin _)).le,
    fun x => (χ x).tables_correct (by have := big x.1.1; omega), fun x => ?_, fun x => ?_,
    fun γ _ e' ψ hψ fine => hides ψ hψ (secure ψ hψ fine)⟩
  · have := (saves x).1
    positivity
  · rw [(χ x).add_eq_card, Fintype.card_fin]
    refine le_trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ((χ _).lens_le (hD _))).trans
      (cubic_size_mul_le (saves x).1 _))) (le_trans ?_ (saves x).2)
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (room _))

/-- **The noisy tables** of Proposition 20.7. They are computed from the tree B, the shape of the circuits Γ and a
public string. They are secure wherever the pads, rows and quadratic generators on B are secure and the circuits are
hard. -/
theorem draws_tables : ∃ k c : ℕ, 0 < k ∧ ∀ {m : ℕ} {α : Type} {e : α → Unif.Tree} {B : α → Base Sig.ka m}
    {D M J p ℓ : α → ℕ} {Γ : α → Pass.Circuits (Sig.R + 2)} (lam : α → ℕ),
    k ≤ m → UBase e B → PTime e D → PTime e J → Pass.UCircuits e Γ →
    (∀ a, c * (D a + 1) ≤ (B a).u) →
    (∀ a, (M a + D a + 2) ^ (c * (D a + 1)) ≤ 2 ^ (B a).u ∧ (Γ a).Fits (M a) (D a)) →
    (∀ a, 30 * (c * (B a).u * (D a + 1) + 1) ≤ p a) → (∀ a, p a + ℓ a ≤ (B a).ω * (B a).u) →
    Nonempty (DrawnTables e (fun a => (B a).n) p ℓ J fun _ _ e' ψ =>
      (BaseLaws e' (fun a => B (ψ a)) k fun a => lam (ψ a)) ∧
        HardGates e' (fun a => Γ (ψ a)) fun a => 4 ^ (B (ψ a)).n) := by
  obtain ⟨k, _, hk, cells, system⟩ := Compression.exists_system_of_tools
  obtain ⟨b, labels⟩ := drawn_labels Sig.nR k 5
  obtain ⟨c, small, system⟩ := system b
  refine ⟨k, c, Nat.zero_lt_of_lt hk, fun {m α e B D M J p ℓ Γ} lam km h hD hJ hΓ shallow fits big room => ?_⟩
  have codes (a) := small (B a).u ((Nat.le_mul_of_pos_right c (Nat.succ_pos _)).trans (shallow a))
  have codes' (a) := small_mono (codes a) km
  -- The string holds a set system and reference labels. The test is that every short term has many coordinates, and
  -- is satisfied by one of the labels.
  have hC := uCodes_sig (b := Sig.ht) (k := k) h.halves
  obtain ⟨w₁, label, col, hw₁, hσ, rare₁⟩ := h.exists_drawn hC hJ.succ (hk.trans_le km)
  obtain ⟨w₂, ids, hw₂, hids, rare₂⟩ := labels hC h.shape.nodes h.u hJ.succ
  let σ (x : Σ a, V (w₁ a + w₂ a)) := Shape.system (B x.1).floor (label x.1 (left x.2)) (col x.1 (left x.2))
  let Q (x : Σ a, V (w₁ a + w₂ a)) := (σ x).Meets Sig.ka (10 * ((B x.1).ω * (B x.1).u)) ∧
    ∀ t : Finset (Lit (B x.1).τ.Node (Sig.codes Sig.ht k ((B x.1).u / 2))), NoClash t → #t ≤ Sig.nR →
      ∃ i, ∀ l ∈ t, l.Holds (ids x.1 (right x.2) i)
  have hσ' : USystem (ext e fun a => V (w₁ a + w₂ a)) σ := hσ⟪fun x => ⟨x.1, left x.2⟩⟫
  have hids' : PTime (ext e fun a => V (w₁ a + w₂ a)) fun x => ids x.1 (right x.2) := hids⟪fun x => ⟨x.1, right x.2⟩⟫
  have test : PDec (ext e fun a => V (w₁ a + w₂ a)) Q :=
    .and (hσ'.meets _ ((PTime.const 10).mulNat (h.ω.mulNat h.u)).weaken) (pdec_rich hσ'.lit hids' _)
  have rare (a) : Rare (J a) fun y : V (w₁ a + w₂ a) => ¬Q ⟨a, y⟩ := by
    have either := ((Rare.prod (X := V (w₂ a)) fun _ => rare₁ a (codes' a)).comp_equiv (Equiv.prodComm ..)).or
      (Rare.prod (X := V (w₁ a)) fun _ => rare₂ a (lt_of_lt_of_le (by decide) (B a).fit.chunk) (codes a).area cells
        (card_lit_lt (codes' a) (B a).fit.card_node (B a).fit.parts (B a).fit.chunk))
    exact (either.comp_equiv (Fin.appendEquiv ..).symm).mono fun y bad => not_and_or.1 bad
  -- The noise system of a string that has passed.
  have down : PTree (sub (ext e fun a => V (w₁ a + w₂ a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have h' := h.pull _ down
  obtain ⟨s, z, Z, C, coded, computed, saves, secure⟩ := system (l := fun x : {x // Q x} => (B x.1.1).ω * (B x.1.1).u)
    (p := fun x => c * (B x.1.1).u * (D x.1.1 + 1)) (M := fun x => M x.1.1) (lam := fun x => lam x.1.1)
    (Λ := fun x => shapeLevels (B x.1.1).floor (label x.1.1 (left x.1.2)) (col x.1.1 (left x.1.2))) (fun _ => rfl)
    h'.chunks (hσ'.pull _ ptree_sub) (h'.shape.uLevels _ _ h'.floor) h'.index h'.points.pbound (hD.pull _ down)
    h'.chunks hids'.restrict (hΓ.pull _ down)
    fun ⟨⟨a, x⟩, meets, rich⟩ => ⟨rfl, shallow a, (fits a).1, Nat.mul_le_mul_right _ (km.trans (B a).le),
      (B a).fit.card_node, (B a).fit.card_index, le_rfl, Nat.mul_pos Sig.ka.succ_pos (B a).τ.steps_pos, meets,
      (B a).fit.finrank_le (hk.trans_le (km.trans (B a).le)) (codes' a) meets, rich, (fits a).2⟩
  refine draws_tables_of_system (n := fun a => (B a).n) (q := fun a => c * (B a).u * (D a + 1))
    (l := fun a => (B a).ω * (B a).u) ⟨_, Q, hw₁.addNat hw₂, test, rare⟩ coded computed big
    (fun a => (Nat.add_le_add_right (big a) _).trans (room a)) saves fun γ _ e' ψ hψ ok => ?_
  obtain ⟨tree, cut⟩ := ok.1 .refl _ _ (hσ'.pull (fun x => (ψ x).1) hψ)
  exact secure ψ hψ tree (fun Φ Sr hΦ hSr short => cut (fun _ => rfl) _ _
    ((h'.pull ψ hψ).shape.uLevels _ _ (h'.pull ψ hψ).floor) (hΦ.pull ψ hψ) (hSr.pull ψ hψ)
    fun _ => ⟨short _, (codes _).chunk⟩) ok.2

end NoAdvice
