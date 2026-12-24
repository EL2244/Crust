import NearLinearGoldreich.Scheme.Drawing
import NearLinearGoldreich.Scheme.Pads
import ThreeXors.GeneralTheorem.Parameters.ConstantsAtOneScale

/-! # A generator at one scale (Corollary 12.6 (ii))

On a set system with large intersections, the generator family of Three XORs contains a map that stretches by one bit
and has branching programs of constant size (`exists_uStep_of_cutLaw`). -/
noncomputable section
namespace NearLinearGoldreich.Scheme
open Filter Finset Pke Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Time Pke.Split Pke.Unif
  Pke.WeakPrfs Pke.WeakPrfs.Lin
open Pke.Schemes (HasGenerator imp_ex)

variable {α : Type} {e : α → Unif.Tree}

theorem generator_of_tools {κ c g m k : ℕ} [NeZero k] (hκ : 42 ≤ κ) (hk : κ * 5 < k) (cells : Sig.c₀ (2 * κ + 1) < k)
    (long : Sig.frameLen (2 * κ + 1) 24 ≤ k) (large : 2 * k ≤ m) {B : α → Scale κ c g m} {J : α → ℕ} (L lam : α → ℕ)
    (h : Computed e B) (hJ : PTime e J) : HasGenerator e J L fun a => (B a).Tools k (lam a) (L a) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have km : k ≤ m := by omega
  have wide (a) : m + 2 ≤ (B a).z ^ 4 := (B a).le_pow (by decide)
  -- Draw the set system, and test it.
  obtain ⟨w, label, col, hw, hσ, rare⟩ := h.exists_drawn (uCodes_sig (b := 2 * κ + 1) (k := k) h.halves) hJ (hk.trans_le km)
  have few (a) : k ≤ 2 ^ ((B a).z ^ 4 / 2) := le_trans (by have := wide a; omega) Nat.lt_two_pow_self.le
  have codes (a) : (Sig.codes (2 * κ + 1) k ((B a).z ^ 4 / 2)).Small m 1 ((B a).z ^ 4) :=
    Sig.small_codes km (cells.trans_le km) (Nat.div_le_self ..) ((Nat.mul_le_mul_right _ (cells.le.trans
      (few a))).trans ((pow_add ..).ge.trans (pow (by omega))))
  let Q (x : Σ a, V (w a)) := (Shape.system (B x.1).segment (label x.1 x.2) (col x.1 x.2)).Meets κ (10 * (B x.1).z ^ 6)
  have down : PTree (sub (ext e fun a => V (w a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have h' := h.pull _ down
  -- Give names to the nodes, the products, the hidden bits and the gates.
  have names (x : {x // Q x}) {i i' : ℕ} (h : 3 * i ≤ i') : 2 ^ (i * (B x.1.1).z ^ 4) ≤ 2 ^ (i' * ((B x.1.1).z ^ 4 / 2)) :=
    pow (le_trans (Nat.mul_le_mul_left i (by have := wide x.1.1; omega))
      ((mul_assoc i 3 _).ge.trans (Nat.mul_le_mul_right _ (mul_comm i 3 ▸ h))))
  obtain ⟨Φ, hΦ, frame⟩ := exists_uframe_sig (b := 2 * κ + 1) (k := k) (m := 24) (by omega)
    ((h'.z.powConst 4).divNat (.const 2)) h'.halves h'.tree.nodes (.fin h'.chunks) (.fin h'.chunks) (.fin (h'.chunks.two_pow_mul 8))
    (fun x => (B x.1.1).card_node.trans (by simpa using names x (i := 1) le_rfl))
    (fun x => by simpa using names x (i := 1) (by omega)) (fun x => by simpa using names x (i := 1) (by omega))
    (fun x => by simpa using names x (i := 8) le_rfl) long fun x => few _
  have len (x) : (Φ x).len ≤ k := (frame x).2.2.2.trans_le long
  obtain ⟨N, size, G, step, safe⟩ := exists_uStep_of_cutLaw
    ((uSources_sig h'.halves (.const false) (.const false)).cutWindows hΦ (hσ.pull _ ptree_sub)
      (h'.tree.uLevels _ _ h'.segment) (fun x => lam x.1.1) fun _ => rfl) (h'.z.powConst g) h'.points.pbound
    (.const (β := Sig.Ow _) none) (.lam (f := fun x _ => (Φ x).tag true) (.const (Fin k)) (hΦ.tag.app _ _ (.const true)).weaken)
  refine ⟨w, Q, N, size, G, hw, hσ.meets _ ((PTime.const 10).mulNat (h.z.powConst 6)).weaken, step, fun a => rare a (codes a),
    fun ⟨⟨a, y⟩, meets⟩ tools => ?_⟩
  have high := (B a).mul_le km
  have pos : (B a).z ^ 4 ≤ k * (B a).z ^ 4 := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hk)
  have := wide a
  refine safe ⟨⟨a, y⟩, meets⟩ _ ((B a).z ^ 4 + k * (B a).z ^ 4) (10 * (B a).z ^ 6) ?_ (by omega) hκ meets _ _
    ((tools _ _).2 _ _ _ (len _) (codes a).chunk)
  have types := Quad.card_ty_le (2 * κ + 1)
  have big := long.trans (few a)
  have := Nat.lt_two_pow_self (n := 2 * κ + 1)
  rw [Fintype.card_fun, Fintype.card_fin (Φ _).len, pow_add]
  exact Nat.mul_le_mul (le_trans (by unfold Sig.frameLen at big; omega) (pow (Nat.div_le_self _ 2)))
    ((pow_le_pow_mul (codes a).chunk _).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (len _)))))

theorem large_κ : 42 ≤ Sig.ka := by have := Sig.le_nB; unfold Sig.ka; omega

/-- **Corollary 12.6 (ii).** Almost every public string gives a generator, which is pseudorandom if the three conditions
hold. -/
theorem generator : ∃ K : ℕ, ∀ {c g m : ℕ} {α : Type} {e : α → Unif.Tree} {B : α → Scale Sig.ka c g m} {J : α → ℕ} (L : α → ℕ),
    K ≤ m → Computed e B → PTime e J → HasGenerator e J L fun a => K * (B a).z ^ g ≤ L a ∧ Conditions c g (B a).z (10 * L a) := by
  obtain ⟨k, hk⟩ : ∃ k, Sig.ka * 5 + Sig.c₀ (2 * Sig.ka + 1) + Sig.frameLen (2 * Sig.ka + 1) 24 < k := ⟨_, Nat.lt_succ_self _⟩
  have : NeZero k := ⟨(Nat.zero_lt_of_lt hk).ne'⟩
  obtain ⟨K, tools⟩ := tools_of_conditions
  refine ⟨K + 2 * k, fun {c g m α e B J} L large h hJ => ?_⟩
  choose lam tools using fun a => imp_ex 0 (p := (K + 2 * k) * (B a).z ^ g ≤ L a ∧ Conditions c g (B a).z (10 * L a))
    fun ⟨high, holds⟩ => tools (B a) (Nat.zero_lt_of_lt hk) (by omega) (by omega) (by rw [add_mul] at high; omega) holds
  exact (generator_of_tools (k := k) large_κ (by omega) (by omega) (by omega) (by omega) L lam h hJ).mono tools

end NearLinearGoldreich.Scheme
