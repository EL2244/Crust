import BlockCiphers.SchemeSecurity.PadsAndRows.PseudorandomnessOfRows
import BlockCiphers.SchemeSecurity.PadsAndRows.TableEncryptionFromFormulas
import BlockCiphers.SchemeSecurity.Encryption.ExistenceOfSetSystems
import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorIsPseudorandom

/-! A pseudorandom function in NC¹ and a hard hint problem with small branching programs give pseudorandomness of
rows on every sufficiently small tree that has pads (`rows_of_holds`), and hence on the tree of a suitable `Plan`
(`exists_plan_rows`). The function serves to encrypt tables under labels (`carriesAll_of_inNC1`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys

variable {F : Notions.Family} {e : ℕ}

/-- When `u n = n ^ (1 - o(1))`, tables are carried using `2 ^ u n` gates per item. -/
theorem carriesAll_of_inNC1 (hF : InNC1 F) (he : 2 ≤ e) (A : ℕ) : ∃ K : ℕ, ∀ u : ℕ → ℕ, LowExp u 1 → ∀ᶠ n in atTop,
    ∀ {R V Car : Type} [Bits R] [Fintype V] [Fintype Car] (φ : R × (V → F2) → V → Pke.V (n ^ e)) (pair : Car → V × V)
      (s s' : ℕ) (ε : ℝ), len R ≤ 2 ^ n → Fintype.card V ≤ 2 ^ n → Fintype.card Car ≤ 2 ^ n → HasProgs φ (n ^ A) →
      Pseudorandom s ε (curryFamily F (n ^ e)) → 3 * s' + 2 ^ (K * n) ≤ s →
      CarriesAll φ (Fin n) Car pair (2 ^ u n * Fintype.card Car) (2 ^ (K * n)) s' (2 ^ (K * n) * ε) := by
  obtain ⟨_, t, α, K, hα, -, ht, carries⟩ := carries_of_inNC1 hF he A one_pos
  refine ⟨K, fun u hu => ?_⟩
  filter_upwards [carries, ht.eventually_le hu hα]
    with n carries le R V Car _ _ _ φ pair s s' ε hR hV hCar hφ prf hs win
  obtain ⟨w, item, gates, h⟩ := (carries φ win pair s s' ε hR hV hCar hφ prf hs).2
  exact ⟨w, item, gates.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos le)), h⟩

/-- On a tree satisfying the pad lemma, the laws of rows hold for `2 ^ u` hidden bits and `2 ^ (5 u)`
gate names. -/
theorem rows_of_holds (hF : InNC1 F) (he : 2 ≤ e) (A : ℕ) : ∃ K : ℕ, ∀ u : ℕ → ℕ, LowExp u 1 → ∀ᶠ n in atTop,
    ∀ {R V Jx : Type} [Bits R] [Fintype V] [Fintype Jx] (T : PadTree (Fin n)) (φ : R × (V → F2) → V → Pke.V (n ^ e))
      (v₀ : V) {idx s s' : ℕ} {ε : ℝ}, 4 * u n ≤ n → idx ≤ n → Fintype.card T.Node ≤ 2 ^ (2 * u n) →
      Fintype.card T.Leaf ≤ 2 ^ n → len R ≤ 2 ^ n → Fintype.card V ≤ 2 ^ u n → 2 ^ (5 * u n) ≤ Fintype.card Jx →
      Fintype.card Jx ≤ 2 ^ n → HasProgs φ (n ^ A) → Pseudorandom s ε (curryFamily F (n ^ e)) → ¬Solved φ v₀ s ε →
      T.Holds idx (2 ^ (7 * n)) s (2 ^ u n * ε) → 3 * s' + 2 ^ (K * n) ≤ s →
      ∀ (D Sg : Finset (Fin n)) (S : RowName T V Jx → Finset (Fin n)), Disjoint D Sg →
        (rows T V Jx D Sg S).Holds idx s' (2 ^ (K * n) * ε) := by
  obtain ⟨K, carries⟩ := carriesAll_of_inNC1 hF he A
  obtain ⟨k, law⟩ := rowStatement
  refine ⟨(K + 7) * (k + 1) + 1, fun u hu => ?_⟩
  filter_upwards [carries u hu, eventually_ge_atTop 3]
    with n carries hn R V Jx _ _ _ T φ v₀ idx s s' ε short hidx hNode hLeaf hR hV few hJx hφ prf hard pad hs D Sg S hD
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have nonneg : 0 ≤ ε := prf.nonneg
  have loss {i j : ℕ} (h : i ≤ j) : (2 : ℝ) ^ i * ε ≤ 2 ^ j * ε := by gcongr; exact one_le_two
  have item : Fintype.card (Item T V) ≤ 2 ^ (4 * u n) := by
    simp only [Fintype.card_prod]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hV hV) hNode).trans_eq (by ring)
  have hK : K * n ≤ (K + 7) * n := Nat.mul_le_mul_right n (K.le_add_right 7)
  have h7 : 7 * n ≤ (K + 7) * n := Nat.mul_le_mul_right n (Nat.le_add_left 7 K)
  have total : 3 * (2 ^ ((K + 7) * n)) ^ k + 2 ^ (K * n) ≤ 2 ^ (((K + 7) * (k + 1) + 1) * n) := by
    have := pow (show (K + 7) * n * k ≤ (K + 7) * (k + 1) * n by nlinarith)
    have := pow (show K * n ≤ (K + 7) * (k + 1) * n by nlinarith)
    have := pow (show (K + 7) * (k + 1) * n + 2 ≤ ((K + 7) * (k + 1) + 1) * n by nlinarith)
    rw [pow_add _ _ 2] at this
    rw [← pow_mul]
    omega
  have level : s' + (2 ^ ((K + 7) * n)) ^ k ≤ s := by
    have := (2 ^ (K * n)).zero_le
    omega
  have main := law T φ v₀ (Z := 2 ^ ((K + 7) * n)) (s := s' + (2 ^ ((K + 7) * n)) ^ k) (ε := 2 ^ ((K + 7) * n) * ε)
    (pad.mono (pow h7) level (loss (by omega)))
    ((carries φ _ s _ ε hR (hV.trans (pow (by omega))) (item.trans (pow short)) hφ prf (by omega)).mono
      (((Nat.mul_le_mul_left _ item).trans_eq (by ring)).trans few) (pow hK) le_rfl (loss hK))
    (fun h => hard (h.mono level (by simpa using loss (i := 0) (Nat.zero_le _))))
    (le_trans ?_ (pow h7)) le_rfl D Sg S hD
  · intro I _ hI E hE
    obtain ⟨Ω, _, _, a, mem, h⟩ := main I hI E hE
    refine ⟨Ω, inferInstance, inferInstance, a, mem, h.mono le_rfl ?_⟩
    push_cast
    rw [← mul_assoc, ← pow_succ, ← pow_mul]
    exact loss (by nlinarith)
  · replace item := item.trans (pow short)
    replace hNode := hNode.trans (pow (show _ ≤ n by omega))
    replace hV := hV.trans (pow (show _ ≤ n by omega))
    have hM : 8 ≤ 2 ^ n := pow (i := 3) hn
    have := pow hidx
    simp only [Fintype.card_sum, Fintype.card_prod (Item T V × Jx), Fintype.card_prod (Item T V), Fintype.card_prod V,
      Fintype.card_prod T.Leaf, Fintype.card_option, Fintype.card_fin, pow_mul' 2 7]
    generalize 2 ^ n = M at *
    monomial_bound hM

/-- For every choice of labels, columns and cuts, the laws of rows hold on the named tree. -/
theorem exists_plan_rows (hF : InNC1 F) (he : 2 ≤ e) (A : ℕ) : ∃ a K : ℕ, ∀ p : Keys.Plan, a ≤ p.a → 0 < p.k →
    ∀ᶠ n in atTop, ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n), ∀ d ≤ (p.system label col).last,
      ∀ {R V Jx : Type} [Bits R] [Fintype V] [Fintype Jx] (φ : R × (V → F2) → V → Pke.V (n ^ e)) (v₀ : V) {s s' : ℕ}
        {ε : ℝ}, len R ≤ 2 ^ n → Fintype.card V ≤ 2 ^ p.u n → 2 ^ (5 * p.u n) ≤ Fintype.card Jx →
        Fintype.card Jx ≤ 2 ^ n → HasProgs φ (n ^ A) → Pseudorandom s ε (curryFamily F (n ^ e)) → ¬Solved φ v₀ s ε →
        3 * s' + 2 ^ (K * n) ≤ s → ∀ D Sg S, Disjoint D Sg →
          (rows (p.padTree label col d (n ^ e)) V Jx D Sg S).Holds (4 * (p.k * p.u n)) s' (2 ^ (K * n) * ε) := by
  obtain ⟨a, holds⟩ := exists_plan_holds hF he
  obtain ⟨K, law⟩ := rows_of_holds hF he A
  refine ⟨a, K, fun p ha hk => ?_⟩
  filter_upwards [holds p ha hk, law p.u p.lowExp_u, p.eventually_fits]
    with n holds law h C label col d hd R V Jx _ _ _ φ v₀ s s' ε hR hV few hJx hφ prf hard hs
  have short := h.short
  have chunk : p.u n ≤ p.k * p.u n := Nat.le_mul_of_pos_left _ hk
  exact law _ φ v₀ (by omega) (by omega) (System.card_padTree_node _ h.card_node h.card_index ..)
    ((System.card_padTree_leaf ..).trans (h.card_node.trans (Nat.pow_le_pow_right two_pos (by omega)))) hR hV few hJx
    hφ prf hard (holds label col d hd s ε prf) hs

end Pke.IndependentFactors
