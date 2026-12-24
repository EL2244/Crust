import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.Parameters.FamiliesOfSizedTrees
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.IndependentFactors.RunningTime.OneBitStretchAtCut
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.TermsInRowWindows
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings

/-! # A generator from a public random string

The string determines a set system, which is tested for large intersections. One quadratic generator on its windows then
stretches its seed by one bit (Lemma 13.15(b)). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Schemes
open Filter Finset Notions Pke.Keys Pke.IndependentFactors Pke.Split Unif Time Pke.WeakPrfs.Lin

/-- The condition for security may be strengthened. -/
theorem HasGenerator.mono {α : Type} {e : α → Unif.Tree} {J L : α → ℕ} {ok ok' : α → Prop}
    (h : HasGenerator e J L ok) (i : ∀ a, ok' a → ok a) : HasGenerator e J L ok' :=
  let ⟨w, Q, N, c, G, hw, hQ, step, rare, secure⟩ := h
  ⟨w, Q, N, c, G, hw, hQ, step, rare, fun x o => secure x (i _ o)⟩

/-- **Hard data give a generator,** a form of part (ii) of Proposition 29.10. Every window of the quadratic generator
contains a term of at most 42 literals, and so has 10ωu coordinates. Since there are few windows, the seed is shorter
than a table. -/
theorem hasGenerator_of_hard_data {ka k m : ℕ} [NeZero k] (hka : 42 ≤ ka) (hk : ka * 5 < k)
    (cells : Sig.c₀ (2 * ka + 1) < k) (long : Sig.frameLen (2 * ka + 1) 24 ≤ k) (km : k ≤ m) {α : Type}
    {e : α → Unif.Tree} {B : α → Base ka m} {J L L' lam : α → ℕ} (h : UBase e B) (hJ : PTime e J)
    (wide : ∀ a, 2 * k + 2 ≤ (B a).u) (le : ∀ a, L a ≤ L' a) :
    HasGenerator e J L fun a => (B a).Laws k (lam a) (L' a) := by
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
    (fun x => (B x.1.1).fit.card_index.trans (by simpa using third x (i := 1) (by omega)))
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

end Pke.Schemes
