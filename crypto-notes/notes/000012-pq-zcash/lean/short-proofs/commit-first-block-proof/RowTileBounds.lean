import FastBlockTerms
import IidPinRowCertificate
/-! Faster forms of Row.tabs and Row.blk: no expanded table values; tiles of terms bounded by exponents. -/
open Finset
/-- a long hexadecimal string as a literal (elaboration only) -/
elab "hex% " s:str : term => do
  let a := s.getString.toUTF8
  let mut l : Array Nat := a.data.map fun c => if c < 58 then c.toNat - 48 else c.toNat - 87
  l := l.reverse
  let mut w := 4
  for _ in [0:40] do
    if l.size > 1 then
      l := .ofFn (n := (l.size + 1) / 2) fun i => l[2 * i.1]! + l.getD (2 * i.1 + 1) 0 <<< w
      w := 2 * w
  return Lean.mkRawNatLit l[0]!
namespace SampledLists.Row
variable (r : Row)
/-- entries i, i + 1 of T: exponents rise, and tv i * c ≤ tv (i+1) * d (up) or ≥ -/
def stp (T i c d : ℕ) (up : Bool) : Bool := Nat.ble (te T i) (te T (i + 1)) && Bool.rec
  (Nat.ble (tm T (i + 1) * 2 ^ (te T (i + 1) - te T i) * d) (tm T i * c)) (Nat.ble (tm T i * c) (tm T (i + 1) * 2 ^ (te T (i + 1) - te T i) * d)) up
def tabF (i : ℕ) : Bool := stp r.FU i (i + 1) 1 true && (stp r.FL i (i + 1) 1 false && (Nat.ble 1 (tm r.FL (i + 1)) &&
  (stp r.CN i (r.n - i) (i + 1) true && stp r.NU i r.n (i + 1) true)))
lemma stp_ok {T i c d u} (h : stp T i c d u = true) : te T i ≤ te T (i + 1) ∧
    if u then tv T i * c ≤ tv T (i + 1) * d else tv T (i + 1) * d ≤ tv T i * c := by
  rw [stp, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h.1
  refine ⟨h.1, ?_⟩
  have h := h.2
  rw [e, Nat.add_sub_cancel_left] at h
  rw [tv, tv, e, pow_add]
  cases u <;> exact le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right (2 ^ te T i) (Nat.le_of_ble_eq_true h)).trans_eq (by ring))
def Mono : Prop := ∀ T ∈ [r.FU, r.FL, r.CN, r.NU], ∀ j ≤ r.a, ∀ i ≤ j, te T i ≤ te T j
lemma allN_of {f} : ∀ n, (∀ i < n, f i = true) → allN f n = true
  | 0, _ => rfl
  | n + 1, h => show (f n && allN f n) = true by rw [h n (by omega), allN_of n fun i k => h i (by omega)]; rfl
theorem tabs_of (h0 : 1 ≤ tv r.FU 0 ∧ tv r.FL 0 = 1 ∧ 1 ≤ tv r.CN 0 ∧ 1 ≤ tv r.NU 0) (h : allN r.tabF r.a = true) :
    r.tabs = true ∧ r.Mono := by
  have h := allN_spec h
  simp only [tabF, Bool.and_eq_true] at h
  refine ⟨?_, fun T m j hj i hi => ?_⟩
  · rw [tabs, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h0, allN_of _ fun i k => ?_⟩
    obtain ⟨a, b, c, d, e⟩ := h i k
    simp only [Bool.and_eq_true, Nat.ble_eq] at c ⊢
    exact ⟨by simpa using (stp_ok a).2, by simpa using (stp_ok b).2, c, (stp_ok d).2, (stp_ok e).2⟩
  · induction hi with
    | refl => rfl
    | @step j _ ih =>
      obtain ⟨a, b, -, d, e⟩ := h j hj
      refine (ih (by omega)).trans ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      exacts [(stp_ok a).1, (stp_ok b).1, (stp_ok d).1, (stp_ok e).1]
lemma up_th {x y p q k θ : ℕ} (h : x < 2 ^ k) (hk : k ≤ 400) (e : p + k ≤ q + θ) : up x y p q ≤ 2 ^ θ := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simpa [up] using Nat.one_le_two_pow
  refine (Nat.div_lt_iff_lt_mul (by positivity)).2 ((Nat.mul_lt_mul_of_pos_right h (by positivity)).trans_le ?_)
  rw [mul_left_comm, ← pow_add, ← pow_add]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_mul_of_pos_left _ hy)
/-- all terms with σ ≤ σ' ≤ σ1, u ≤ u' ≤ u1 are at most 2^θ -/
def low (θ σ σ1 u u1 : ℕ) : Bool := fc (r.κ + min (2 * σ1 + 1) (r.a - r.κ - u)) (fun y =>
  fc (te r.CN y + te r.FU y + te r.FU (r.a - r.κ - u - (2 * σ + 1)) + r.L * (2 * σ1 + 1 - (r.a - r.κ - u1))) fun P =>
  fc (te r.FL (r.a - u1) + r.S + θ) fun Q => min (P + 192 - (Q + r.lτ)) (P + te r.NU u1 + 256 - (Q + r.L * r.η * (σ + u)))) == 0
lemma low_ok (M : r.Mono) (ka : r.κ ≤ r.a) {θ σ σ1 u u1 s v} (h : r.low θ σ σ1 u u1 = true) (h1 : σ ≤ s ∧ s ≤ σ1) (h2 : u ≤ v ∧ v ≤ u1)
    (h3 : u1 ≤ r.a) : r.term s v ≤ 2 ^ θ := by
  have t : ∀ T i, tm T i < 2 ^ 64 := fun T i => Nat.mod_lt _ (by positivity)
  have t3 : ∀ a b c d e f, tm a b * tm c d * tm e f < 2 ^ 192 := fun _ _ _ _ _ _ =>
    (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (t _ _) (t _ _)) (t _ _)).trans_eq (by norm_num)
  simp only [low, fc_eq, beq_iff_eq] at h
  have a1 := M r.CN (by simp) (r.κ + min (2 * σ1 + 1) (r.a - r.κ - u)) (by omega) (r.κ + r.mm s v) (by unfold mm; omega)
  have a2 := M r.FU (by simp) (r.κ + min (2 * σ1 + 1) (r.a - r.κ - u)) (by omega) (r.κ + r.mm s v) (by unfold mm; omega)
  have a3 := M r.FU (by simp) (r.a - r.κ - u - (2 * σ + 1)) (by omega) (r.a - v - (r.κ + r.mm s v)) (by unfold mm; omega)
  have a4 := Nat.mul_le_mul_left r.L (show 2 * s + 1 - r.mm s v ≤ 2 * σ1 + 1 - (r.a - r.κ - u1) by unfold mm; omega)
  have a5 := M r.FL (by simp) (r.a - v) (by omega) (r.a - u1) (by omega)
  have a6 := M r.NU (by simp) u1 h3 v h2.2
  have a7 := Nat.mul_le_mul_left (r.L * r.η) (show σ + u ≤ s + v by omega)
  simp only [term, fc_eq]
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact (min_le_left _ _).trans (up_th (k := 192) (by rw [mul_one]; exact t3 ..) (by omega) (by omega))
  · exact (min_le_right _ _).trans (up_th (k := 256) ((Nat.mul_lt_mul'' (t3 ..) (t _ _)).trans_eq (by norm_num)) (by omega) (by omega))
def box (σ h u w : ℕ) : ℕ := sumN (fun i => sumN (fun j => if σ + i + (u + j) < r.t0 then r.term (σ + i) (u + j) else 0) w) h
def tile (θ f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec r.box (fun _ k σ h u w => fc σ fun σ => fc h fun h => fc u fun u => fc w fun w =>
  Bool.rec (Bool.rec (Bool.rec (Bool.rec (k σ (h / 2) u w + k (σ + h / 2) (h - h / 2) u w) (k σ h u (w / 2) + k σ h (u + w / 2) (w - w / 2)) (Nat.ble h w))
    (r.box σ h u w) (Nat.ble (h * w) 1)) (h * (w * 2 ^ θ)) (r.low θ σ (σ + h - 1) u (u + w - 1))) 0 (Nat.ble r.t0 (σ + u))) f
lemma tile_ok (M : r.Mono) (ka : r.κ ≤ r.a) (θ) : ∀ f σ h u w, u + w ≤ r.a → r.box σ h u w ≤ r.tile θ f σ h u w
  | 0, _, _, _, _, _ => le_rfl
  | f + 1, σ, h, u, w, e => by
    have ih := tile_ok M ka θ f
    rw [tile] at ih ⊢
    simp only [fc_eq] at ih ⊢
    cases c1 : Nat.ble r.t0 (σ + u)
    swap
    · have := Nat.le_of_ble_eq_true c1
      simp only [box, sumN_eq]
      exact le_of_eq (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (by omega))
    cases c2 : r.low θ σ (σ + h - 1) u (u + w - 1)
    swap
    · simp only [box, sumN_eq]
      refine (sum_le_card_nsmul _ _ _ fun i hi => (sum_le_card_nsmul _ _ (2 ^ θ) fun j hj => ?_)).trans (by simp)
      have := mem_range.1 hi; have := mem_range.1 hj
      split; exacts [r.low_ok M ka c2 (by omega) (by omega) (by omega), Nat.zero_le _]
    cases Nat.ble (h * w) 1
    swap; · exact le_rfl
    cases Nat.ble h w
    · refine le_trans (le_of_eq ?_) (add_le_add (ih _ _ _ _ e) (ih _ _ _ _ e))
      simp only [box, sumN_eq, add_assoc σ (h / 2)]
      rw [← sum_range_add fun i => ∑ j ∈ range w, if σ + i + (u + j) < r.t0 then r.term (σ + i) (u + j) else 0,
        show h / 2 + (h - h / 2) = h by omega]
    · refine le_trans (le_of_eq ?_) (add_le_add (ih _ _ _ _ (by omega)) (ih _ _ _ _ (by omega)))
      simp only [box, sumN_eq, add_assoc u (w / 2), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_range_add fun j => if σ + i + (u + j) < r.t0 then r.term (σ + i) (u + j) else 0, show w / 2 + (w - w / 2) = w by omega]
/-- θ = the exponent of RH b, plus 16 unless it is 0 -/
def blkT (b : ℕ) : Bool := Nat.ble (fc (te r.RH b + min (te r.RH b) 1 * 16) fun θ => r.tile θ 40 (r.g * b) r.g 0 r.t0) (tv r.RH b)
theorem okT {θ e} (h0 : 1 ≤ tv r.FU 0 ∧ tv r.FL 0 = 1 ∧ 1 ≤ tv r.CN 0 ∧ 1 ≤ tv r.NU 0) (h : allN r.tabF r.a = true)
    (hb : allN r.blkT r.nb = true) (hf : r.finSharp θ e) : r.OKSharp θ e := by
  obtain ⟨a, M⟩ := r.tabs_of h0 h
  have k := hf.1.2.2.2.1
  refine r.okSharp _ _ a (fun b l => ?_) hf
  have := allN_spec hb b l
  simp only [blkT, blk, fc_eq, Nat.ble_eq] at this ⊢
  refine le_trans (le_of_eq ?_) ((r.tile_ok M (by omega) _ _ _ _ _ _ (by omega)).trans this)
  simp only [box, sumN_eq, zero_add, ← sum_filter]
  exact sum_congr rfl fun i _ => sum_congr (by ext j; simp; omega) fun _ _ => rfl
end SampledLists.Row
#print axioms SampledLists.Row.okT
