import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
/-! Arithmetic and counting. Openings are taken as already identified
(clean calls); s j is the sum ENTERING group j, so s (j+1) = sigma_j and s 0 = sigma_(c-1) = s c. -/
open Finset
namespace Seat
def Q : ℤ := 2^64
/-- the ring condition of the action, for all groups -/
def Ring (c : ℕ) (s net : ℕ → ℤ) (vb w : ℤ) : Prop :=
  (∀ j < c, s (j+1) ≡ s j + net j - (if j = 0 then vb else 0) - (if j + 1 = c then w else 0) [ZMOD Q]) ∧ s c = s 0
def put (s : ℕ → ℤ) (vb : ℤ) (l h : ℕ) : ℤ := (s h - s l + (if l = 0 then vb else 0)) % Q
theorem tele {c s net vb w} (R : Ring c s net vb w) (l h : ℕ) (hl : l < h) (hc : h < c) :
    s h - s l + (if l = 0 then vb else 0) ≡ ∑ j ∈ Ico l h, net j [ZMOD Q] := by
  induction h, hl using Nat.le_induction with
  | base =>
    have := R.1 l (by omega)
    rw [if_neg (by omega : ¬ l + 1 = c)] at this
    simp only [Nat.succ_eq_add_one, Nat.Ico_succ_singleton, sum_singleton]
    have h2 := (this.sub_right (s l)).add_right (if l = 0 then vb else 0)
    refine h2.trans (by rw [show s l + net l - (if l = 0 then vb else 0) - 0 - s l + (if l = 0 then vb else 0) = net l by ring])
  | succ h hh ih =>
    have a := R.1 h (by omega)
    rw [if_neg (by omega : ¬ h = 0), if_neg (by omega : ¬ h + 1 = c)] at a
    rw [sum_Ico_succ_top (by omega)]
    have b := (ih (by omega)).add_right (net h)
    have h2 := (a.sub_right (s l)).add_right (if l = 0 then vb else 0)
    refine h2.trans ?_
    rw [show s h + net h - 0 - 0 - s l + (if l = 0 then vb else 0) = s h - s l + (if l = 0 then vb else 0) + net h by ring]
    exact b
/-- One unsigned comparison makes a guest's put its true, nonnegative net. A = nr*MAX, B = |K|*MAX -/
theorem put_true {c s net vb w} (R : Ring c s net vb w) (l h : ℕ) (hl : l < h) (hc : h < c) (A B vK : ℤ)
    (hN : |∑ j ∈ Ico l h, net j| ≤ A) (hK : vK ≤ B) (hB : 0 ≤ B) (hAB : A + B < Q) (t : put s vb l h ≤ vK) :
    put s vb l h = ∑ j ∈ Ico l h, net j ∧ 0 ≤ put s vb l h := by
  have e : put s vb l h = (∑ j ∈ Ico l h, net j) % Q := tele R l h hl hc
  rw [abs_le] at hN
  generalize ∑ j ∈ Ico l h, net j = N at *
  rw [e] at t ⊢; unfold Q at *; omega
/-- the sum test gives the single tests, and any set of ranges is covered by v(K) -/
theorem cover (G U : Finset ℕ) (p : ℕ → ℤ) (vK : ℤ) (hp : ∀ r ∈ G, 0 ≤ p r) (hU : U ⊆ G) (t : ∑ r ∈ G, p r ≤ vK) :
    ∑ r ∈ U, p r ≤ vK ∧ ∑ r ∈ U, p r + (vK - ∑ r ∈ G, p r) ≤ vK ∧ 0 ≤ vK - ∑ r ∈ G, p r := by
  have := sum_le_sum_of_subset_of_nonneg hU (fun r h _ => hp r h)
  omega
/-- tiles: cuts b 0 = 0 <= .. <= b k; guests' nets add up to the net below the holder -/
theorem tiles (b : ℕ → ℕ) (net : ℕ → ℤ) (h0 : b 0 = 0) (k : ℕ) (m : ∀ r < k, b r ≤ b (r+1)) :
    ∑ r ∈ range k, ∑ j ∈ Ico (b r) (b (r+1)), net j = ∑ j ∈ Ico 0 (b k), net j := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [sum_range_succ, ih (fun r hr => m r (by omega)), sum_Ico_consecutive _ (Nat.zero_le _) (m k (by omega))]
/-- Holder: inputs + vin = private + put + w + payouts + surplus, given the ring's balance -/
theorem holder (c L : ℕ) (hL : L ≤ c) (net : ℕ → ℤ) (vb w got inp priv vK vin pay sur : ℤ)
    (bal : ∑ j ∈ Ico 0 c, net j - w = vb) (hg : got = ∑ j ∈ Ico 0 L, net j)
    (hh : ∑ j ∈ Ico L c, net j = inp - priv - vK) (hs : vin + vb = pay + sur) :
    inp + vin = priv + (vK - got) + w + pay + sur := by
  rw [← sum_Ico_consecutive _ (Nat.zero_le _) hL] at bal; omega
/-- Ranges 0..k, holder k; the rule for a run on range r under vr -/
def SeatRule {W} (k : ℕ) (z : ℕ → W) (mark : W → ℕ → W) (vr : W) (r : ℕ) : Prop := r ≤ k ∧ ∀ g < k, (z g = mark vr g ↔ g = r)
theorem one_seat {W} {k z} {mark : W → ℕ → W} {vr r r'} (a : SeatRule k z mark vr r) (b : SeatRule k z mark vr r') : r = r' := by
  by_cases h : r < k
  · exact (b.2 r h).1 ((a.2 r h).2 rfl)
  · by_cases h' : r' < k
    · exact ((a.2 r' h').1 ((b.2 r' h').2 rfl)).symm
    · have := a.1; have := b.1; omega
/-- Ids used at (height, index): output ids are single-use, draws sit at their own height, one a block -/
theorem ids_once {I} (use : ℕ × ℕ → Option (I ⊕ ℕ × ℕ)) (outs : ∀ p q i, use p = some (.inl i) → use q = some (.inl i) → p = q)
    (ht : ∀ p h, use p = some (.inr h) → p.1 = h.1)
    (one : ∀ p q h h', p.1 = q.1 → use p = some (.inr h) → use q = some (.inr h') → p = q)
    (p q x) (a : use p = some x) (b : use q = some x) : p = q := by
  cases x with
  | inl i => exact outs p q i a b
  | inr h => exact one p q h h ((ht p h a).trans (ht q h b).symm) a b
/-- funding at block ends: T open outputs, P pool counter; other parts spend vin, pay out, mint, leave surplus;
    their bundles have total vb, fee; the draw has vbal = -a, fee 0; sub the block's issuance.
    The coinbase takes at most what it may; T + P grows by at most sub, and by exactly sub if it takes all. -/
theorem funding (T P vin out mint sur vb fee a cbo cbm sub : ℤ) (parts : vin + vb = out + mint + sur)
    (close : cbo + cbm + a ≤ sub + fee + sur) :
    (T - vin + out + cbo) + (P - (vb + fee + (-a)) + mint + cbm) ≤ T + P + sub ∧
    (cbo + cbm + a = sub + fee + sur → (T - vin + out + cbo) + (P - (vb + fee + (-a)) + mint + cbm) = T + P + sub) := by omega
end Seat
#print axioms Seat.tele
#print axioms Seat.put_true
#print axioms Seat.cover
#print axioms Seat.tiles
#print axioms Seat.holder
#print axioms Seat.one_seat
#print axioms Seat.ids_once
#print axioms Seat.funding
