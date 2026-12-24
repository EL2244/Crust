import SharpSplitPackedRows
import SharpSplitRowCertificate
import Support.PinInduction
import Support.PackedStepBound
import BlockFoldMonic
import PinRowChecker
import BackEndCommonLemmas

/-! The pin classes: ξ_j = ρ_j + u1 (low_wj(Tr ρ_j) + om(j)), j = 1..p, from raw coins. -/
open Finset Module
namespace SampledLists
/-- wj for j = 1..p, with b = bit length of p -/
def wj (p b j : ℕ) : ℕ := if j < 2 ^ (b - 1) ∧ p < j + 2 ^ (b - 1) then b - 1 else b

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype K] {L : ℕ}
  (bs : F ≃+ (Fin L → ZMod 2))
def low (w : ℕ) : F →+ F where
  toFun a := bs.symm fun i => if i.1 < w then bs a i else 0
  map_zero' := by simp [← Pi.zero_def]
  map_add' a b := by
    rw [← map_add]; congr 1; funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> simp
def omj (j : ℕ) : F := bs.symm fun i => if j.testBit i then 1 else 0
lemma low_eq {w j : ℕ} (h : j < 2 ^ w) {a : F} :
    low bs w a = omj bs j ↔ ∀ i : Fin L, i.1 < w → bs a i = if j.testBit i then 1 else 0 := by
  refine bs.symm.injective.eq_iff.trans (funext_iff.trans (forall_congr' fun i => ?_))
  by_cases c : i.1 < w
  · simp [c]
  · simp [c, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]
lemma low_low (w : ℕ) (a : F) : low bs w (low bs w a) = low bs w a := by
  refine congrArg bs.symm (funext fun i => ?_)
  by_cases c : i.1 < w <;> simp [low, c]
lemma low_om {w j : ℕ} (h : j < 2 ^ w) : low bs w (omj bs j) = omj bs j :=
  (low_eq bs h).2 fun i _ => by simp [omj]
open Classical in
lemma cls_card {w j : ℕ} (h : j < 2 ^ w) (hw : w ≤ L) :
    (univ.filter fun c => low bs w c = omj bs j).card = 2 ^ (L - w) := by
  rw [card_equiv bs.toEquiv (t := Fintype.piFinset fun i : Fin L =>
    if i.1 < w then {if j.testBit i then 1 else 0} else univ) fun a => by
      simp only [mem_filter, mem_univ, true_and, low_eq bs h, Fintype.mem_piFinset]
      exact forall_congr' fun i => by by_cases c : i.1 < w <;> simp [c], Fintype.card_piFinset]
  simp only [apply_ite card, card_singleton, card_univ, ZMod.card, prod_ite, prod_const, one_pow, one_mul]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin L))) fun i => i.1 < w
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at this
  omega
lemma bits_mod {w j j' : ℕ} (hw : w ≤ L) (h : ∀ i : Fin L, i.1 < w →
    (if j.testBit i then 1 else 0 : ZMod 2) = if j'.testBit i then 1 else 0) : j % 2 ^ w = j' % 2 ^ w :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases c : i < w
    · have := h ⟨i, by omega⟩ c
      simp only [Nat.testBit_mod_two_pow, c, decide_true, Bool.true_and]
      revert this; cases j.testBit i <;> cases j'.testBit i <;> simp
    · simp [c]

variable {p b : ℕ} (hp : p < 2 ^ b)
include hp
lemma wj_lt (j : Fin p) : j.1 + 1 < 2 ^ wj p b (j + 1) := by
  unfold wj; split_ifs with c; exacts [c.1, by have := j.2; omega]
lemma wj_free {j j' : Fin p} (h : (j.1 + 1) % 2 ^ wj p b (j + 1) = (j'.1 + 1) % 2 ^ wj p b (j + 1)) : j = j' := by
  rw [Nat.mod_eq_of_lt (wj_lt hp j)] at h
  have := j'.2
  unfold wj at h
  split_ifs at h with c
  · have e := Nat.mod_add_div (j'.1 + 1) (2 ^ (b - 1))
    rcases z : (j'.1 + 1) / 2 ^ (b - 1) with _ | k <;> rw [z] at e
    · exact Fin.ext (by omega)
    · rw [mul_add] at e; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h; exact Fin.ext (by omega)

open Classical in
/-- everything the row certificates ask of the classes -/
theorem classes_ok [CharP F 2] {c : ℕ} (hb : b ≤ L) (hK : finrank F K = 2 ^ c) :
    let A := fun j : Fin p => tcl K (univ.filter fun a => low bs (wj p b (j + 1)) a = omj bs (j + 1))
    (Pairwise fun j j' => Disjoint (A j) (A j')) ∧ (∀ ξ : Fin p → K, (∀ j, ξ j ∈ A j) → Sep F ξ (2 ^ c)) ∧
    Fintype.card F = 2 ^ L ∧ ∀ j, (A j).card = 2 ^ (L * 2 ^ c - wj p b (j + 1)) := by
  intro A
  have wl : ∀ j, wj p b j ≤ L := fun j => by unfold wj; split_ifs <;> omega
  have cF : Fintype.card F = 2 ^ L := by rw [Fintype.card_congr bs.toEquiv]; simp
  have d : Pairwise fun j j' : Fin p => Disjoint
      (univ.filter fun a => low bs (wj p b (j + 1)) a = omj bs (j + 1))
      (univ.filter fun a => low bs (wj p b (j' + 1)) a = omj bs (j' + 1)) := fun j j' n =>
    disjoint_left.2 fun a h h' => by
      have h := (low_eq bs (wj_lt hp j)).1 (mem_filter.1 h).2
      have h' := (low_eq bs (wj_lt hp j')).1 (mem_filter.1 h').2
      rcases le_total (wj p b (j + 1)) (wj p b (j' + 1)) with e | e
      · exact n (wj_free hp (bits_mod (wl _) fun i k => (h i k).symm.trans (h' i (by omega))))
      · exact n (wj_free hp (bits_mod (wl _) fun i k => (h' i k).symm.trans (h i (by omega)))).symm
  refine ⟨tcl_disj d, tcl_sep hK d fun j h => ?_, cF, fun j => ?_⟩
  · have := bits_mod (j := 0) (wl _) fun i k => Eq.trans (by simp)
      ((low_eq bs (wj_lt hp j)).1 (mem_filter.1 h).2 i k)
    rw [Nat.mod_eq_of_lt (wj_lt hp j)] at this
    simp at this
  · have := wl (j + 1)
    have e : L ≤ L * 2 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
    rw [tcl_card, cls_card bs (wj_lt hp j) (wl _), Module.card_eq_pow_finrank (K := F) (V := K), hK, cF,
      ← pow_mul, Nat.pow_div e two_pos, ← pow_add]
    congr 1; omega

omit hp in
/-- The final conclusion for the pins as the verifier draws them: p pairs (ρ_j, a_j) uniform in K² -/
def RawCoins (n k a L c η w l0 l1 D' s0 p b : ℕ) : Prop :=
  ∀ (F ι R K : Type) [Field F] [Fintype F] [CharP F 2] [Fintype ι] [DecidableEq ι] [Fintype R]
    [Field K] [Algebra F K] [Fintype K] (bs : F ≃+ (Fin L → ZMod 2)) (u1 : K) (e : R → ℕ) (be : R → K),
    finrank F K = 2 ^ c → Algebra.trace F K u1 = 1 → Fintype.card ι = n → (∀ i, e i < w) →
    (∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) → ∀ (x : ι → F) (v : ι → R → F),
    PinOK (Fin η → F) (fun (ω : Fin p → K × K) j => (ω j).1 -
        (low bs (wj p b (j + 1)) (Algebra.trace F K (ω j).1) - omj bs (j + 1)) • u1)
      (fun ω j i => (ω j).2 ^ e i * be i) x v (k - 1) a D' s0 (1 / 2 ^ l0) (1 / 2 ^ l1)

omit hp in
theorem CertP.rawCoins {n k a L D η w l0 l1 D' s0 p lp tot c1 g1 g2 : ℕ} (c b : ℕ)
    (H : CertP n k a L D η w l0 l1 D' s0 p lp tot c1 g1 g2)
    (h : D = 2 ^ c ∧ p < 2 ^ b ∧ b ≤ L ∧ sumN (fun j => 2 ^ (L * D - wj p b (j + 1))) p ≤ tot ∧
      lp ≤ sumN (fun j => L * D - wj p b (j + 1)) p ∧
      sumN (fun j => if g1 ≤ L * D - wj p b (j + 1) then 1 else 0) p = c1 ∧ g2 + b ≤ L * D) :
    RawCoins n k a L c η w l0 l1 D' s0 p b := by
  obtain ⟨rfl, h1, h2, h3, h4, h5, h6⟩ := h
  intro F ι R K _ _ _ _ _ _ _ _ _ bs u1 e be hK hu hn he hb x v
  obtain ⟨a1, a2, a3, a4⟩ := classes_ok bs h1 h2 hK
  simp only [sumN_eq, Finset.sum_range] at h3 h4 h5
  have B := Bal.pi fun j : Fin p => (pinMap_bal _ (low_low bs _) hu (low_om bs (wj_lt h1 j))).prod (α := K)
  have := fun z1 z2 z3 => (H F ι R K e be _ (univ.filter fun j : Fin p => g1 ≤ L * 2 ^ c - wj p b (j + 1))
    a3 hK hn he hb a1 a2 (by simpa only [a4] using h3) z1 (by rw [card_filter, h5]) z2 z3 x v).bal B
  refine this ?_ (fun j hj => ?_) fun j => ?_
  · simp only [a4]; rw [prod_pow_eq_pow_sum]; exact Nat.pow_le_pow_right two_pos h4
  · rw [a4]; exact Nat.pow_le_pow_right two_pos (mem_filter.1 hj).2
  · rw [a4]; refine Nat.pow_le_pow_right two_pos ?_
    unfold wj; split_ifs <;> omega

end SampledLists
#print axioms SampledLists.CertP.rawCoins
