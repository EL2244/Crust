import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Skyline lift. t leaves (block roots) exist. Node (l,i) covers the leaves
x with x / 2^l = i; it is complete iff i < t / 2^l. A note sits at leaf p; its age is t - p. -/
open Finset
set_option linter.deprecated false
namespace WitnessUpkeep.SkylineRefresh
variable (ρ t : ℕ)

theorem div_succ (x l : ℕ) : x / 2 ^ (l+1) = x / 2 ^ l / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- The last ρ complete nodes of each level. -/
def Last (l i : ℕ) : Prop := i < t / 2 ^ l ∧ t / 2 ^ l ≤ i + ρ

/-- index of the level-l sibling on the path of leaf p -/
def sib (p l : ℕ) : ℕ := if p / 2 ^ l % 2 = 0 then p / 2 ^ l + 1 else p / 2 ^ l - 1

theorem div_le_of_age {p t l c : ℕ} (h : t ≤ p + c * 2 ^ l) : t / 2 ^ l ≤ p / 2 ^ l + c := by
  rw [← Nat.add_mul_div_right _ _ (by positivity)]; exact Nat.div_le_div_right h

/-- A sibling that is incomplete at time t0 > p is a right sibling with 2^l > age/2. -/
theorem incomplete_level {p t0 l : ℕ} (hp : p < t0) (h : ¬ sib p l < t0 / 2 ^ l) :
    p / 2 ^ l % 2 = 0 ∧ t0 < (p / 2 ^ l + 2) * 2 ^ l ∧ t0 - p < 2 * 2 ^ l := by
  have h1 : p / 2 ^ l ≤ t0 / 2 ^ l := Nat.div_le_div_right hp.le
  have h2 : p / 2 ^ l % 2 = 0 := by
    have := Nat.zero_le (p / 2 ^ l)
    unfold sib at h; split at h <;> omega
  have h3 : t0 < (p / 2 ^ l + 2) * 2 ^ l := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]; simp only [sib, h2, if_true] at h; omega
  have := Nat.div_mul_le_self p (2 ^ l)
  exact ⟨h2, h3, by rw [add_mul] at h3; omega⟩

/-! The cut skyline: drop the orphan, so that each window starts at an even index 2 * half l. -/
def half (l : ℕ) : ℕ := (t / 2 ^ l - ρ + 1) / 2
def hi : ℕ → ℕ
  | 0 => t
  | l+1 => half ρ t l
def Cut (l i : ℕ) : Prop := 2 * half ρ t l ≤ i ∧ i < hi ρ t l
instance (l i : ℕ) : Decidable (Cut ρ t l i) := by unfold Cut; infer_instance

theorem lo_le_hi (hρ : 1 ≤ ρ) : ∀ l, 2 * half ρ t l ≤ hi ρ t l
  | 0 => by simp [half, hi]; omega
  | l+1 => by simp only [half, hi, div_succ]; omega

theorem cut_last (hρ : 1 ≤ ρ) : ∀ {l i}, Cut ρ t l i → Last ρ t l i
  | 0, i, h => by simp [Cut, Last, half, hi] at *; omega
  | l+1, i, h => by simp only [Cut, Last, half, hi, div_succ] at *; omega

/-- Cut lemma: every existing leaf lies under exactly one downloaded node. -/
theorem cut (hρ : 1 ≤ ρ) {x : ℕ} (hx : x < t) : ∃! l, Cut ρ t l (x / 2 ^ l) := by
  have step : ∀ l, x / 2 ^ (l+1) < hi ρ t (l+1) ↔ x / 2 ^ l < 2 * half ρ t l := fun l => by
    simp only [hi, div_succ]; omega
  have ex : ∃ l, 2 * half ρ t l ≤ x / 2 ^ l :=
    ⟨t, by simp [half, Nat.div_eq_of_lt (Nat.lt_two_pow_self (n := t))]⟩
  have up : ∀ l d, 2 * half ρ t l ≤ x / 2 ^ l → ¬ x / 2 ^ (l+d+1) < hi ρ t (l+d+1) := by
    intro l d h
    induction d with
    | zero => rw [add_zero, step]; omega
    | succ d ih => rw [step, ← add_assoc]; have := lo_le_hi ρ t hρ (l+d+1); omega
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, ?_⟩, fun l hl => ?_⟩
  · rcases h : Nat.find ex with _ | l
    · simpa [hi] using hx
    · rw [step]; exact not_le.1 (Nat.find_min ex (by omega))
  · by_contra hne
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne (Nat.find_min' ex hl.1) (Ne.symm hne))
    exact up _ d (Nat.find_spec ex) (hd ▸ hl.2)

variable {D : Type} (H : ℕ → ℕ → D → D → D) (e : D)

/-- true node values; lf x = e for leaves that do not exist yet -/
def val (lf : ℕ → D) : ℕ → ℕ → D
  | 0, i => lf i
  | l+1, i => H l i (val lf l (2*i)) (val lf l (2*i+1))

/-- values recomputed from the download c -/
def recomp (c : ℕ → ℕ → D) : ℕ → ℕ → D
  | 0, i => if Cut ρ t 0 i then c 0 i else e
  | l+1, i => if Cut ρ t (l+1) i then c (l+1) i else H l i (recomp c l (2*i)) (recomp c l (2*i+1))

/-- An honest download gives every node from the window start on, the root included. -/
theorem recomp_complete (lf : ℕ → D) (hlf : ∀ x, t ≤ x → lf x = e) (c : ℕ → ℕ → D)
    (hc : ∀ l i, Cut ρ t l i → c l i = val H lf l i) :
    ∀ l i, 2 * half ρ t l ≤ i → recomp ρ t H e c l i = val H lf l i
  | 0, i, h => by
    unfold recomp; split
    · exact hc _ _ ‹_›
    · rename_i hn; exact (hlf i (by simp only [Cut, hi] at hn; omega)).symm
  | l+1, i, h => by
    unfold recomp; split
    · exact hc _ _ ‹_›
    · rename_i hn
      simp only [Cut, hi] at hn
      rw [val, recomp_complete lf hlf c hc l _ (by omega), recomp_complete lf hlf c hc l _ (by omega)]

/-- A collision of H at a node of the tree whose children lie in their level's window, between recomputed and true inputs. -/
def Clash (lf : ℕ → D) (c : ℕ → ℕ → D) (top : ℕ) : Prop := ∃ l i, l < top ∧ i < 2 ^ (top - (l+1)) ∧ half ρ t l ≤ i ∧
  H l i (recomp ρ t H e c l (2*i)) (recomp ρ t H e c l (2*i+1)) = H l i (val H lf l (2*i)) (val H lf l (2*i+1)) ∧
  (recomp ρ t H e c l (2*i), recomp ρ t H e c l (2*i+1)) ≠ (val H lf l (2*i), val H lf l (2*i+1))

/-- One root comparison authenticates every node the wallet may use, or gives a clash. The check does not depend on p. -/
theorem recomp_sound (hρ : 1 ≤ ρ) (lf : ℕ → D) (c : ℕ → ℕ → D) (top : ℕ) (hroot : recomp ρ t H e c top 0 = val H lf top 0) :
    (∀ l i, l ≤ top → i < 2 ^ (top - l) → 2 * half ρ t l ≤ i → recomp ρ t H e c l i = val H lf l i) ∨ Clash ρ t H e lf c top := by
  refine or_iff_not_imp_right.2 fun hn => ?_
  simp only [Clash, not_exists, not_and, not_not, Prod.mk.injEq] at hn
  have : ∀ d l i, l + d = top → i < 2 ^ d → 2 * half ρ t l ≤ i → recomp ρ t H e c l i = val H lf l i := by
    intro d
    induction d with
    | zero => intro l i h1 h2 _; obtain rfl : i = 0 := by omega
              obtain rfl : l = top := by omega
              exact hroot
    | succ d ih =>
      intro l i h1 h2 h3
      have h4 := lo_le_hi ρ t hρ (l+1)
      simp only [hi] at h4
      have := ih (l+1) (i/2) (by omega) (by omega) (by omega)
      rw [recomp, if_neg (by simp only [Cut, hi]; omega), val] at this
      have := hn _ _ (by omega) (by rw [show top - (l+1) = d by omega]; omega) (by omega) this
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [show i = 2 * (i/2) by omega]; exact this.1
      · rw [show i = 2 * (i/2) + 1 by omega]; exact this.2
  exact fun l i h1 h2 h3 => this _ l i (by omega) h2 h3

/-- A list that passes the root comparison is the true list, or gives a clash. -/
theorem list_sound (hρ : 1 ≤ ρ) (lf : ℕ → D) (c : ℕ → ℕ → D) (top : ℕ) (ht : t ≤ 2 ^ top)
    (hroot : recomp ρ t H e c top 0 = val H lf top 0) :
    (∀ l i, Cut ρ t l i → c l i = val H lf l i) ∨ Clash ρ t H e lf c top := by
  refine (recomp_sound ρ t H e hρ lf c top hroot).imp_left fun g l i h => ?_
  have a := (cut_last ρ t hρ h).1
  have b : (i + 1) * 2 ^ l ≤ 2 ^ top := ((Nat.le_div_iff_mul_le (by positivity)).1 a).trans ht
  have hl : l ≤ top := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) b)
  have hi : i < 2 ^ (top - l) := by
    rw [show top = top - l + l by omega, pow_add] at b
    exact Nat.le_of_mul_le_mul_right b (by positivity)
  rw [← g l i hl hi h.1]
  cases l <;> simp [recomp, h]

/-- Complete nodes never change. -/
theorem val_stable (lf lf' : ℕ → D) (t0 : ℕ) (h : ∀ x < t0, lf x = lf' x) :
    ∀ l i, i < t0 / 2 ^ l → val H lf l i = val H lf' l i
  | 0, i, hi => h i (by simpa using hi)
  | l+1, i, hi => by
    rw [div_succ] at hi
    rw [val, val, val_stable lf lf' t0 h l _ (by omega), val_stable lf lf' t0 h l _ (by omega)]

/-- number of downloaded nodes at levels 1..n -/
def upper (n : ℕ) : ℕ := ∑ l ∈ range n, (half ρ t l - 2 * half ρ t (l+1))

theorem half_shift (l : ℕ) : half ρ t (l+1) = half ρ (t/2) l := by
  simp only [half, pow_succ', Nat.div_div_eq_div_mul]

theorem upper_le (s : ℕ) (hs : 1 ≤ s) : ∀ n k t, t ≤ 2 * s * 2 ^ k →
    upper (2*s) t n + (t - 2*s) ≤ s * k + 2 * half (2*s) t 0
  | 0, k, t, _ => by simp [upper, half]; omega
  | n+1, k, t, h => by
    have e : upper (2*s) t (n+1)
        = upper (2*s) (t/2) n + (half (2*s) t 0 - 2 * half (2*s) (t/2) 0) := by
      simp only [upper, sum_range_succ', half_shift]
    rw [e]
    by_cases h1 : t / 2 ≤ 2 * s
    · have := upper_le s hs n 0 (t/2) (by omega)
      rcases k with _ | k
      · simp [half] at *; omega
      · rw [Nat.mul_succ]; simp [half] at this ⊢; omega
    · rcases k with _ | k
      · omega
      · have := upper_le s hs n k (t/2) (by rw [pow_succ, ← mul_assoc] at h; omega)
        rw [Nat.mul_succ]; simp [half] at this ⊢; omega

/-- Size of the cut skyline: at most ρ + (ρ/2) log2(T/ρ) nodes for every t ≤ T = ρ 2^k. -/
theorem size_le (s k n : ℕ) (hs : 1 ≤ s) (h : t ≤ 2 * s * 2 ^ k) :
    ∑ l ∈ range (n+1), #(Ico (2 * half (2*s) t l) (hi (2*s) t l)) ≤ 2 * s + s * k := by
  have := upper_le s hs n k t h
  have h0 := lo_le_hi (2*s) t (by omega) 0
  simp only [Nat.card_Ico, sum_range_succ', hi, upper] at *
  omega

end WitnessUpkeep.SkylineRefresh
