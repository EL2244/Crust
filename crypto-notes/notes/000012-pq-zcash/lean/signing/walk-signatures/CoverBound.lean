import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Walk

section indep
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

/-- indicator that s agrees with y on all coordinates in A -/
def M (y : κ → α) (A : Finset κ) (s : κ → α) : ℝ := if ∀ c ∈ A, s c = y c then 1 else 0

/-- F does not depend on coordinate c -/
def Indep (F : (κ → α) → ℝ) (c : κ) : Prop := ∀ s v, F (Function.update s c v) = F s

lemma M_nonneg (y : κ → α) (A) (s) : 0 ≤ M y A s := by unfold M; split_ifs <;> norm_num
lemma M_le_one (y : κ → α) (A) (s) : M y A s ≤ 1 := by unfold M; split_ifs <;> norm_num
lemma M_union (y : κ → α) (A B) (s) : M y (A ∪ B) s = M y A s * M y B s := by
  unfold M
  by_cases h1 : ∀ c ∈ A, s c = y c <;> by_cases h2 : ∀ c ∈ B, s c = y c <;>
    simp only [Finset.forall_mem_union] <;> simp [h1, h2] <;> grind
lemma M_mono (y : κ → α) {A B} (h : A ⊆ B) (s) : M y B s ≤ M y A s := by
  unfold M
  by_cases h2 : ∀ c ∈ B, s c = y c
  · rw [if_pos h2, if_pos (fun c hc => h2 c (h hc))]
  · rw [if_neg h2]; split_ifs <;> norm_num
lemma M_indep (y : κ → α) {A c} (h : c ∉ A) : Indep (M y A) c := by
  intro s v
  unfold M
  have : (∀ d ∈ A, Function.update s c v d = y d) ↔ ∀ d ∈ A, s d = y d := by
    refine forall₂_congr fun d hd => ?_
    rw [Function.update_of_ne (by rintro rfl; exact h hd)]
  simp only [this]

lemma sum_one_coord (F : (κ → α) → ℝ) (c : κ) (h : Indep F c) (u v : α) :
    ∑ s, F s * (if s c = u then 1 else 0) = ∑ s, F s * (if s c = v then 1 else 0) := by
  let e : (κ → α) → (κ → α) := fun s => Function.update s c (Equiv.swap u v (s c))
  have inv : Function.Involutive e := by
    intro s; simp [e]
  refine Fintype.sum_bijective e inv.bijective _ _ fun s => ?_
  simp only [e, h s, Function.update_self]
  congr 1
  have : s c = u ↔ Equiv.swap u v (s c) = v := by
    rw [Equiv.swap_apply_eq_iff]; simp
  simp only [this]

lemma sum_coord (F : (κ → α) → ℝ) (c : κ) (h : Indep F c) (u : α) :
    ∑ s, F s * (if s c = u then 1 else 0) = (Fintype.card α : ℝ)⁻¹ * ∑ s, F s := by
  have hpos : (0:ℝ) < Fintype.card α := by
    have : Nonempty α := ⟨u⟩
    exact_mod_cast Fintype.card_pos
  have : ∑ s, F s = ∑ v : α, ∑ s, F s * (if s c = v then 1 else 0) := by
    rw [Finset.sum_comm]; simp
  rw [this, Finset.sum_congr rfl fun v _ => sum_one_coord F c h v u]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma sum_M (y : κ → α) (F : (κ → α) → ℝ) (A : Finset κ) (h : ∀ c ∈ A, Indep F c) :
    ∑ s, F s * M y A s = (Fintype.card α : ℝ)⁻¹ ^ A.card * ∑ s, F s := by
  induction A using Finset.induction_on with
  | empty => simp [M]
  | insert c A hc ih =>
    have h1 : Indep (fun s => F s * M y A s) c := fun s v => by
      simp only [h c (mem_insert_self _ _) s v, M_indep y hc s v]
    have h2 : ∀ s, F s * M y (insert c A) s = (F s * M y A s) * (if s c = y c then 1 else 0) := by
      intro s
      rw [Finset.insert_eq, M_union]
      have : M y {c} s = if s c = y c then 1 else 0 := by simp [M]
      rw [this]; ring
    simp only [h2]
    rw [sum_coord _ c h1, ih fun d hd => h d (mem_insert_of_mem hd), card_insert_of_notMem hc]
    ring
end indep

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {n : ℕ}

/-- digits lo ≤ p < hi (0-indexed) of string i -/
def seg (n : ℕ) (i : ι) (lo hi : ℕ) : Finset (ι × Fin n) :=
  univ.filter fun c => c.1 = i ∧ lo ≤ c.2.val ∧ c.2.val < hi

lemma mem_seg {i : ι} {lo hi} {c : ι × Fin n} :
    c ∈ seg n i lo hi ↔ c.1 = i ∧ lo ≤ c.2.val ∧ c.2.val < hi := by simp [seg]

lemma card_seg (i : ι) {lo hi} (h : hi ≤ n) : (seg n i lo hi).card = hi - lo := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun c _ => c.2.val) ?_ ?_ ?_
  · intro c hc; rw [mem_seg] at hc; simpa using hc.2
  · intro c hc d hd e; rw [mem_seg] at hc hd
    exact Prod.ext (hc.1.trans hd.1.symm) (Fin.ext e)
  · intro b hb; rw [mem_Ico] at hb
    exact ⟨(i, ⟨b, by omega⟩), mem_seg.2 ⟨rfl, hb.1, hb.2⟩, rfl⟩

/-- greedy weight -/
noncomputable def G (S : Finset ι) (w : ℕ) (j : ℕ → ℕ) (Y : ι × Fin n → α) :
    ℕ → ι → (ι × Fin n → α) → ℝ
  | 0, _, _ => 1
  | k+1, i, s => (G S w j Y k i s + if w < j (k+1) then
        ∑ i' ∈ S.erase i, G S w j Y k i' s * (1 - M Y (seg n i' (j (k+1) - w) (j (k+1))) s) else 0)
        * M Y (seg n i (j (k+1) - w) (j (k+1))) s

/-- per-layer factor: p^g + [cur>w] (1-p^g)(r-1) p^w, g = min(cur-prev,w) -/
noncomputable def fac (p r : ℝ) (w prev cur : ℕ) : ℝ :=
  p ^ min (cur - prev) w + if w < cur then (1 - p ^ min (cur - prev) w) * (r - 1) * p ^ w else 0

variable (S : Finset ι) (w : ℕ) (j : ℕ → ℕ) (Y : ι × Fin n → α)

lemma G_nonneg (k i s) : 0 ≤ G S w j Y k i s := by
  induction k generalizing i with
  | zero => simp [G]
  | succ k ih =>
    unfold G
    refine mul_nonneg (add_nonneg (ih i) ?_) (M_nonneg _ _ _)
    split_ifs
    · exact sum_nonneg fun i' _ => mul_nonneg (ih i') (sub_nonneg.2 (M_le_one _ _ _))
    · exact le_rfl

lemma G_match (h0 : j 0 = 0) (k i s) :
    G S w j Y k i s = G S w j Y k i s * M Y (seg n i (j k - w) (j k)) s := by
  cases k with
  | zero => simp [G, M, mem_seg, h0]
  | succ k => unfold G; rw [mul_assoc, ← M_union, union_self]

lemma G_indep (hm : Monotone j) (k i) (c : ι × Fin n) (hc : j k ≤ c.2.val) :
    Indep (G S w j Y k i) c := by
  induction k generalizing i with
  | zero => intro s v; simp [G]
  | succ k ih =>
    intro s v
    have hk : j k ≤ c.2.val := (hm (Nat.le_succ k)).trans hc
    have hM : ∀ i', M Y (seg n i' (j (k+1) - w) (j (k+1))) (Function.update s c v)
        = M Y (seg n i' (j (k+1) - w) (j (k+1))) s := fun i' =>
      M_indep Y (by rw [mem_seg]; omega) s v
    unfold G
    simp only [hM, fun i' => ih i' hk s v]

/-- admissible conditioning sets -/
def Adm (i : ι) (t : ℕ) (A : Finset (ι × Fin n)) : Prop :=
  (∀ c ∈ A, c.1 = i → t ≤ c.2.val) ∧
  (∀ c ∈ A, ∀ d : ι × Fin n, d.1 = c.1 → c.2.val ≤ d.2.val → d.2.val < t → d ∈ A)

lemma G_bound [Nonempty α] (h0 : j 0 = 0) (hm : Monotone j) (k : ℕ) (hk : j k ≤ n) (i : ι) (hi : i ∈ S)
    (A : Finset (ι × Fin n)) (hA : Adm i (j k) A) :
    ∑ s, G S w j Y k i s * M Y A s ≤
      (∏ l ∈ range k, fac (Fintype.card α : ℝ)⁻¹ S.card w (j l) (j (l+1))) *
        ((Fintype.card α : ℝ)⁻¹ ^ A.card * Fintype.card (ι × Fin n → α)) := by
  set p : ℝ := (Fintype.card α : ℝ)⁻¹ with hp
  set T : ℝ := (Fintype.card (ι × Fin n → α) : ℝ) with hT
  have hc1 : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := inv_le_one_of_one_le₀ hc1
  have T0 : 0 ≤ T := by positivity
  induction k generalizing i A with
  | zero =>
    rw [sum_M Y _ A (fun c _ s v => by simp [G])]
    simp [G, hT, hp]
  | succ k ih =>
    have hjj : j k ≤ j (k+1) := hm (Nat.le_succ k)
    have ih' := ih (hjj.trans hk)
    set C := ∏ l ∈ range k, fac p S.card w (j l) (j (l+1)) with hC
    set J := j (k+1) with hJ
    set g := min (J - j k) w with hg
    have g1 : g ≤ J - j k := min_le_left _ _
    have g2 : g ≤ w := min_le_right _ _
    have g3 : g = J - j k ∨ g = w := min_choice _ _
    have pg : 0 ≤ 1 - p ^ g := sub_nonneg.2 (pow_le_one₀ p0 p1)
    have CT : 0 ≤ C * T := by
      have := ih' i hi ∅ ⟨by simp, by simp⟩
      have h2 : 0 ≤ ∑ s, G S w j Y k i s * M Y ∅ s :=
        sum_nonneg fun s _ => mul_nonneg (G_nonneg _ _ _ _ _ _ _) (M_nonneg _ _ _)
      simpa using h2.trans this
    -- stay term
    have stay : ∑ s, G S w j Y k i s * M Y (seg n i (J - w) J) s * M Y A s
        ≤ p ^ g * (C * (p ^ A.card * T)) := by
      have hd : Disjoint (seg n i (J - g) J) A := by
        rw [Finset.disjoint_left]; intro c hc hcA
        rw [mem_seg] at hc; have := hA.1 c hcA hc.1; omega
      have adm : Adm i (j k) (seg n i (J - g) J ∪ A) := by
        constructor
        · intro c hc e
          rcases mem_union.1 hc with hc | hc
          · rw [mem_seg] at hc; omega
          · have := hA.1 c hc e; omega
        · intro c hc d e1 e2 e3
          rcases mem_union.1 hc with hc | hc
          · rw [mem_seg] at hc; omega
          · exact mem_union_right _ (hA.2 c hc d e1 e2 (by omega))
      have := ih' i hi _ adm
      rw [card_union_of_disjoint hd, card_seg i hk, show J - (J - g) = g by omega] at this
      refine le_trans (sum_le_sum fun s _ => ?_) (this.trans (le_of_eq (by ring)))
      rw [M_union, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (M_mono Y ?_ s) (M_nonneg _ _ _))
        (G_nonneg _ _ _ _ _ _ _)
      intro c hc; rw [mem_seg] at hc ⊢; exact ⟨hc.1, by omega, hc.2.2⟩
    -- hop term
    have hop : w < J → ∀ i' ∈ S.erase i,
        ∑ s, G S w j Y k i' s * (1 - M Y (seg n i' (J - w) J) s) * M Y (seg n i (J - w) J) s * M Y A s
        ≤ (1 - p ^ g) * p ^ w * (C * (p ^ A.card * T)) := by
      intro hw i' hi'
      obtain ⟨hne, hi'S⟩ := mem_erase.1 hi'
      set Z := seg n i' (J - g) J with hZ
      set A' := seg n i (J - w) J ∪ A with hA'
      have step : ∀ s, G S w j Y k i' s * (1 - M Y (seg n i' (J - w) J) s) * M Y (seg n i (J - w) J) s * M Y A s
          ≤ G S w j Y k i' s * M Y A' s - G S w j Y k i' s * M Y A' s * M Y Z s := by
        intro s
        have e1 : G S w j Y k i' s * M Y Z s ≤ G S w j Y k i' s * M Y (seg n i' (J - w) J) s := by
          conv_lhs => rw [G_match S w j Y h0 k i' s, mul_assoc, ← M_union]
          refine mul_le_mul_of_nonneg_left (M_mono Y ?_ s) (G_nonneg _ _ _ _ _ _ _)
          intro c hc
          rw [mem_union, hZ, mem_seg, mem_seg]; rw [mem_seg] at hc
          obtain ⟨a1, a2, a3⟩ := hc
          by_cases hh : J - g ≤ c.2.val
          · exact Or.inr ⟨a1, hh, a3⟩
          · exact Or.inl ⟨a1, by omega, by omega⟩
        have e2 := mul_le_mul_of_nonneg_right e1 (M_nonneg Y A' s)
        rw [mul_assoc, ← M_union]
        linarith
      refine le_trans (sum_le_sum fun s _ => step s) ?_
      by_cases hcase : ∃ c ∈ A, c.1 = i' ∧ c.2.val < j k
      · obtain ⟨c, hcA, c1, c2⟩ := hcase
        have hsub : Z ⊆ A' := by
          intro d hd; rw [hZ, mem_seg] at hd
          exact mem_union_right _ (hA.2 c hcA d (hd.1.trans c1.symm) (by omega) hd.2.2)
        have : ∀ s, G S w j Y k i' s * M Y A' s - G S w j Y k i' s * M Y A' s * M Y Z s = 0 := by
          intro s; rw [mul_assoc, ← M_union, union_eq_left.2 hsub, sub_self]
        simp only [this, sum_const_zero]
        have : C * (p ^ A.card * T) = p ^ A.card * (C * T) := by ring
        rw [this]; positivity
      · have hd : Disjoint (seg n i (J - w) J) A := by
          rw [Finset.disjoint_left]; intro c hc hcA
          rw [mem_seg] at hc; have := hA.1 c hcA hc.1; omega
        have adm : Adm i' (j k) A' := by
          constructor
          · intro c hc e
            rcases mem_union.1 hc with hc | hc
            · rw [mem_seg] at hc; exact absurd (e.symm.trans hc.1) hne
            · by_contra hlt; exact hcase ⟨c, hc, e, by omega⟩
          · intro c hc d e1 e2 e3
            rcases mem_union.1 hc with hc | hc
            · rw [mem_seg] at hc
              exact mem_union_left _ (mem_seg.2 ⟨e1.trans hc.1, by omega, by omega⟩)
            · exact mem_union_right _ (hA.2 c hc d e1 e2 (by omega))
        have b := ih' i' hi'S _ adm
        rw [card_union_of_disjoint hd, card_seg i hk, show J - (J - w) = w by omega] at b
        have e : ∀ s, G S w j Y k i' s * M Y A' s * M Y Z s
            = G S w j Y k i' s * M Y A' s * M Y (Z \ A') s := by
          intro s; rw [mul_assoc, mul_assoc, ← M_union, ← M_union, union_sdiff_self_eq_union]
        have ind := sum_M Y (fun s => G S w j Y k i' s * M Y A' s) (Z \ A') (by
          intro c hc s v
          obtain ⟨c1, c2⟩ := mem_sdiff.1 hc
          rw [hZ, mem_seg] at c1
          simp only [G_indep S w j Y hm k i' c (by omega) s v, M_indep Y c2 s v])
        have cz : (Z \ A').card ≤ g := by
          refine (card_le_card sdiff_subset).trans ?_
          rw [hZ, card_seg i' hk]; omega
        have pz : p ^ g ≤ p ^ (Z \ A').card := pow_le_pow_of_le_one p0 p1 cz
        have X0 : 0 ≤ ∑ s, G S w j Y k i' s * M Y A' s :=
          sum_nonneg fun s _ => mul_nonneg (G_nonneg _ _ _ _ _ _ _) (M_nonneg _ _ _)
        rw [sum_sub_distrib]
        simp only [e]
        rw [ind, ← hp]
        have b2 := mul_le_mul_of_nonneg_left b pg
        have b3 := mul_le_mul_of_nonneg_right pz X0
        have : (1 - p ^ g) * p ^ w * (C * (p ^ A.card * T)) = (1 - p ^ g) * (C * (p ^ (w + A.card) * T)) := by ring
        rw [this]; linarith
    rw [prod_range_succ, ← hC]
    unfold G fac
    rw [← hJ, ← hg]
    by_cases hw : w < J
    · simp only [if_pos hw, add_mul, sum_add_distrib, sum_mul]
      rw [Finset.sum_comm]
      have h2 := sum_le_sum (hop hw)
      rw [sum_const, card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one] at h2
      refine (add_le_add stay h2).trans (le_of_eq (by ring))
    · simp only [if_neg hw, add_zero]
      exact stay.trans (le_of_eq (by ring))

/-- string i agrees with the target on the window of layer t: digits t-w ≤ p < t (0-indexed) -/
def Match (y : Fin n → α) (w t : ℕ) (x : Fin n → α) : Prop :=
  ∀ p : Fin n, t - w ≤ p.val → p.val < t → x p = y p

/-- every checked layer j 0, .., j K is matched by some string with index in S -/
def Covered (S : Finset ι) (w : ℕ) (j : ℕ → ℕ) (K : ℕ) (y : Fin n → α) (s : ι → Fin n → α) : Prop :=
  ∀ k ≤ K, ∃ i ∈ S, Match y w (j k) (s i)

lemma M_seg (y : Fin n → α) (s : ι → Fin n → α) (i t) [Decidable (Match y w t (s i))] :
    M (fun c : ι × Fin n => y c.2) (seg n i (t - w) t) (fun c => s c.1 c.2)
      = if Match y w t (s i) then 1 else 0 := by
  unfold M
  congr 1
  apply propext
  constructor
  · intro h p a b; exact h (i, p) (mem_seg.2 ⟨rfl, a, b⟩)
  · intro h c hc; rw [mem_seg] at hc; show s c.1 c.2 = y c.2; rw [hc.1]; exact h c.2 hc.2.1 hc.2.2

lemma G_cover (hm : Monotone j) (y : Fin n → α) (s : ι → Fin n → α) (K : ℕ) :
    (j K ≤ w → ∀ i, Match y w (j K) (s i) → 1 ≤ G S w j (fun c => y c.2) K i (fun c => s c.1 c.2)) ∧
    (Covered S w j K y s → ∃ i ∈ S, 1 ≤ G S w j (fun c => y c.2) K i (fun c => s c.1 c.2)) := by
  classical
  induction K with
  | zero =>
    refine ⟨fun _ _ _ => by simp [G], fun h => ?_⟩
    obtain ⟨i, hi, _⟩ := h 0 le_rfl
    exact ⟨i, hi, by simp [G]⟩
  | succ K ih =>
    have hjj : j K ≤ j (K+1) := hm (Nat.le_succ K)
    have part1 : j (K+1) ≤ w → ∀ i, Match y w (j (K+1)) (s i) →
        1 ≤ G S w j (fun c => y c.2) (K+1) i (fun c => s c.1 c.2) := by
      intro hw i hi
      unfold G
      rw [M_seg, if_pos hi, if_neg (by omega), add_zero, mul_one]
      exact ih.1 (by omega) i fun p a b => hi p (by omega) (by omega)
    refine ⟨part1, fun h => ?_⟩
    obtain ⟨i, hiS, hi⟩ := h (K+1) le_rfl
    by_cases hw : w < j (K+1)
    · obtain ⟨i0, h0S, h0⟩ := ih.2 fun k hk => h k (by omega)
      have nn : ∀ i', 0 ≤ G S w j (fun c => y c.2) K i' (fun c => s c.1 c.2) *
          (1 - M (fun c : ι × Fin n => y c.2) (seg n i' (j (K+1) - w) (j (K+1))) (fun c => s c.1 c.2)) :=
        fun i' => mul_nonneg (G_nonneg _ _ _ _ _ _ _) (sub_nonneg.2 (M_le_one _ _ _))
      by_cases hm0 : Match y w (j (K+1)) (s i0)
      · refine ⟨i0, h0S, ?_⟩
        unfold G
        rw [M_seg, if_pos hm0, if_pos hw, mul_one]
        have := sum_nonneg (s := S.erase i0) fun i' _ => nn i'
        linarith
      · refine ⟨i, hiS, ?_⟩
        unfold G
        rw [M_seg, if_pos hi, if_pos hw, mul_one]
        have hmem : i0 ∈ S.erase i := mem_erase.2 ⟨by rintro rfl; exact hm0 hi, h0S⟩
        have h1 := single_le_sum (fun i' _ => nn i') hmem
        rw [M_seg, if_neg hm0] at h1
        have := G_nonneg S w j (fun c => y c.2) K i (fun c => s c.1 c.2)
        linarith
    · exact ⟨i, hiS, part1 (by omega) i hi⟩

open Classical in
/-- Cover bound, general set of checked layers 0 = j 0 ≤ j 1 ≤ .. ≤ j K ≤ n, active strings S. -/
theorem cover_bound [Nonempty α] (h0 : j 0 = 0) (hm : Monotone j) (K : ℕ) (hK : j K ≤ n) (y : Fin n → α) :
    ((univ.filter fun s : ι → Fin n → α => Covered S w j K y s).card : ℝ)
        / Fintype.card (ι → Fin n → α)
      ≤ S.card * ∏ l ∈ range K, fac (Fintype.card α : ℝ)⁻¹ S.card w (j l) (j (l+1)) := by
  have hpos : (0:ℝ) < Fintype.card (ι → Fin n → α) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  let e : (ι → Fin n → α) ≃ (ι × Fin n → α) := (Equiv.curry ι (Fin n) α).symm
  have h1 : ((univ.filter fun s : ι → Fin n → α => Covered S w j K y s).card : ℝ)
      ≤ ∑ s : ι → Fin n → α, ∑ i ∈ S, G S w j (fun c => y c.2) K i (e s) := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun s _ => ?_
    split_ifs with hc
    · obtain ⟨i, hi, h⟩ := (G_cover S w j hm y s K).2 hc
      exact h.trans (single_le_sum (f := fun i => G S w j (fun c => y c.2) K i (e s))
        (fun i _ => G_nonneg _ _ _ _ _ _ _) hi)
    · exact sum_nonneg fun i _ => G_nonneg _ _ _ _ _ _ _
  refine h1.trans ?_
  rw [Finset.sum_comm, Fintype.card_congr e, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [Equiv.sum_comp e (G S w j (fun c => y c.2) K i)]
  have := G_bound S w j (fun c => y c.2) h0 hm K hK i hi ∅ ⟨by simp, by simp⟩
  simpa [M] using this

/-- the bound as a function of the number r of strings -/
noncomputable def bnd (p : ℝ) (w : ℕ) (j : ℕ → ℕ) (K r : ℕ) : ℝ :=
  r * ∏ l ∈ range K, fac p r w (j l) (j (l+1))

/-- closed form when every layer 0..n is checked -/
theorem bnd_all (p : ℝ) (r : ℕ) (hw : 1 ≤ w) (hn : w ≤ n) :
    bnd p w id n r = r * (p ^ w * (p + (1 - p) * (r - 1) * p ^ w) ^ (n - w)) := by
  unfold bnd
  congr 1
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.prod_congr rfl (g := fun _ => p)]
    · simp
    · intro l hl; rw [mem_range] at hl
      have : ¬ w < l + 1 := by omega
      simp [fac, this, min_eq_left hw]
  | succ m hm ih =>
    rw [prod_range_succ, ih, Nat.succ_sub hm, pow_succ]
    have : w < m + 1 := by omega
    simp [fac, this, min_eq_left hw, mul_assoc]

open Classical in
theorem cover_bound_all (a r : ℕ) [NeZero a] (hw : 1 ≤ w) (hn : w ≤ n) (y : Fin n → Fin a) :
    ((univ.filter fun s : Fin r → Fin n → Fin a => ∀ t ≤ n, ∃ i, Match y w t (s i)).card : ℝ)
        / (a ^ n) ^ r
      ≤ r * ((a:ℝ)⁻¹ ^ w * ((a:ℝ)⁻¹ + (1 - (a:ℝ)⁻¹) * (r - 1) * (a:ℝ)⁻¹ ^ w) ^ (n - w)) := by
  have h := cover_bound (univ : Finset (Fin r)) w id rfl monotone_id n le_rfl y
  rw [← bnd_all w _ r hw hn]
  simpa [Covered, bnd] using h

open Classical in
/-- Theorem 1 for any set of layers w ≤ j 0 < j 1 < .. < j K ≤ n. -/
theorem cover_bound_subset (a r : ℕ) [NeZero a] (hw : 1 ≤ w) (hm : StrictMono j) (h0 : w ≤ j 0)
    (K : ℕ) (hK : j K ≤ n) (y : Fin n → Fin a) :
    ((univ.filter fun s : Fin r → Fin n → Fin a => ∀ k ≤ K, ∃ i, Match y w (j k) (s i)).card : ℝ)
        / (a ^ n) ^ r
      ≤ r * ((a:ℝ)⁻¹ ^ w * ((a:ℝ)⁻¹ + (1 - (a:ℝ)⁻¹) * (r - 1) * (a:ℝ)⁻¹ ^ w) ^ K) := by
  have ha : (1:ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  set p : ℝ := (a:ℝ)⁻¹ with hp
  have p0 : 0 < p := by positivity
  have p1 : p ≤ 1 := inv_le_one_of_one_le₀ ha
  have hcard : (Fintype.card (Fin r → Fin n → Fin a) : ℝ) = (a ^ n) ^ r := by simp
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [filter_false_of_mem fun s _ h => by obtain ⟨i, _⟩ := h 0 (Nat.zero_le K); exact i.elim0]
    simp
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have pw : 0 < p ^ w := by positivity
  have c0 : 0 ≤ (r - 1) * p ^ w := mul_nonneg (by linarith) pw.le
  by_cases hc : 1 < (r - 1) * p ^ w
  · -- the bound is at least 1
    have f1 : 1 ≤ p + (1 - p) * (r - 1) * p ^ w := by nlinarith
    have : 1 ≤ r * (p ^ w * (p + (1 - p) * (r - 1) * p ^ w) ^ K) := by
      have := one_le_pow₀ (n := K) f1
      nlinarith
    refine le_trans ?_ this
    rw [← hcard, div_le_one (by rw [hcard]; positivity)]
    exact_mod_cast card_le_univ _
  -- rotate the positions so that the first layer becomes w, and put layer 0 in front
  have hj : ∀ k, j 0 ≤ j k := fun k => hm.monotone (Nat.zero_le k)
  have hd : j 0 - w < n := by have := hj K; omega
  haveI : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.addRight ⟨j 0 - w, hd⟩
  let j' : ℕ → ℕ := fun k => match k with
    | 0 => 0
    | k + 1 => j k - (j 0 - w)
  have hm' : Monotone j' := monotone_nat_of_le_succ fun k => match k with
    | 0 => Nat.zero_le _
    | k + 1 => Nat.sub_le_sub_right (hm.monotone (Nat.le_succ k)) _
  have h := cover_bound (univ : Finset (Fin r)) w j' rfl hm' (K + 1)
    (show j K - (j 0 - w) ≤ n by omega) (y ∘ σ)
  rw [hcard] at h
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (h.trans ?_)
  · refine Nat.cast_le.2 (card_le_card_of_injOn (fun s i => s i ∘ σ) ?_ ?_)
    · intro s hs
      have hs := (mem_filter.1 (mem_coe.1 hs)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun k hk => ?_⟩)
      match k with
      | 0 => exact ⟨⟨0, hr⟩, mem_univ _, fun q _ b => absurd b (Nat.not_lt_zero _)⟩
      | k + 1 =>
        obtain ⟨i, hi⟩ := hs k (by omega)
        refine ⟨i, mem_univ _, fun q b c => ?_⟩
        have hk' : j k ≤ n := (hm.monotone (by omega : k ≤ K)).trans hK
        have b : j k - (j 0 - w) - w ≤ q.val := b
        have c : q.val < j k - (j 0 - w) := c
        have := hj k
        have e : (σ q).val = q.val + (j 0 - w) := by
          show (q + ⟨j 0 - w, hd⟩).val = _
          rw [Fin.val_add]; exact Nat.mod_eq_of_lt (show q.val + (j 0 - w) < n by omega)
        exact hi (σ q) (by omega) (by omega)
    · intro s _ t _ e
      funext i q
      simpa using congrFun (congrFun e i) (σ.symm q)
  · simp only [card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [prod_range_succ', mul_comm]
    have first : fac p r w (j' 0) (j' (0 + 1)) = p ^ w := by
      have : j' (0 + 1) = w := by show j 0 - (j 0 - w) = w; omega
      rw [this]; simp [fac, j']
    rw [first, ← card_range K, ← prod_const, card_range]
    refine mul_le_mul_of_nonneg_left ?_ pw.le
    have key : ∀ l, 0 ≤ fac p r w (j' (l + 1)) (j' (l + 1 + 1)) ∧
        fac p r w (j' (l + 1)) (j' (l + 1 + 1)) ≤ p + (1 - p) * (r - 1) * p ^ w := by
      intro l
      have lt : j l < j (l + 1) := hm (Nat.lt_succ_self l)
      have := hj l
      have g : w < j (l + 1) - (j 0 - w) := by omega
      show 0 ≤ fac p r w (j l - (j 0 - w)) (j (l + 1) - (j 0 - w)) ∧
        fac p r w (j l - (j 0 - w)) (j (l + 1) - (j 0 - w)) ≤ _
      unfold fac
      rw [if_pos g]
      have m1 : p ^ min (j (l + 1) - (j 0 - w) - (j l - (j 0 - w))) w ≤ p :=
        pow_le_of_le_one p0.le p1 (by omega)
      have m0 : 0 ≤ p ^ min (j (l + 1) - (j 0 - w) - (j l - (j 0 - w))) w := by positivity
      constructor <;> nlinarith
    exact prod_le_prod₀ (fun l _ => (key l).1) fun l _ => (key l).2

variable {β : Type*} [Fintype β] [DecidableEq β]

lemma card_fiber (b : β) (S : Finset ι) :
    (univ.filter fun u : ι → β => univ.filter (fun i => u i = b) = S).card
      = (Fintype.card β - 1) ^ (Fintype.card ι - S.card) := by
  have : (univ.filter fun u : ι → β => univ.filter (fun i => u i = b) = S)
      = Fintype.piFinset fun i => if i ∈ S then {b} else univ.erase b := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_singleton, card_erase_of_mem (mem_univ b), card_univ]
  rw [prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  congr 1
  rw [← card_compl]; congr 1; ext i; simp

lemma sum_binomial (b : β) (f : ℕ → ℝ) :
    ∑ u : ι → β, f (univ.filter fun i => u i = b).card
      = ∑ r ∈ range (Fintype.card ι + 1),
          (Fintype.card ι).choose r * (((Fintype.card β - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r) * f r) := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun u : ι → β => univ.filter fun i => u i = b)]
  have : ∀ S : Finset ι, ∑ u ∈ univ.filter (fun u : ι → β => univ.filter (fun i => u i = b) = S),
      f (univ.filter fun i => u i = b).card
      = ((Fintype.card β - 1 : ℕ) : ℝ) ^ (Fintype.card ι - S.card) * f S.card := by
    intro S
    rw [Finset.sum_congr rfl (g := fun _ => f S.card) (fun u hu => by rw [(mem_filter.1 hu).2]),
      sum_const, card_fiber, nsmul_eq_mul]; push_cast; rfl
  simp only [this]
  rw [← powerset_univ, Finset.sum_powerset_apply_card
    (fun r => ((Fintype.card β - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r) * f r)]
  simp [card_univ]

open Classical in
/-- Full bound: q = |ι| signatures, each with a uniform instance in β (M = |β|) and uniform digits;
fixed target (b, y). Pr[cover] ≤ Σ_r C(q,r) (M-1)^(q-r) / M^q * min 1 (bnd r). -/
theorem cover_bound_instances [Nonempty α] (h0 : j 0 = 0) (hm : Monotone j) (K : ℕ) (hK : j K ≤ n)
    (b : β) (y : Fin n → α) :
    ((univ.filter fun s : (ι → β) × (ι → Fin n → α) =>
        ∀ k ≤ K, ∃ i, s.1 i = b ∧ Match y w (j k) (s.2 i)).card : ℝ)
        / Fintype.card ((ι → β) × (ι → Fin n → α))
      ≤ ∑ r ∈ range (Fintype.card ι + 1),
          (Fintype.card ι).choose r * ((Fintype.card β - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r)
            / (Fintype.card β : ℝ) ^ Fintype.card ι
            * min 1 (bnd (Fintype.card α : ℝ)⁻¹ w j K r) := by
  have : Nonempty β := ⟨b⟩
  have hpos : (0:ℝ) < Fintype.card (ι → Fin n → α) := by exact_mod_cast Fintype.card_pos
  have hb : (0:ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have key : ∀ u : ι → β,
      (∑ s : ι → Fin n → α, if (∀ k ≤ K, ∃ i, u i = b ∧ Match y w (j k) (s i)) then (1:ℝ) else 0)
      ≤ min 1 (bnd (Fintype.card α : ℝ)⁻¹ w j K (univ.filter fun i => u i = b).card)
          * Fintype.card (ι → Fin n → α) := by
    intro u
    rw [← div_le_iff₀ hpos]
    refine le_min ?_ ?_
    · rw [div_le_one hpos, ← card_univ, card_eq_sum_ones]; push_cast
      exact sum_le_sum fun s _ => by split_ifs <;> norm_num
    · have h := cover_bound (univ.filter fun i => u i = b) w j h0 hm K hK y
      rw [card_filter] at h; push_cast at h
      unfold bnd
      convert h using 4 with s
      simp [Covered]
  rw [card_filter, Fintype.card_prod]; push_cast
  rw [Fintype.sum_prod_type, div_le_iff₀ (mul_pos (by exact_mod_cast Fintype.card_pos) hpos)]
  refine (sum_le_sum fun u _ => key u).trans (le_of_eq ?_)
  rw [← sum_mul, sum_binomial b (fun r => min 1 (bnd (Fintype.card α : ℝ)⁻¹ w j K r)), ← mul_assoc]
  congr 1
  rw [sum_mul, Fintype.card_fun]; push_cast
  refine sum_congr rfl fun r _ => ?_
  field_simp

#print axioms cover_bound
#print axioms cover_bound_all
#print axioms cover_bound_subset
#print axioms cover_bound_instances
end Walk
