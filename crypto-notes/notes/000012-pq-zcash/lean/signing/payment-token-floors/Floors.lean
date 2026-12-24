import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.Harmonic.Defs
import Model
/- Theorem 1 and Proposition 2(i). R ln 2 = log (v1 / v0). -/
set_option linter.unusedSectionVars false
open Finset
namespace KeyTable

variable {Lab Id : Type} [DecidableEq Lab] [DecidableEq Id]

theorem mass (ok : Code Lab Id → Prop) (hP : Price ok)
    (Z : List (Code Lab Id)) (hZ : ∀ z ∈ Z, ok z) (sep : Sep Z) (U : Finset Lab)
    (hU : ∀ z ∈ Z, z.K ⊆ U) (pick : Lab → Code Lab Id) (hpick : ∀ l ∈ U, ok (pick l) ∧ l ∈ (pick l).K) :
    (Z.map Code.cap).sum ≤ ∑ l ∈ U, (pick l).cap := by
  have h := hP (U.toList.map pick) Z
    (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
      exact (hpick l (by simpa using hl)).1)
    hZ sep
    (by
      intro y hy l hl
      have hl' := hU y hy hl
      exact ⟨_, List.mem_map.mpr ⟨l, by simpa using hl', rfl⟩, (hpick l hl').2⟩)
  rw [List.map_map] at h
  have := Finset.sum_map_toList U (fun l => (pick l).cap)
  simpa [Function.comp_def, this] using h

open Classical in
theorem least (ok : Code Lab Id → Prop) (hP : Price ok) (T : Finset Lab)
    (hT : ∀ z, ok z → z.K ⊆ T ∧ 0 ≤ z.cap) (l : Lab) :
    ∃ y : Code Lab Id, 0 ≤ y.cap ∧ ∀ z, ok z → l ∈ z.K → ok y ∧ l ∈ y.K ∧ y.cap ≤ z.cap := by
  have same : ∀ y z, ok y → ok z → y.K = z.K → y.cap ≤ z.cap := by
    intro y z hy hz h
    have := hP [z] [y] (by simpa using hz) (by simpa using hy) (by simp [Sep])
      (by intro x hx m hm; simp at hx; subst hx; exact ⟨z, by simp, h ▸ hm⟩)
    simpa using this
  have rep : ∀ K : Finset Lab, ∃ y : Code Lab Id, (∃ z, ok z ∧ z.K = K) → ok y ∧ y.K = K := by
    intro K
    by_cases h : ∃ z, ok z ∧ z.K = K
    · obtain ⟨z, hz⟩ := h; exact ⟨z, fun _ => hz⟩
    · exact ⟨⟨∅, ∅, 0⟩, fun h' => absurd h' h⟩
  choose f hf using rep
  by_cases h : ∃ z, ok z ∧ l ∈ z.K
  · obtain ⟨z0, hz0, hl0⟩ := h
    have mem : ∀ z, ok z → l ∈ z.K → z.K ∈ T.powerset.filter (fun K => l ∈ K ∧ ∃ z, ok z ∧ z.K = K) :=
      fun z hz hl => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hT z hz).1, hl, z, hz, rfl⟩
    obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image _ (fun K => (f K).cap) ⟨_, mem z0 hz0 hl0⟩
    obtain ⟨_, hl, hex⟩ := Finset.mem_filter.mp hK
    obtain ⟨o, e⟩ := hf K hex
    refine ⟨f K, (hT _ o).2, fun z hz hlz => ⟨o, by rw [e]; exact hl, le_trans (hmin _ (mem z hz hlz)) ?_⟩⟩
    obtain ⟨o', e'⟩ := hf z.K ⟨z, hz, rfl⟩
    exact same _ _ o' hz e'
  · exact ⟨⟨∅, ∅, 0⟩, le_refl _, fun z hz hl => absurd ⟨z, hz, hl⟩ h⟩

open Classical in
/-- Prices: at each ready amount v, the keys of price at most (1 + ε) v are worth at least N v. -/
theorem priced {ok : Code Lab Id → Prop} {T : Finset Lab} (h : Table ok T) :
    ∃ p : Lab → ℝ, (∀ l, 0 ≤ p l) ∧ ∀ (N : ℕ) (ε v : ℝ), Ready ok N ε v →
      N * v ≤ ∑ l ∈ T.filter (fun l => p l ≤ (1 + ε) * v), p l := by
  obtain ⟨hT, hP⟩ := h
  choose pick hnn hpick using least ok hP T hT
  refine ⟨fun l => (pick l).cap, hnn, ?_⟩
  rintro N ε v ⟨Z, hZ, sep, hN, hc⟩
  have hm := mass ok hP Z hZ sep (T.filter (fun l => ∃ z ∈ Z, l ∈ z.K))
    (fun z hz l hl => Finset.mem_filter.mpr ⟨(hT z (hZ z hz)).1 hl, z, hz, hl⟩) pick
    (fun l hl => by
      obtain ⟨z, hz, hl'⟩ := (Finset.mem_filter.mp hl).2
      exact ⟨(hpick l z (hZ z hz) hl').1, (hpick l z (hZ z hz) hl').2.1⟩)
  have hlow : N * v ≤ (Z.map Code.cap).sum := by
    have := List.length_nsmul_le_sum (Z.map Code.cap) v (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (hc z hz).1)
    simpa [hN] using this
  have hs : ∑ l ∈ T.filter (fun l => ∃ z ∈ Z, l ∈ z.K), (pick l).cap
      ≤ ∑ l ∈ T.filter (fun l => (pick l).cap ≤ (1 + ε) * v), (pick l).cap := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => hnn l)
    intro l hl
    obtain ⟨hl1, z, hz, hl'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl1, le_trans (hpick l z (hZ z hz) hl').2.2 (hc z hz).2⟩
  linarith

open Classical in
theorem logcount (p : Lab → ℝ) (c a : ℝ) (hc : 0 ≤ c) (ha : 0 < a) (T : Finset Lab) :
    ∀ b, a ≤ b → (∀ x, a ≤ x → x < b → c * x ≤ ∑ l ∈ T.filter (fun l => p l ≤ x), p l) →
      c * Real.log (b / a) ≤ ∑ l ∈ T, max 0 (1 - p l / b) := by
  induction T using Finset.induction_on_max_value p with
  | empty =>
    intro b hb h
    rcases eq_or_lt_of_le hb with rfl | hlt
    · simp [div_self ha.ne']
    · have := h a le_rfl hlt
      simp at this
      have : c = 0 := le_antisymm (by nlinarith) hc
      simp [this]
  | insert m s hm hmax ih =>
    intro b hb h
    have drop : ∀ b', a ≤ b' → b' ≤ b → (∀ x, a ≤ x → x < b' → x < p m) →
        c * Real.log (b' / a) ≤ ∑ l ∈ insert m s, max 0 (1 - p l / b') := by
      intro b' h1 h2 h3
      rw [Finset.sum_insert hm]
      have := ih b' h1 (fun x hx hx' => by
        have k := h x hx (lt_of_lt_of_le hx' h2)
        rwa [Finset.filter_insert, ite_eq_right (not_le.mpr (h3 x hx hx'))] at k)
      have := le_max_left 0 (1 - p m / b')
      linarith
    rcases le_or_gt b (max (p m) a) with hcase | hcase
    · exact drop b hb le_rfl (fun x hx hx' => by
        rcases le_max_iff.mp hcase with h1 | h1 <;> linarith)
    · set b' := max (p m) a with hb'
      have ab' : a ≤ b' := le_max_right _ _
      have b'pos : 0 < b' := lt_of_lt_of_le ha ab'
      have bpos : 0 < b := lt_trans b'pos hcase
      have all : ∀ l ∈ insert m s, p l ≤ b' := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact le_max_left _ _
        · exact le_trans (hmax l hl) (le_max_left _ _)
      have s1 := drop b' ab' hcase.le (fun x hx hx' => by
        rcases lt_max_iff.mp hx' with h1 | h1 <;> linarith)
      set F := ∑ l ∈ insert m s, p l with hF
      have tot : ∀ x, b' ≤ x → x < b → c * x ≤ F := by
        intro x h1 h2
        have k := h x (le_trans ab' h1) h2
        rwa [Finset.filter_true_of_mem (fun l hl => le_trans (all l hl) h1)] at k
      have Fb : c * b ≤ F := by
        by_contra hn
        have hn := not_le.mp hn
        have k0 := tot b' le_rfl hcase
        have cpos : 0 < c := by
          rcases eq_or_lt_of_le hc with h0 | h0
          · rw [← h0] at hn k0; linarith
          · exact h0
        have q1 : F / c < b := by rw [div_lt_iff₀ cpos]; linarith
        have q0 : b' ≤ F / c := by rw [le_div_iff₀ cpos]; linarith
        have k := tot ((F / c + b) / 2) (by linarith) (by linarith)
        have e : c * (F / c) = F := by field_simp
        nlinarith
      have ev : ∀ y, b' ≤ y → ∑ l ∈ insert m s, max 0 (1 - p l / y) = (insert m s).card - F / y := by
        intro y hy
        have ypos : 0 < y := lt_of_lt_of_le b'pos hy
        rw [Finset.sum_congr rfl (fun l hl => max_eq_right (by
          have : p l / y ≤ 1 := (div_le_one ypos).mpr (le_trans (all l hl) hy)
          linarith)), Finset.sum_sub_distrib, hF, Finset.sum_div]
        simp
      rw [ev b' le_rfl] at s1
      rw [ev b hcase.le]
      have lg : Real.log (b / a) = Real.log (b / b') + Real.log (b' / a) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      have l1 : Real.log (b / b') ≤ b / b' - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have d : 0 ≤ 1 / b' - 1 / b := by
        have := one_div_le_one_div_of_le b'pos hcase.le
        linarith
      have e1 : c * (b / b' - 1) = c * b * (1 / b' - 1 / b) := by field_simp
      have e2 : F / b' - F / b = F * (1 / b' - 1 / b) := by ring
      have l2 := mul_le_mul_of_nonneg_left l1 hc
      have l3 := mul_le_mul_of_nonneg_right Fb d
      rw [lg, mul_add]
      linarith

open Classical in
/-- Theorem 1(i). -/
theorem key_floor_real {ok : Code Lab Id → Prop} {T : Finset Lab} (h : Table ok T)
    (N : ℕ) (ε v0 v1 : ℝ) (hε : 0 ≤ ε) (h0 : 0 < v0) (h1 : v0 ≤ v1)
    (ready : ∀ v, v0 ≤ v → v ≤ v1 → Ready ok N ε v) :
    N * (1 + Real.log (v1 / v0)) / (1 + ε) ≤ T.card := by
  obtain ⟨p, hnn, hp⟩ := priced h
  have e : 0 < 1 + ε := by linarith
  have F : ∀ x, (1 + ε) * v0 ≤ x → x ≤ (1 + ε) * v1 →
      N / (1 + ε) * x ≤ ∑ l ∈ T.filter (fun l => p l ≤ x), p l := by
    intro x hx0 hx1
    have := hp N ε _ (ready (x / (1 + ε))
      (by rw [le_div_iff₀ e]; linarith) (by rw [div_le_iff₀ e]; linarith))
    have ex : (1 + ε) * (x / (1 + ε)) = x := by field_simp
    rw [ex] at this
    have : (N : ℝ) / (1 + ε) * x = N * (x / (1 + ε)) := by ring
    linarith
  have ab : (1 + ε) * v0 ≤ (1 + ε) * v1 := mul_le_mul_of_nonneg_left h1 e.le
  have apos : 0 < (1 + ε) * v0 := by positivity
  have bpos : 0 < (1 + ε) * v1 := lt_of_lt_of_le apos ab
  have k1 := logcount p (N / (1 + ε)) _ (by positivity) apos T _ ab
    (fun x h h' => F x h h'.le)
  have k2 := F _ ab le_rfl
  set b := (1 + ε) * v1 with hb
  have k3 : (N : ℝ) / (1 + ε) ≤ ∑ l ∈ T, (if p l ≤ b then p l / b else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_div, le_div_iff₀ bpos]; exact k2
  have k4 : ∑ l ∈ T, ((if p l ≤ b then p l / b else 0) + max 0 (1 - p l / b))
      ≤ ∑ _l ∈ T, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro l _
    have nn : 0 ≤ p l / b := div_nonneg (hnn l) bpos.le
    by_cases h : p l ≤ b
    · have : p l / b ≤ 1 := (div_le_one bpos).mpr h
      rw [ite_eq_left h, max_eq_right (by linarith)]; linarith
    · rw [ite_eq_right h, zero_add]; exact max_le zero_le_one (by linarith)
  rw [Finset.sum_add_distrib] at k4
  have q : b / ((1 + ε) * v0) = v1 / v0 := by rw [hb]; field_simp
  rw [q] at k1
  have : (N : ℝ) * (1 + Real.log (v1 / v0)) / (1 + ε) = N / (1 + ε) + N / (1 + ε) * Real.log (v1 / v0) := by ring
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at k4
  linarith

section harmonic
variable {L : Type} [DecidableEq L] (T : Finset L) (p : L → ℕ)
def cnt (t : ℕ) : ℕ := (T.filter (fun l => p l ≤ t)).card
def mss (t : ℕ) : ℕ := ∑ l ∈ T.filter (fun l => p l ≤ t), p l

theorem step_cm (t : ℕ) : ∃ n, cnt T p (t + 1) = cnt T p t + n ∧ mss T p (t + 1) = mss T p t + n * (t + 1) := by
  have hs : T.filter (fun l => p l ≤ t + 1) = T.filter (fun l => p l ≤ t) ∪ T.filter (fun l => p l = t + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge t (p l) with h | h
      · exact Or.inr ⟨h1, by omega⟩
      · exact Or.inl ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hd : Disjoint (T.filter (fun l => p l ≤ t)) (T.filter (fun l => p l = t + 1)) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  refine ⟨(T.filter (fun l => p l = t + 1)).card, ?_, ?_⟩
  · unfold cnt; rw [hs, Finset.card_union_of_disjoint hd]
  · unfold mss; rw [hs, Finset.sum_union hd]
    congr 1
    rw [Finset.sum_congr rfl (fun l hl => (Finset.mem_filter.mp hl).2)]
    simp

/-- If for every t in [a, a+d] the labels of price at most t weigh at least c t, there are at least
    c (1 + 1/(a+1) + ... + 1/(a+d)) labels: c = N/(1+eps), about c (1 + R ln 2) over R octaves. -/
theorem harmonic_bound (c : ℝ) (a : ℕ) (ha : 1 ≤ a) : ∀ d : ℕ,
    (∀ t, a ≤ t → t ≤ a + d → c * t ≤ mss T p t) →
    c * (1 + ∑ i ∈ range d, 1 / ((a : ℝ) + i + 1)) ≤ T.card := by
  have key : ∀ d : ℕ, (∀ t, a ≤ t → t ≤ a + d → c * t ≤ mss T p t) →
      c * ∑ i ∈ range d, 1 / ((a : ℝ) + i + 1) + (mss T p (a + d) : ℝ) / ((a : ℝ) + d) ≤ cnt T p (a + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hpos : (0 : ℝ) < a := by exact_mod_cast ha
      simp only [range_zero, sum_empty, mul_zero, zero_add, add_zero, Nat.cast_zero]
      rw [div_le_iff₀ hpos]
      have : mss T p a ≤ cnt T p a * a := by
        unfold mss cnt
        have := Finset.sum_le_card_nsmul (T.filter (fun l => p l ≤ a)) p a (fun l hl => (Finset.mem_filter.mp hl).2)
        simpa using this
      exact_mod_cast this
    | succ d ih =>
      intro h
      have ih' := ih (fun t h1 h2 => h t h1 (by omega))
      obtain ⟨n, e1, e2⟩ := step_cm T p (a + d)
      have hm := h (a + d) (by omega) (by omega)
      have hpos : (0 : ℝ) < (a : ℝ) + d := by
        have : (0 : ℝ) < a := by exact_mod_cast ha
        positivity
      rw [Finset.sum_range_succ, show a + (d + 1) = a + d + 1 from rfl, e1, e2]
      push_cast at hm ⊢
      set x : ℝ := (a : ℝ) + d with hx
      set m : ℝ := (mss T p (a + d) : ℝ)
      have hx1 : (0 : ℝ) < x + 1 := by linarith
      have e3 : (m + n * (x + 1)) / ((a : ℝ) + (d + 1)) = m / (x + 1) + n := by
        have : (a : ℝ) + (d + 1) = x + 1 := by rw [hx]; ring
        rw [this]; field_simp
      have e4 : c * (1 / (x + 1)) + m / (x + 1) ≤ m / x := by
        rw [mul_one_div, ← add_div, div_le_div_iff₀ hx1 hpos]; nlinarith
      rw [e3, mul_add]; linarith
  intro d h
  have k := key d h
  have hpos : (0 : ℝ) < (a : ℝ) + d := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hm := h (a + d) (by omega) (le_refl _)
  push_cast at hm
  have h1 : c ≤ (mss T p (a + d) : ℝ) / ((a : ℝ) + d) := by rw [le_div_iff₀ hpos]; exact hm
  have h2 : (cnt T p (a + d) : ℝ) ≤ T.card := by
    unfold cnt; exact_mod_cast Finset.card_filter_le _ _
  rw [mul_add, mul_one]; linarith
end harmonic

theorem harmonic_diff (a d : ℕ) :
    ((harmonic (a + d) : ℚ) : ℝ) - harmonic a = ∑ i ∈ range d, 1 / ((a : ℝ) + i + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harmonic_succ, Finset.sum_range_succ, ← ih]
    push_cast; ring

open Classical in
/-- Theorem 1(ii). -/
theorem key_floor_int {ok : Code Lab Id → Prop} {T : Finset Lab} (h : Table ok T)
    (N v0 v1 : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (h0 : 0 < v0) (h1 : v0 ≤ v1)
    (ready : ∀ v : ℕ, v0 ≤ v → v ≤ v1 → Ready ok N ε v) :
    N * (1 + (harmonic v1 : ℝ) - harmonic v0) / (1 + ε) ≤ T.card := by
  obtain ⟨p, hnn, hp⟩ := priced h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have e : 0 < 1 + ε := by linarith
  have := harmonic_bound T (fun l => ⌈p l / (1 + ε)⌉₊) (N / (1 + ε)) v0 h0 d (by
    intro t t0 t1
    have k := hp N ε t (ready t t0 t1)
    have s : ∑ l ∈ T.filter (fun l => p l ≤ (1 + ε) * t), p l
        ≤ (1 + ε) * (mss T (fun l => ⌈p l / (1 + ε)⌉₊) t : ℕ) := by
      unfold mss
      have : T.filter (fun l => ⌈p l / (1 + ε)⌉₊ ≤ t) = T.filter (fun l => p l ≤ (1 + ε) * t) := by
        apply Finset.filter_congr
        intro l _
        rw [Nat.ceil_le, div_le_iff₀ e, mul_comm]
      rw [this]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      have := Nat.le_ceil (p l / (1 + ε))
      rw [div_le_iff₀ e] at this
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ e]
    linarith)
  rw [← harmonic_diff] at this
  calc _ = N / (1 + ε) * (1 + ((harmonic (v0 + d) : ℝ) - harmonic v0)) := by ring
    _ ≤ _ := this

/-- The bound of Theorem 1(ii) is at most N / v0 below that of (i). -/
theorem floors_gap (N v0 v1 : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (h0 : 0 < v0) (h1 : v0 ≤ v1) :
    N * (1 + Real.log ((v1 : ℝ) / v0)) / (1 + ε) - N / v0
      ≤ N * (1 + (harmonic v1 : ℝ) - harmonic v0) / (1 + ε) := by
  have step : ∀ x : ℝ, 0 < x → Real.log (x + 1) - Real.log x ≤ 1 / x := by
    intro x hx
    rw [← Real.log_div (by positivity) hx.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    have e : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  have a : Real.log ((v1 : ℝ) + 1) - Real.log (v0 + 1) ≤ (harmonic v1 : ℝ) - harmonic v0 := by
    induction v1, h1 using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      have := step (n + 1) (by positivity)
      rw [harmonic_succ]
      push_cast
      rw [one_div] at this
      linarith
  have p0 : (0 : ℝ) < v0 := by exact_mod_cast h0
  have p1 : (0 : ℝ) < v1 := by exact_mod_cast lt_of_lt_of_le h0 h1
  have b := step v0 p0
  have c : Real.log v1 ≤ Real.log ((v1 : ℝ) + 1) := Real.log_le_log p1 (by linarith)
  rw [Real.log_div p1.ne' p0.ne']
  have e : 0 < 1 + ε := by linarith
  have f : (N : ℝ) * (1 / v0) / (1 + ε) ≤ N / v0 := by
    rw [mul_one_div]; exact div_le_self (by positivity) (by linarith)
  have g : (N : ℝ) * (1 + (Real.log v1 - Real.log v0) - 1 / v0) / (1 + ε)
      ≤ N * (1 + (harmonic v1 : ℝ) - harmonic v0) / (1 + ε) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) e.le
  have : (N : ℝ) * (1 + (Real.log v1 - Real.log v0) - 1 / v0) / (1 + ε)
      = N * (1 + (Real.log v1 - Real.log v0)) / (1 + ε) - N * (1 / v0) / (1 + ε) := by ring
  linarith

open Classical in
/-- m amounts v0 κ^j with κ > k (1 + ε) need N m labels -/
theorem few_keys_spaced (ok : Code Lab Id → Prop) (hP : Price ok) (T : Finset Lab)
    (hT : ∀ z, ok z → z.K ⊆ T ∧ 0 ≤ z.cap) (N k m : ℕ) (ε v0 κ : ℝ) (hε : 0 ≤ ε) (h0 : 0 < v0)
    (hk : 1 ≤ k) (hκ : k * (1 + ε) < κ)
    (ready : ∀ j, j < m → ∃ Z : List (Code Lab Id), (∀ z ∈ Z, ok z) ∧
      Z.Pairwise (fun a b => Disjoint a.K b.K) ∧ Z.length = N ∧
      ∀ z ∈ Z, z.K.card ≤ k ∧ v0 * κ ^ j ≤ z.cap ∧ z.cap ≤ (1 + ε) * (v0 * κ ^ j)) :
    N * m ≤ T.card := by
  choose pick hnn hpick using least ok hP T hT
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have κ1 : 1 < κ := by nlinarith
  have vpos : ∀ j : ℕ, 0 < v0 * κ ^ j := fun j => by positivity
  have hit : ∀ (Z : List (Code Lab Id)), Z.Pairwise (fun a b => Disjoint a.K b.K) →
      ∀ U : Finset Lab, (∀ z ∈ Z, ∃ l ∈ z.K, l ∈ U) → Z.length ≤ U.card := by
    intro Z
    induction Z with
    | nil => intro _ U _; simp
    | cons z Z ih =>
      intro hs U h
      have hs' := List.pairwise_cons.mp hs
      obtain ⟨l, hl, hU⟩ := h z (by simp)
      have a := ih hs'.2 (U.erase l) (by
        intro y hy
        obtain ⟨x, hx, hxU⟩ := h y (by simp [hy])
        refine ⟨x, hx, Finset.mem_erase.mpr ⟨fun e => ?_, hxU⟩⟩
        exact Finset.disjoint_left.mp (hs'.1 y hy) hl (e ▸ hx))
      have b := Finset.card_erase_add_one hU
      simp only [List.length_cons]; omega
  let U : ℕ → Finset Lab := fun j =>
    T.filter (fun l => v0 * κ ^ j ≤ k * (pick l).cap ∧ (pick l).cap ≤ (1 + ε) * (v0 * κ ^ j))
  have big : ∀ j ∈ range m, N ≤ (U j).card := by
    intro j hj
    obtain ⟨Z, hZ, dis, hN, hc⟩ := ready j (Finset.mem_range.mp hj)
    rw [← hN]
    refine hit Z dis (U j) (fun z hz => ?_)
    obtain ⟨c1, c2, c3⟩ := hc z hz
    have o := hZ z hz
    have hm := mass ok hP [z] (by simpa using o) (by simp [Sep]) z.K (by simp) pick
      (fun l hl => ⟨(hpick l z o hl).1, (hpick l z o hl).2.1⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm
    have ne : z.K.Nonempty := by
      rcases Finset.eq_empty_or_nonempty z.K with h | h
      · rw [h] at hm; simp at hm; have := vpos j; linarith
      · exact h
    obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image z.K (fun l => (pick l).cap) ne
    have s := Finset.sum_le_card_nsmul z.K (fun l => (pick l).cap) _ hmax
    rw [nsmul_eq_mul] at s
    have c1' : (z.K.card : ℝ) ≤ k := by exact_mod_cast c1
    have := mul_le_mul_of_nonneg_right c1' (hnn l)
    exact ⟨l, hl, Finset.mem_filter.mpr ⟨(hT z o).1 hl, by linarith, le_trans (hpick l z o hl).2.2 c3⟩⟩
  have lt : ∀ i j, i < j → Disjoint (U i) (U j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro l hi hj
    have a := (Finset.mem_filter.mp hi).2.2
    have b := (Finset.mem_filter.mp hj).2.1
    have c : κ ^ (i + 1) ≤ κ ^ j := pow_le_pow_right₀ κ1.le hij
    have d := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ k)
    have e := mul_lt_mul_of_pos_right hκ (vpos i)
    have f := mul_le_mul_of_nonneg_left c h0.le
    rw [pow_succ] at f
    nlinarith
  have dis : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt i j h
    · exact (lt j i h).symm
  have sub : (range m).biUnion U ⊆ T := by
    intro l hl
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp hj).1
  have c := Finset.card_le_card sub
  rw [Finset.card_biUnion dis] at c
  have s := Finset.card_nsmul_le_sum (range m) (fun j => (U j).card) N big
  simp only [Finset.card_range, smul_eq_mul] at s
  rw [Nat.mul_comm]; omega

/-- Proposition 2(i). -/
theorem few_keys {ok : Code Lab Id → Prop} {T : Finset Lab} (h : Table ok T)
    (N k : ℕ) (ε v0 v1 : ℝ) (hε : 0 ≤ ε) (h0 : 0 < v0) (h1 : v0 < v1) (hk : 1 < k * (1 + ε))
    (ready : ∀ v, v0 ≤ v → v ≤ v1 → ReadyFew ok N k ε v) :
    N * ⌈Real.log (v1 / v0) / Real.log (k * (1 + ε))⌉₊ ≤ T.card := by
  set r := Real.log (v1 / v0) with hr
  set K : ℝ := k * (1 + ε) with hK
  have rpos : 0 < r := Real.log_pos ((one_lt_div h0).mpr h1)
  have lpos : 0 < Real.log K := Real.log_pos hk
  obtain ⟨n, hn⟩ : ∃ n, ⌈r / Real.log K⌉₊ = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.ceil_pos.mpr (div_pos rpos lpos))).symm⟩
  have lt : n * Real.log K < r := by
    have : (n : ℝ) < r / Real.log K := Nat.lt_ceil.mp (by omega)
    rwa [lt_div_iff₀ lpos] at this
  obtain ⟨κ, h2, h3⟩ : ∃ κ : ℝ, K < κ ∧ κ ^ n ≤ v1 / v0 := by
    rcases Nat.eq_zero_or_pos n with rfl | npos
    · exact ⟨K + 1, by linarith, by simpa using ((one_lt_div h0).mpr h1).le⟩
    · have np : (0 : ℝ) < n := by exact_mod_cast npos
      refine ⟨Real.exp (r / n), ?_, ?_⟩
      · rw [← Real.exp_log (show 0 < K by linarith), Real.exp_lt_exp, lt_div_iff₀ np]; linarith
      · rw [← Real.exp_nat_mul, mul_div_cancel₀ _ np.ne', hr, Real.exp_log (div_pos (by linarith) h0)]
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp [hK] at hk; linarith
    · exact hp
  rw [hn]
  refine few_keys_spaced ok h.price T h.keys N k (n + 1) ε v0 κ hε h0 k1 h2 (fun j hj => ?_)
  have κ1 : 1 ≤ κ := by linarith
  have a : 1 ≤ κ ^ j := one_le_pow₀ κ1
  have b : κ ^ j ≤ κ ^ n := pow_le_pow_right₀ κ1 (by omega)
  obtain ⟨Z, ⟨z1, _, z3, z4⟩, z5, z6⟩ := ready (v0 * κ ^ j) (by nlinarith) (by
    have := le_trans b h3
    rw [le_div_iff₀ h0] at this
    linarith)
  exact ⟨Z, z1, z5, z3, fun z hz => ⟨z6 z hz, z4 z hz⟩⟩

end KeyTable
#print axioms KeyTable.key_floor_real
#print axioms KeyTable.key_floor_int
#print axioms KeyTable.floors_gap
#print axioms KeyTable.few_keys
