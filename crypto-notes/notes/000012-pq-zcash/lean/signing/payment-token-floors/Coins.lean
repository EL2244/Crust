import Floors
/- Proposition 3, and instances of the hypotheses of the lower bounds. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
namespace KeyTable

/-- A code is a set of coins of `T`, which are its keys and its identifiers, and its cap is their weight. -/
def Coins {C : Type} (w : C → ℝ) (T : Finset C) (z : Code C C) : Prop :=
  z.K ⊆ T ∧ z.beta = z.K ∧ z.cap = ∑ c ∈ z.K, w c

theorem coins_table {C : Type} [DecidableEq C] (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (T : Finset C) :
    Table (Coins w T) T := by
  refine ⟨fun z hz => ⟨hz.1, hz.2.2 ▸ Finset.sum_nonneg (fun c _ => hw c)⟩, ?_⟩
  intro E Z hE hZ sep cov
  have sub : ∀ (L : List (Code C C)), (∀ e ∈ L, e.cap = ∑ c ∈ e.K, w c) →
      ∀ U : Finset C, (∀ l ∈ U, ∃ e ∈ L, l ∈ e.K) → ∑ c ∈ U, w c ≤ (L.map Code.cap).sum := by
    intro L
    induction L with
    | nil => intro _ U h; have : U = ∅ := Finset.eq_empty_of_forall_notMem (fun l hl => by simpa using h l hl)
             simp [this]
    | cons e L ih =>
      intro hL U h
      have a := ih (fun x hx => hL x (by simp [hx])) (U \ e.K) (by
        intro l hl
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hl
        obtain ⟨x, hx, hx'⟩ := h l h1
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hx' h2
        · exact ⟨x, hx, hx'⟩)
      have b : ∑ c ∈ U ∩ e.K, w c ≤ ∑ c ∈ e.K, w c := 
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun c _ _ => hw c)
      have c : ∑ c ∈ U \ e.K, w c + ∑ c ∈ U ∩ e.K, w c = ∑ c ∈ U, w c := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U e.K), Finset.sdiff_union_inter]
      simp only [List.map_cons, List.sum_cons, hL e (by simp)]
      linarith
  have dis : ∀ (L : List (Code C C)), (∀ z ∈ L, z.beta = z.K ∧ z.cap = ∑ c ∈ z.K, w c) → Sep L →
      ∀ U : Finset C, (∀ z ∈ L, z.K ⊆ U) → (L.map Code.cap).sum ≤ ∑ c ∈ U, w c := by
    intro L
    induction L with
    | nil => intro _ _ U _; simpa using Finset.sum_nonneg (fun c _ => hw c)
    | cons z L ih =>
      intro hL hs U h
      have hs' := List.pairwise_cons.mp hs
      have a := ih (fun x hx => hL x (by simp [hx])) hs'.2 (U \ z.K) (by
        intro y hy l hl
        refine Finset.mem_sdiff.mpr ⟨h y (by simp [hy]) hl, fun hz => ?_⟩
        have d := hs'.1 y hy
        rw [(hL z (by simp)).1, (hL y (by simp [hy])).1] at d
        exact Finset.disjoint_left.mp d hz hl)
      have c := Finset.sum_sdiff (f := w) (h z (by simp))
      simp only [List.map_cons, List.sum_cons, (hL z (by simp)).2]
      linarith
  classical
  let U : Finset C := Z.toFinset.biUnion (fun z => z.K)
  refine le_trans (dis Z (fun z hz => (hZ z hz).2) sep U (fun z hz l hl => Finset.mem_biUnion.mpr ⟨z, by simpa using hz, hl⟩)) ?_
  refine sub E (fun e he => (hE e he).2.2) U (fun l hl => ?_)
  obtain ⟨z, hz, hl'⟩ := Finset.mem_biUnion.mp hl
  exact cov z (by simpa using hz) l hl'

/-- The coins of `T` pay any `M` amounts up to `V`, each chosen after the last is paid. -/
def Serves {L : Type} [DecidableEq L] (p : L → ℕ) (V : ℕ) : ℕ → Finset L → Prop
  | 0, _ => True
  | M + 1, T => ∀ v ≤ V, ∃ S ⊆ T, ∑ l ∈ S, p l = v ∧ Serves p V M (T \ S)

section greedy
variable {L : Type} [DecidableEq L] (p : L → ℕ)

theorem mss_erase (T : Finset L) (c : L) (hc : c ∈ T) (s : ℕ) :
    mss (T.erase c) p s + (if p c ≤ s then p c else 0) = mss T p s := by
  unfold mss
  rw [Finset.filter_erase]
  by_cases h : p c ≤ s
  · rw [ite_eq_left h]; exact Finset.sum_erase_add _ _ (Finset.mem_filter.mpr ⟨hc, h⟩)
  · rw [ite_eq_right h, Finset.erase_eq_of_notMem (by simp [h])]; rfl

/-- largest coin first: pays r exactly and keeps the condition for M further payments -/
theorem greedy (V M : ℕ) : ∀ (r : ℕ) (T : Finset L), r ≤ V →
    (∀ s, s ≤ V → M * s + min s r ≤ mss T p s) →
    ∃ S ⊆ T, ∑ l ∈ S, p l = r ∧ ∀ s, s ≤ V → M * s ≤ mss (T \ S) p s := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro T hr h
    by_cases h0 : r = 0
    · subst h0
      exact ⟨∅, by simp, by simp, fun s hs => by have := h s hs; simpa using this⟩
    have hm := h r hr
    have ne : (T.filter (fun l => p l ≤ r)).Nonempty := by
      by_contra hne
      unfold mss at hm
      rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hm
      simp at hm; omega
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ p ne
    obtain ⟨hcT, hcr⟩ := Finset.mem_filter.mp hc
    have flat : ∀ s, p c ≤ s → s ≤ r → mss T p s = mss T p r := by
      intro s h1 h2
      unfold mss
      congr 1
      ext l; simp only [Finset.mem_filter]
      exact ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩,
        fun ⟨a, b⟩ => ⟨a, le_trans (hmax l (Finset.mem_filter.mpr ⟨a, b⟩)) h1⟩⟩
    have hpos : 0 < p c := by
      by_contra hz
      have hz' : p c = 0 := by omega
      have : mss T p r = 0 := by
        unfold mss
        exact Finset.sum_eq_zero (fun l hl => by have := hmax l hl; omega)
      rw [this] at hm; simp at hm; omega
    obtain ⟨S, hS, hsum, hrest⟩ := ih (r - p c) (by omega) (T.erase c) (by omega) (by
      intro s hs
      have e := mss_erase p T c hcT s
      have hs' := h s hs
      by_cases h1 : p c ≤ s
      · rw [ite_eq_left h1] at e
        by_cases h2 : s ≤ r
        · have f := flat s h1 h2
          have : M * s ≤ M * r := Nat.mul_le_mul_left _ h2
          simp only [min_self] at hm
          omega
        · omega
      · rw [ite_eq_right h1] at e; omega)
    have hcS : c ∉ S := fun hx => by have := hS hx; simp at this
    refine ⟨insert c S, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hcT
      · exact Finset.mem_of_mem_erase (hS hx)
    · rw [Finset.sum_insert hcS, hsum]; omega
    · intro s hs
      have : T \ insert c S = T.erase c \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [this]; exact hrest s hs

theorem serves (V : ℕ) : ∀ (M : ℕ) (T : Finset L), (∀ s, s ≤ V → M * s ≤ mss T p s) → Serves p V M T := by
  intro M
  induction M with
  | zero => intro _ _; trivial
  | succ M ih =>
    intro T h v hv
    obtain ⟨S, hS, hsum, hrest⟩ := greedy p V M v T hv (by
      intro s hs
      have := h s hs
      rw [Nat.succ_mul] at this
      have : min s v ≤ s := Nat.min_le_left _ _
      omega)
    exact ⟨S, hS, hsum, ih _ hrest⟩

/-- Coins that serve `M` payments give a family of `M` codes with cap exactly `u v`. -/
theorem Serves.family (u : ℝ) (V v : ℕ) (hv : v ≤ V) : ∀ (M : ℕ) (T : Finset L), Serves p V M T →
    ∃ Z : List (Code L L), (∀ z ∈ Z, Coins (fun l => u * p l) T z ∧ z.cap = u * v) ∧ Sep Z ∧ Z.length = M := by
  intro M
  induction M with
  | zero => intro T _; exact ⟨[], by simp, by simp [Sep], rfl⟩
  | succ M ih =>
    intro T h
    obtain ⟨S, hS, hsum, hrest⟩ := h v hv
    obtain ⟨Z, h1, h2, h3⟩ := ih _ hrest
    refine ⟨⟨S, S, u * v⟩ :: Z, ?_, List.pairwise_cons.mpr ⟨fun z hz => ?_, h2⟩, by simp [h3]⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨⟨hS, rfl, ?_⟩, rfl⟩
        simp only
        rw [← Finset.mul_sum, ← hsum]; push_cast; rfl
      · exact ⟨⟨(h1 z hz).1.1.trans Finset.sdiff_subset, (h1 z hz).1.2⟩, (h1 z hz).2⟩
    · rw [(h1 z hz).1.2.1]
      exact Finset.disjoint_of_subset_right (h1 z hz).1.1 Finset.disjoint_sdiff
end greedy

/-! Upper end: a coin table with mass N s below each s ≤ V and fewer than (N+1) H_V coins -/
section table
theorem mss_add (T : Finset (ℕ × ℕ)) (V n s : ℕ) (hT : ∀ l ∈ T, l.1 ≤ V) :
    mss (T ∪ (range n).image (fun i => (V + 1, i))) Prod.fst s
      = mss T Prod.fst s + (if V + 1 ≤ s then n * (V + 1) else 0) := by
  have hd : Disjoint T ((range n).image (fun i => (V + 1, i))) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl'
    have := hT _ hl
    simp at this
  unfold mss
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_union hd,
    Finset.sum_image (by intro a _ b _ h; simpa using h)]
  by_cases h : V + 1 ≤ s <;> simp [h]

theorem mss_top (T : Finset (ℕ × ℕ)) (V : ℕ) (hT : ∀ l ∈ T, l.1 ≤ V) :
    mss T Prod.fst (V + 1) = mss T Prod.fst V := by
  unfold mss
  rw [Finset.filter_true_of_mem (fun l hl => Nat.le_succ_of_le (hT l hl)), Finset.filter_true_of_mem hT]

theorem table_inv (N : ℕ) : ∀ V : ℕ, ∃ T : Finset (ℕ × ℕ), (∀ l ∈ T, l.1 ≤ V + 1) ∧
    (∀ s, s ≤ V + 1 → N * s ≤ mss T Prod.fst s) ∧ mss T Prod.fst (V + 1) < (N + 1) * (V + 1) ∧
    (T.card : ℝ) ≤ (mss T Prod.fst (V + 1) : ℝ) / (V + 1) + (N + 1) * ∑ i ∈ range V, 1 / ((i : ℝ) + 2) := by
  have card_add : ∀ (T : Finset (ℕ × ℕ)) (W n : ℕ),
      (T ∪ (range n).image (fun i => (W, i))).card ≤ T.card + n := by
    intro T W n
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ?_ _)
    exact le_trans Finset.card_image_le (by simp)
  have mem_add : ∀ (T : Finset (ℕ × ℕ)) (W n : ℕ), (∀ l ∈ T, l.1 ≤ W) →
      ∀ l ∈ T ∪ (range n).image (fun i => (W + 1, i)), l.1 ≤ W + 1 := by
    intro T W n hT l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact Nat.le_succ_of_le (hT l h)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; simp
  intro V
  induction V with
  | zero =>
    have e : ∀ s, mss (∅ : Finset (ℕ × ℕ)) Prod.fst s = 0 := by intro s; simp [mss]
    refine ⟨∅ ∪ (range N).image (fun i => (0 + 1, i)), mem_add ∅ 0 N (by simp), ?_, ?_, ?_⟩
    · intro s hs
      rw [mss_add ∅ 0 N s (by simp), e]
      rcases Nat.eq_zero_or_pos s with h | h
      · simp [h]
      · have : s = 1 := by omega
        simp [this]
    · rw [mss_add ∅ 0 N (0 + 1) (by simp), e]; simp
    · rw [mss_add ∅ 0 N (0 + 1) (by simp), e]
      have := card_add ∅ (0 + 1) N
      simp only [Finset.card_empty, zero_add] at this
      have h2 : (((∅ ∪ (range N).image (fun i => (0 + 1, i)) : Finset (ℕ × ℕ))).card : ℝ) ≤ N := by
        exact_mod_cast this
      simpa using h2
  | succ V ih =>
    obtain ⟨T, h1, h2, h3, h4⟩ := ih
    set F := mss T Prod.fst (V + 1) with hF
    have ex : ∃ n, N * (V + 2) ≤ F + n * (V + 2) := ⟨N, by omega⟩
    obtain ⟨n, hn, hlt⟩ : ∃ n, N * (V + 2) ≤ F + n * (V + 2) ∧ F + n * (V + 2) < (N + 1) * (V + 2) := by
      refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
      · rw [h]; nlinarith
      · have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
        obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := ⟨Nat.find ex - 1, by omega⟩
        rw [hm] at this ⊢
        simp only [Nat.add_sub_cancel, not_le] at this
        nlinarith
    have top : mss (T ∪ (range n).image (fun i => (V + 1 + 1, i))) Prod.fst (V + 1 + 1) = F + n * (V + 2) := by
      rw [mss_add T (V + 1) n _ h1, mss_top T (V + 1) h1]; simp [hF]
    refine ⟨T ∪ (range n).image (fun i => (V + 1 + 1, i)), mem_add T (V + 1) n h1, ?_, ?_, ?_⟩
    · intro s hs
      rcases Nat.lt_or_ge s (V + 1 + 1) with h | h
      · rw [mss_add T (V + 1) n _ h1]
        exact le_trans (h2 s (by omega)) (Nat.le_add_right _ _)
      · have : s = V + 1 + 1 := by omega
        rw [this, top]; exact hn
    · rw [top]; exact hlt
    · rw [top, Finset.sum_range_succ]
      have c : ((T ∪ (range n).image (fun i => (V + 1 + 1, i))).card : ℝ) ≤ T.card + n := by
        exact_mod_cast card_add T (V + 1 + 1) n
      have f : (F : ℝ) ≤ (N + 1) * (V + 1) := by exact_mod_cast le_of_lt h3
      have p1 : (0 : ℝ) < V + 1 := by positivity
      have p2 : (0 : ℝ) < V + 2 := by positivity
      have k : (F : ℝ) / (V + 1) ≤ F / (V + 2) + (N + 1) * (1 / (V + 2)) := by
        rw [mul_one_div, ← add_div, div_le_div_iff₀ p1 p2]
        nlinarith
      have e : (((F + n * (V + 2) : ℕ) : ℝ)) / (((V + 1 : ℕ) : ℝ) + 1) = F / (V + 2) + n := by
        push_cast
        have : (V : ℝ) + 1 + 1 = V + 2 := by ring
        rw [this]; field_simp
      rw [e, mul_add]
      linarith

theorem table (N V : ℕ) : ∃ T : Finset (ℕ × ℕ), (∀ s, s ≤ V + 1 → N * s ≤ mss T Prod.fst s) ∧
    (T.card : ℝ) < (N + 1) * ∑ i ∈ range (V + 1), 1 / ((i : ℝ) + 1) := by
  obtain ⟨T, _, h2, h3, h4⟩ := table_inv N V
  refine ⟨T, h2, lt_of_le_of_lt h4 ?_⟩
  have p1 : (0 : ℝ) < V + 1 := by positivity
  have f : (mss T Prod.fst (V + 1) : ℝ) / (V + 1) < N + 1 := by
    rw [div_lt_iff₀ p1]; exact_mod_cast h3
  rw [Finset.sum_range_succ', mul_add]
  have : ∑ i ∈ range V, 1 / (((i + 1 : ℕ) : ℝ) + 1) = ∑ i ∈ range V, 1 / ((i : ℝ) + 2) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [this]; simp only [Nat.cast_zero, zero_add, div_one, mul_one]
  linarith
end table

theorem serving_table (N V : ℕ) (hV : 0 < V) :
    ∃ T : Finset (ℕ × ℕ), Serves Prod.fst V N T ∧ (T.card : ℝ) < (N + 1) * harmonic V := by
  obtain ⟨V, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hV.ne'
  obtain ⟨T, h1, h2⟩ := table N V
  refine ⟨T, serves _ _ _ _ h1, ?_⟩
  have := harmonic_diff 0 (V + 1)
  simp only [zero_add, harmonic_zero, Rat.cast_zero, sub_zero, Nat.cast_zero] at this
  rwa [Nat.succ_eq_add_one, this]

/-- Proposition 3, lower bound. -/
theorem coins_lower {Lab Id : Type} [DecidableEq Lab] [DecidableEq Id] {ok : Code Lab Id → Prop}
    {T : Finset Lab} (h : Table ok T) (N V : ℕ) (hV : 0 < V)
    (ready : ∀ v : ℕ, 1 ≤ v → v ≤ V → Ready ok N 0 v) : N * (harmonic V : ℝ) ≤ T.card := by
  have := key_floor_int h N 1 V 0 le_rfl Nat.one_pos hV ready
  simpa [harmonic_succ] using this

/-- Proposition 3, upper bound. The coin `(j, i)` has weight `j`. -/
theorem coins_upper (N V : ℕ) (hV : 0 < V) : ∃ T : Finset (ℕ × ℕ),
    Table (Coins (fun c => (c.1 : ℝ)) T) T ∧ (∀ v : ℕ, v ≤ V → Ready (Coins (fun c => (c.1 : ℝ)) T) N 0 v) ∧
    Serves Prod.fst V N T ∧ (T.card : ℝ) < (N + 1) * harmonic V := by
  obtain ⟨T, h1, h2⟩ := serving_table N V hV
  refine ⟨T, coins_table _ (fun c => by positivity) T, fun v hv => ?_, h1, h2⟩
  obtain ⟨Z, a, b, c⟩ := Serves.family Prod.fst 1 V v hv N T h1
  simp only [one_mul] at a
  exact ⟨Z, fun z hz => (a z hz).1, b, c, fun z hz => by simp [(a z hz).2]⟩

/-- With slack, coins in units of `ε v0` are ready at every real amount of the range. -/
theorem coins_slack (N : ℕ) (ε v0 v1 : ℝ) (hε : 0 < ε) (h0 : 0 < v0) (h1 : v0 ≤ v1) :
    ∃ (w : ℕ × ℕ → ℝ) (T : Finset (ℕ × ℕ)), Table (Coins w T) T ∧
      (∀ v, v0 ≤ v → v ≤ v1 → Ready (Coins w T) N ε v) ∧
      (T.card : ℝ) < (N + 1) * harmonic ⌈v1 / v0 / ε⌉₊ := by
  have u : 0 < ε * v0 := by positivity
  have p1 : 0 < v1 := by linarith
  obtain ⟨T, t1, t2⟩ := serving_table N ⌈v1 / v0 / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
  refine ⟨fun c => ε * v0 * c.1, T, coins_table _ (fun c => by positivity) T, fun v a b => ?_, t2⟩
  have pv : 0 < v := by linarith
  obtain ⟨Z, z1, z2, z3⟩ := Serves.family Prod.fst (ε * v0) _ ⌈v / (ε * v0)⌉₊
    (Nat.ceil_mono (by rw [div_div, mul_comm v0 ε]; gcongr)) N T t1
  refine ⟨Z, fun z hz => (z1 z hz).1, z2, z3, fun z hz => ?_⟩
  rw [(z1 z hz).2]
  have lo := Nat.le_ceil (v / (ε * v0))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ v / (ε * v0) by positivity)
  rw [div_le_iff₀ u] at lo
  rw [div_add_one u.ne', lt_div_iff₀ u] at hi
  constructor <;> nlinarith

/-- Single coins on a geometric ladder meet the hypotheses of Proposition 2(i) at k = 1, with one rung
more than its bound at most. -/
theorem few_keys_instance (N m : ℕ) (ε v0 : ℝ) (hε : 0 < ε) (h0 : 0 < v0) :
    ∃ (w : ℕ × ℕ → ℝ) (T : Finset (ℕ × ℕ)), Table (Coins w T) T ∧
      (∀ v, v0 ≤ v → v ≤ v0 * (1 + ε) ^ m → ReadyFew (Coins w T) N 1 ε v) ∧ T.card = N * (m + 1) := by
  refine ⟨fun c => v0 * (1 + ε) ^ c.1, range (m + 1) ×ˢ range N,
    coins_table _ (fun c => by positivity) _, fun v a b => ?_, by simp [mul_comm]⟩
  have ex : ∃ j, v ≤ v0 * (1 + ε) ^ j := ⟨m, b⟩
  have j1 := Nat.find_spec ex
  have j2 : Nat.find ex ≤ m := Nat.find_min' ex b
  have j3 : v0 * (1 + ε) ^ Nat.find ex ≤ (1 + ε) * v := by
    rcases h : Nat.find ex with _ | j
    · simp; nlinarith
    · have := not_le.mp (Nat.find_min ex (m := j) (by omega))
      rw [pow_succ]; nlinarith
  set j := Nat.find ex
  have dis : ((List.range N).map fun i => (⟨{(j, i)}, {(j, i)}, v0 * (1 + ε) ^ j⟩ : Code (ℕ × ℕ) (ℕ × ℕ))).Pairwise
      (fun a b => Disjoint a.K b.K) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by simp; omega))
  refine ⟨_, ⟨?_, List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by simp; omega)), by simp, ?_⟩,
    dis, ?_⟩ <;> intro z hz <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  · refine ⟨?_, rfl, by simp⟩
    simp at hi ⊢; omega
  · exact ⟨j1, j3⟩
  · simp

/-- Without Price the bounds fail: one key is ready for any number of payments at every amount. -/
theorem one_key_without_price (N : ℕ) (ε v : ℝ) (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    Ready (fun z : Code Unit ℕ => z.K ⊆ {()} ∧ 0 ≤ z.cap) N ε v := by
  refine ⟨(List.range N).map fun i => ⟨{()}, {i}, v⟩, ?_,
    List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by simp; omega)), by simp, ?_⟩ <;>
    intro z hz <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  · simpa using hv
  · exact ⟨le_rfl, by nlinarith⟩

/-- The hypotheses allow shared keys: N separate codes of cap 1 all show the key none, each with one key of its own. -/
theorem shared_key (N : ℕ) :
    let c : Fin N → Code (Option (Fin N)) (Fin N) := fun i => ⟨{none, some i}, {i}, 1⟩
    Table (· ∈ Set.range c) univ ∧ Ready (· ∈ Set.range c) N 0 1 := by
  intro c
  have inj : Function.Injective c := fun i j h => by simpa [c] using congrArg Code.beta h
  have len : ∀ L : List (Code (Option (Fin N)) (Fin N)), (∀ z ∈ L, z ∈ Set.range c) →
      (L.map Code.cap).sum = L.length := fun L h => by
    induction L with
    | nil => simp
    | cons z L ih =>
      obtain ⟨i, rfl⟩ := h z (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih fun y hy => h y (by simp [hy]), c]
      push_cast; ring
  refine ⟨⟨?_, fun E Z hE hZ sep cov => ?_⟩, List.ofFn c, by simp, ?_, by simp, by simp [c]⟩
  · rintro _ ⟨i, rfl⟩; simp [c]
  · rw [len E hE, len Z hZ, Nat.cast_le]
    refine (List.Nodup.subperm (sep.imp_of_mem fun {a b} ha _ d e => ?_) fun z hz => ?_).length_le
    · obtain ⟨i, rfl⟩ := hZ a ha
      simp [← e, c] at d
    · obtain ⟨i, rfl⟩ := hZ z hz
      obtain ⟨e, he, h⟩ := cov _ hz (some i) (by simp [c])
      obtain ⟨j, rfl⟩ := hE e he
      obtain rfl : i = j := by simpa [c] using h
      exact he
  · exact List.pairwise_ofFn.mpr fun i j h => by simpa [c] using h.ne

end KeyTable
#print axioms KeyTable.coins_lower
#print axioms KeyTable.coins_upper
#print axioms KeyTable.coins_slack
#print axioms KeyTable.few_keys_instance
#print axioms KeyTable.one_key_without_price
#print axioms KeyTable.shared_key
