import Quantum.Proof.WalkCallSlice
/-! # Weights on databases

ρ gives the weight of each database. Gain says what one query does to the roots of the weights of sets of databases. -/
noncomputable section
namespace Vrf.Database
open Classical Finset Compressed Common.Walk
variable {C V ι : Type} [Fintype C] [Fintype V] {ρ ρ' : DB C V → ℝ} {j : C}

def wt (A : DB C V → Prop) (ρ : DB C V → ℝ) : ℝ := ∑ D, if A D then ρ D else 0
/-- Each database of weight has at most n entries. -/
def Few (n : ℕ) (ρ : DB C V → ℝ) : Prop := ∀ D, ρ D ≠ 0 → (entries D).card ≤ n
/-- A new value leads into A from inside A, from inside H, not at all, or from inside G with chance g. -/
def Sorts (n : ℕ) (A G H : DB C V → Prop) (g : ℝ) : Prop := ∀ (E : DB C V) j, E j = none → (entries E).card ≤ n →
  (A E ∧ ∀ u, A (E.put j u)) ∨ (H E ∧ ∀ u, H (E.put j u)) ∨ (¬ A E ∧ ∀ u, ¬ A (E.put j u)) ∨
    (¬ A E ∧ G E ∧ (∀ u, G (E.put j u)) ∧ (Compressed.chance {u | A (E.put j u)} : ℝ) ≤ g)
structure Gain (ρ ρ' : DB C V → ℝ) : Prop where
  same : wt (fun _ => True) ρ' = wt (fun _ => True) ρ
  few : ∀ n, Few n ρ → Few (n + 1) ρ'
  root : ∀ n A G H g, Few n ρ → Sorts n A G H g → √(wt A ρ') ≤ √(wt A ρ) + 2 * √g * √(wt G ρ) + √(wt H ρ)
/-- The weight of the databases that equal E off the cell j. -/
def tot (j : C) (ρ : DB C V → ℝ) (E : DB C V) : ℝ := ρ E + ∑ u, ρ (E.put j u)
def held (j : C) (ρ : DB C V → ℝ) (E : DB C V) (L : Set V) : ℝ := ∑ u, if u ∈ L then ρ (E.put j u) else 0
/-- A query at the cell j. -/
def Hop (j : C) (ρ ρ' : DB C V → ℝ) : Prop := ∀ E : DB C V, E j = none → tot j ρ' E = tot j ρ E ∧
  ∀ (L : Set V) (g : ℝ), (Compressed.chance L : ℝ) ≤ g → √(held j ρ' E L) ≤ √(held j ρ E L) + 2 * √g * √(tot j ρ E)

theorem root_sum [Fintype ι] {x' x y z : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, √(x' i) ≤ √(x i) + c * √(y i) + √(z i)) : √(∑ i, x' i) ≤ √(∑ i, x i) + c * √(∑ i, y i) + √(∑ i, z i) := by
  have k := minkowski3 x y z hx hy hz 1 c zero_le_one hc
  simp only [one_mul] at k
  exact Real.sqrt_le_iff.2 ⟨by positivity, (sum_le_sum fun i _ => (Real.sqrt_le_iff.1 (h i)).2).trans k⟩
theorem wt_nonneg (h : ∀ D, 0 ≤ ρ D) (A) : 0 ≤ wt A ρ := sum_nonneg fun D _ => by split_ifs; exacts [h D, le_rfl]
theorem wt_sum [Fintype ι] (A) (ρ : ι → DB C V → ℝ) : wt A (fun D => ∑ i, ρ i D) = ∑ i, wt A (ρ i) := by
  unfold wt; rw [sum_comm]; exact sum_congr rfl fun D _ => by split_ifs <;> simp
theorem wt_mono (h : ∀ D, 0 ≤ ρ D) {A A' : DB C V → Prop} (l : ∀ D, ρ D ≠ 0 → A D → A' D) : wt A ρ ≤ wt A' ρ :=
  sum_le_sum fun D _ => by
    by_cases z : ρ D = 0
    · simp [z]
    · split_ifs with a b
      exacts [le_rfl, (b (l D z a)).elim, h D, le_rfl]
theorem Gain.refl (ρ : DB C V → ℝ) : Gain ρ ρ :=
  ⟨rfl, fun _ h D e => (h D e).trans (Nat.le_succ _), fun _ _ _ _ _ _ _ => by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)⟩
theorem Few.part [Fintype ι] {ρ : ι → DB C V → ℝ} {n} (f : Few n fun D => ∑ i, ρ i D) (h0 : ∀ i D, 0 ≤ ρ i D) (i) :
    Few n (ρ i) := fun D e => f D fun z => e ((sum_eq_zero_iff_of_nonneg fun i _ => h0 i D).1 z i (mem_univ i))
theorem Gain.sum [Fintype ι] {ρ ρ' : ι → DB C V → ℝ} (h0 : ∀ i D, 0 ≤ ρ i D) (h : ∀ i, Gain (ρ i) (ρ' i)) :
    Gain (fun D => ∑ i, ρ i D) fun D => ∑ i, ρ' i D := by
  have part {n} (f : Few n fun D => ∑ i, ρ i D) := f.part h0
  refine ⟨by simp only [wt_sum, (h _).same], fun n f D e => ?_, fun n A G H g f s => ?_⟩
  · obtain ⟨i, _, e⟩ := exists_ne_zero_of_sum_ne_zero e
    exact (h i).few n (part f i) D e
  · simp only [wt_sum]
    exact root_sum (by positivity) (fun i => wt_nonneg (h0 i) _) (fun i => wt_nonneg (h0 i) _) (fun i => wt_nonneg (h0 i) _)
      fun i => (h i).root n A G H g (part f i) s
theorem mem_entries {D : DB C V} {a : C × V} : a ∈ entries D ↔ D a.1 = some a.2 := by simp [entries]
theorem entries_put {E : DB C V} (h : E j = none) (u : V) : entries (E.put j u) = insert (j, u) (entries E) := by
  ext ⟨c, v⟩
  rw [mem_insert, mem_entries, mem_entries]
  by_cases e : c = j
  · subst e; simp [DB.put, h, eq_comm]
  · simp [DB.put, e]
theorem few_of_tot {n} (f : Few n ρ) {E : DB C V} (h : E j = none) (z : tot j ρ E ≠ 0) : (entries E).card ≤ n := by
  by_cases a : ρ E = 0
  · rw [tot, a, zero_add] at z
    obtain ⟨u, _, e⟩ := exists_ne_zero_of_sum_ne_zero z
    exact (card_le_card (by rw [entries_put h]; exact subset_insert _ _)).trans (f _ e)
  · exact f E a
/-- The weight in A of the databases that equal E off j. -/
def part (j : C) (A : DB C V → Prop) (ρ : DB C V → ℝ) (E : DB C V) : ℝ :=
  if E j = none then (if A E then ρ E else 0) + ∑ u, if A (E.put j u) then ρ (E.put j u) else 0 else 0
omit [Fintype C] in
theorem part_nonneg (h : ∀ D, 0 ≤ ρ D) (A) (E : DB C V) : 0 ≤ part j A ρ E := by
  have := h E
  have : 0 ≤ ∑ u, if A (E.put j u) then ρ (E.put j u) else 0 := sum_nonneg fun u _ => by split_ifs; exacts [h _, le_rfl]
  unfold part; split_ifs <;> linarith
omit [Fintype C] in
theorem part_le (h : ∀ D, 0 ≤ ρ D) (A) {E : DB C V} (e : E j = none) : part j A ρ E ≤ tot j ρ E := by
  rw [part, if_pos e]
  exact add_le_add (by split_ifs; exacts [le_rfl, h _]) (sum_le_sum fun u _ => by split_ifs; exacts [le_rfl, h _])
theorem Hop.gain (h0 : ∀ D, 0 ≤ ρ D) (h0' : ∀ D, 0 ≤ ρ' D) (h : Hop j ρ ρ') : Gain ρ ρ' := by
  have e (A ρ) : wt A ρ = ∑ E : DB C V, part j A ρ E := sum_split j _
  refine ⟨?_, fun n f D e => ?_, fun n A G H g f s => ?_⟩
  · rw [e, e]
    refine sum_congr rfl fun E _ => ?_
    by_cases hE : E j = none
    · simpa [part, tot, hE] using (h E hE).1
    · simp [part, hE]
  · have hE : D.drop j j = none := by simp [DB.drop]
    have s0 : 0 ≤ ∑ u, ρ' ((D.drop j).put j u) := sum_nonneg fun u _ => h0' _
    have p := (h0' D).lt_of_ne' e
    cases c : D j with
    | none =>
      have s1 : 0 ≤ ∑ u, ρ' (D.put j u) := sum_nonneg fun u _ => h0' _
      exact (few_of_tot f c (by rw [← (h D c).1, tot]; linarith)).trans (Nat.le_succ _)
    | some u =>
      have eD : (D.drop j).put j u = D := by simp [DB.put, DB.drop, ← c]
      have s1 := single_le_sum (f := fun u => ρ' ((D.drop j).put j u)) (fun u _ => h0' _) (mem_univ u)
      have s2 := h0' (D.drop j)
      have := few_of_tot f hE (by rw [← (h _ hE).1, tot]; simp only [eD] at s1; linarith)
      rw [← eD, entries_put hE]
      exact (card_insert_le _ _).trans (by omega)
  simp only [e]
  refine root_sum (by positivity) (part_nonneg h0 _) (part_nonneg h0 _) (part_nonneg h0 _) fun E => ?_
  by_cases hE : E j = none
  swap
  · simp [part, hE]
  obtain ⟨t, l⟩ := h E hE
  have top := Real.sqrt_le_sqrt ((part_le h0' A hE).trans_eq t)
  have p1 := Real.sqrt_nonneg (part j A ρ E)
  have p2 : 0 ≤ 2 * √g * √(part j G ρ E) := by positivity
  have p3 := Real.sqrt_nonneg (part j H ρ E)
  have full {A : DB C V → Prop} (a : A E) (b : ∀ u, A (E.put j u)) : part j A ρ E = tot j ρ E := by simp [part, tot, hE, a, b]
  by_cases z : tot j ρ E = 0
  · rw [z, Real.sqrt_zero] at top; linarith
  rcases s E j hE (few_of_tot f hE z) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d⟩
  · rw [full a b]; linarith
  · rw [full a b]; linarith
  · rw [show part j A ρ' E = 0 by simp [part, a, b], Real.sqrt_zero]; linarith
  · have q (ρ) : part j A ρ E = held j ρ E {u | A (E.put j u)} := by simp [part, held, hE, a]
    rw [q, q, full b c]
    linarith [l _ g d]
end Vrf.Database
