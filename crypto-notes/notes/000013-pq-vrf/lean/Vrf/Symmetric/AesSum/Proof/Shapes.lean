import Vrf.Symmetric.AesSum.Proof.ForestBase
/-! # Cycles and trees among edges: they exist, and they are rare -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Finset
open scoped ENNReal
variable {X Z : Type}

theorem Near.symm {c c' u w : X} (h : Near c c' u w) : Near c c' w u := by unfold Near at *; grind
theorem Near.trans {c c' u w x : X} (h : Near c c' u w) (h' : Near c c' w x) : Near c c' u x := by unfold Near at *; grind
theorem Chain.near {c c' u u' w : X} {l : List (X × X)} (h : Near c c' u u') (h' : Chain c c' u' l w) : Chain c c' u l w := by
  cases l with
  | nil => exact h.trans h'
  | cons e l => exact h'.imp (.imp_left h.trans) (.imp_left h.trans)
/-- A walk through an edge can start at either end of it. -/
theorem Chain.suffix (g : Z → X × X) {c c' w : X} {z : Z} {l : List Z} : ∀ {u}, Chain c c' u (l.map g) w → z ∈ l →
    (∃ l', l' <:+ l ∧ Chain c c' (g z).1 (l'.map g) w) ∧ ∃ l', l' <:+ l ∧ Chain c c' (g z).2 (l'.map g) w := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons a l ih =>
    intro u h hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases h with h | h
      · exact ⟨⟨_, List.suffix_rfl, .inl ⟨.inl rfl, h.2⟩⟩, _, List.suffix_cons _ _, h.2⟩
      · exact ⟨⟨_, List.suffix_cons _ _, h.2⟩, _, List.suffix_rfl, .inr ⟨.inl rfl, h.2⟩⟩
    · obtain ⟨⟨l1, h1, h1'⟩, l2, h2, h2'⟩ := h.elim (fun h => ih h.2 hz) fun h => ih h.2 hz
      exact ⟨⟨l1, h1.trans (List.suffix_cons _ _), h1'⟩, l2, h2.trans (List.suffix_cons _ _), h2'⟩

theorem exists_chain (g : Z → X × X) (l : List Z) {c c' u w : X} (h : Joined ((c, c') :: l.map g) u w) :
    ∃ l' : List Z, l'.Nodup ∧ l' ⊆ l ∧ Chain c c' u (l'.map g) w := by
  refine (h (fun x => ∃ l' : List Z, l'.Nodup ∧ l' ⊆ l ∧ Chain c c' x (l'.map g) w) ?_).2
    ⟨[], .nil, List.nil_subset _, .inl rfl⟩
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨fun ⟨l', h1, h2, h3⟩ => ⟨l', h1, h2, h3.near (.inr (.inr ⟨rfl, rfl⟩))⟩,
      fun ⟨l', h1, h2, h3⟩ => ⟨l', h1, h2, h3.near (.inr (.inl ⟨rfl, rfl⟩))⟩⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  constructor <;> rintro ⟨l', h1, h2, h3⟩ <;> by_cases hm : z ∈ l'
  · obtain ⟨l2, h4, h5⟩ := (h3.suffix g hm).2
    exact ⟨l2, h1.sublist h4.sublist, fun _ h => h2 (h4.subset h), h5⟩
  · exact ⟨z :: l', .cons hm h1, List.cons_subset.2 ⟨hz, h2⟩, .inr ⟨.inl rfl, h3⟩⟩
  · obtain ⟨l2, h4, h5⟩ := (h3.suffix g hm).1
    exact ⟨l2, h1.sublist h4.sublist, fun _ h => h2 (h4.subset h), h5⟩
  · exact ⟨z :: l', .cons hm h1, List.cons_subset.2 ⟨hz, h2⟩, .inl ⟨.inl rfl, h3⟩⟩
/-- A new point whose edge is spanned closes a cycle of distinct points. -/
theorem exists_cycle (g : Z → X × X) (l : List Z) {c c' : X} {z : Z} (hz : z ∉ l)
    (h : Joined ((c, c') :: l.map g) (g z).1 (g z).2) :
    ∃ t ≤ l.length, ∃ e : Fin (t + 1) → Z, Function.Injective e ∧ (∀ i, e i ∈ z :: l) ∧ Cycle c c' (g ∘ e) := by
  obtain ⟨l', h1, h2, h3⟩ := exists_chain g l h.symm
  refine ⟨l'.length, (List.subperm_of_subset h1 h2).length_le, (z :: l').get,
    List.nodup_iff_injective_get.1 (List.nodup_cons.2 ⟨fun h => hz (h2 h), h1⟩),
    fun i => List.cons_subset_cons z h2 (List.get_mem _ _), ?_⟩
  have : List.ofFn (Fin.tail (g ∘ (z :: l').get)) = l'.map g :=
    (List.map_ofFn (f := l'.get) (g := g)).symm.trans (by rw [List.ofFn_get])
  unfold Cycle
  rw [this]; exact h3

theorem mean_le_of_card {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) {k : ℕ} (h : (univ.filter E).card ≤ k) :
    mean (unif A) (fun a => ind (E a)) ≤ .ofReal (k / (Fintype.card A : ℝ)) := by
  rw [mean_unif, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  simp only [ind, sum_boole]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

variable [Fintype X]
theorem card_near (c c' : X) : (univ.filter fun z : X × X => Near c c' z.1 z.2).card ≤ Fintype.card X + 2 := by
  refine (card_le_card (t := insert (c, c') (insert (c', c) (univ.image fun x => (x, x)))) fun z hz => ?_).trans
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))
  obtain ⟨u, w⟩ := z
  rcases (mem_filter.1 hz).2 with h | h | h <;> simp_all
/-- The walks along t edges, with their two ends. -/
def chains (c c' : X) (t : ℕ) : Finset (X × (Fin t → X × X) × X) :=
  univ.filter fun z => Chain c c' z.1 (List.ofFn z.2.1) z.2.2
theorem card_chains (c c' : X) (t : ℕ) : (chains c c' t).card ≤ 2 ^ t * (Fintype.card X + 2) ^ (t + 1) := by
  induction t with
  | zero =>
    refine (card_le_card_of_injOn (fun z => (z.1, z.2.2)) (fun z hz => ?_) fun z _ z' _ h => ?_).trans
      ((card_near c c').trans (by simp))
    · simpa [chains, Chain] using hz
    · exact Prod.ext (congrArg (·.1) h) (Prod.ext (Subsingleton.elim _ _) (congrArg (·.2) h))
  | succ t ih =>
    set A := (univ.filter fun z : X × X => Near c c' z.1 z.2) ×ˢ chains c c' t with hA
    have h1 : A.card ≤ (Fintype.card X + 2) * (2 ^ t * (Fintype.card X + 2) ^ (t + 1)) := by
      rw [hA, card_product]; exact Nat.mul_le_mul (card_near c c') ih
    have h2 : chains c c' (t + 1) ⊆ A.image (fun z => (z.1.1, Fin.cons (z.1.2, z.2.1) z.2.2.1, z.2.2.2)) ∪
        A.image (fun z => (z.1.1, Fin.cons (z.2.1, z.1.2) z.2.2.1, z.2.2.2)) := by
      rintro ⟨u, e, w⟩ hz
      have := (mem_filter.1 hz).2
      rw [List.ofFn_succ] at this
      rcases this with h | h
      · exact mem_union_left _ (mem_image.2 ⟨((u, (e 0).1), (e 0).2, Fin.tail e, w),
          mk_mem_product (mem_filter.2 ⟨mem_univ _, h.1⟩) (mem_filter.2 ⟨mem_univ _, h.2⟩), by simp⟩)
      · exact mem_union_right _ (mem_image.2 ⟨((u, (e 0).2), (e 0).1, Fin.tail e, w),
          mk_mem_product (mem_filter.2 ⟨mem_univ _, h.1⟩) (mem_filter.2 ⟨mem_univ _, h.2⟩), by simp⟩)
    refine (card_le_card h2).trans ((card_union_le _ _).trans
      ((add_le_add (card_image_le.trans h1) (card_image_le.trans h1)).trans_eq (by ring)))

/-- Breadth first: the least index whose block has an edge to a block outside never falls. -/
theorem exists_search [Nonempty Z] (g : Z → X × X) (l : List Z) (u : X) (i : ℕ) (h : i < size (l.map g) u) :
    ∃ (v : ℕ → X) (p : ℕ → ℕ) (e : ℕ → Z), v 0 = u ∧ (∀ k < i, ∀ k' < i, e k = e k' → k = k') ∧
      (∀ k < i, e k ∈ l ∧ p k ≤ k ∧ (g (e k) = (v (p k), v (k + 1)) ∨ g (e k) = (v (k + 1), v (p k)))) ∧
      (∀ k' < i, ∀ k ≤ k', p k ≤ p k') ∧
      ∀ k < i, ∀ j < p k, ∀ z ∈ l, ∀ x, g z = (v j, x) ∨ g z = (x, v j) → ∃ j' ≤ i, v j' = x := by
  induction i with
  | zero => exact ⟨fun _ => u, id, fun _ => Classical.arbitrary Z, rfl, by simp, by simp, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨v, p, e, h0, h1, h2, h3, h4⟩ := ih (by omega)
    have hex : ∃ j, j ≤ i ∧ ∃ z ∈ l, ∃ x, (g z = (v j, x) ∨ g z = (x, v j)) ∧ ∀ j' ≤ i, v j' ≠ x := by
      by_contra hno
      push Not at hno
      have : comp (l.map g) u ⊆ (range (i + 1)).image v := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := (mem_comp.1 hw (fun x => ∃ j ≤ i, v j = x) (by
          intro a ha
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
          exact ⟨fun ⟨j, hj, hv⟩ => hno j hj z hz _ (.inl (by rw [hv])),
            fun ⟨j, hj, hv⟩ => hno j hj z hz _ (.inr (by rw [hv]))⟩)).1 ⟨0, Nat.zero_le _, h0⟩
        exact mem_image_of_mem _ (mem_range.2 (by omega))
      have := (card_le_card this).trans card_image_le
      rw [card_comp, card_range] at this; omega
    obtain ⟨hj, z, hz, x, hx, hout⟩ := Nat.find_spec hex
    have hmin := fun j => @Nat.find_min _ _ hex j
    generalize Nat.find hex = j at hj hx hmin
    have hp : ∀ k < i, p k ≤ j := fun k hk => not_lt.1 fun hlt => by
      obtain ⟨j', h5, h6⟩ := h4 k hk j hlt z hz x hx
      exact hout j' h5 h6
    have hnew : ∀ k < i, e k ≠ z := by
      rintro k hk rfl
      obtain ⟨-, h5, h6⟩ := h2 k hk
      have := hout (p k) (by omega)
      have := hout (k + 1) hk
      grind
    have hv : ∀ k ≤ i, Function.update v (i + 1) x k = v k := fun k hk => Function.update_of_ne (by omega) _ _
    have hp' : ∀ k ≤ i, Function.update p i j k ≤ j := fun k hk => by
      rcases hk.lt_or_eq with hk | rfl
      · rw [Function.update_of_ne hk.ne]; exact hp k hk
      · rw [Function.update_self]
    refine ⟨Function.update v (i + 1) x, Function.update p i j, Function.update e i z, by simpa using h0, ?_, ?_, ?_, ?_⟩
    · intro k hk k' hk' he
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | hk'
      · rw [Function.update_of_ne hk.ne, Function.update_of_ne hk'.ne] at he; exact h1 _ hk _ hk' he
      · rw [Function.update_of_ne hk.ne, hk', Function.update_self] at he; exact absurd he (hnew _ hk)
      · rw [Function.update_of_ne hk'.ne, Function.update_self] at he; exact absurd he.symm (hnew _ hk')
      · exact hk'.symm
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · have := h2 k hk
        simp only [Function.update_of_ne hk.ne]
        rwa [hv _ (by omega), hv _ hk]
      · simp only [Function.update_self]
        rw [hv _ hj]; exact ⟨hz, hj, hx⟩
    · intro k' hk' k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · rw [Function.update_of_ne hk'.ne, Function.update_of_ne (by omega)]; exact h3 _ hk' _ hk
      · rw [Function.update_self]; exact hp' k hk
    · intro k hk j' hj' z' hz' x' hx'
      have hlt : j' < j := hj'.trans_le (hp' k (by omega))
      rw [hv _ (by omega)] at hx'
      have := hmin j' hlt
      push Not at this
      obtain ⟨j'', h5, h6⟩ := this (by omega) z' hz' x' hx'
      exact ⟨j'', by omega, (hv _ h5).trans h6⟩

variable [Nonempty X]
theorem cycle_rare (c c' : X) (t : ℕ) : mean (unif (Fin (t + 1) → X × X)) (fun e => ind (Cycle c c' e)) ≤
    .ofReal ((2 * ((Fintype.card X : ℝ) + 2) / (Fintype.card X : ℝ) ^ 2) ^ (t + 1) / 2) := by
  refine (mean_le_of_card _ ((card_le_card_of_injOn (fun e => ((e 0).2, Fin.tail e, (e 0).1)) (fun e he => ?_)
    fun e _ e' _ h => ?_).trans (card_chains c c' t))).trans_eq (congrArg _ ?_)
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
  · simp only [Prod.mk.injEq] at h
    rw [← Fin.cons_self_tail e, ← Fin.cons_self_tail e', h.2.1, Prod.ext h.2.2 h.1]
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [div_pow, mul_pow, mul_pow, ← pow_mul]; ring
omit [Nonempty X] in
theorem exists_tree (g : Z → X × X) (l : List Z) {u : X} {t : ℕ} (h : t < size (l.map g) u) :
    ∃ e : Fin t → Z, Function.Injective e ∧ (∀ i, e i ∈ l) ∧ Tree (g ∘ e) := by
  rcases l with _ | ⟨z, l⟩
  · obtain rfl : t = 0 := by simpa [size_nil] using h
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => u, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have : Nonempty Z := ⟨z⟩
  obtain ⟨v, p, e, -, h1, h2, h3, -⟩ := exists_search g _ u t h
  exact ⟨fun i => e i, fun i j h => Fin.ext (h1 _ i.2 _ j.2 h), fun i => (h2 _ i.2).1, fun i => v i,
    fun i => ⟨p i, by have := (h2 _ i.2).2.1; omega⟩, fun i j h => h3 _ j.2 _ h, fun i => (h2 _ i.2).2.2⟩

theorem card_monotone (t : ℕ) : (univ.filter fun p : Fin t → Fin (t + 1) => Monotone p).card ≤ 4 ^ t := by
  have hs : ∀ p : Fin t → Fin (t + 1), Monotone p → StrictMono fun i : Fin t => (p i : ℕ) + i :=
    fun p hp i j h => Nat.add_lt_add_of_le_of_lt (hp h.le) h
  refine (card_le_card_of_injOn (t := (range (2 * t)).powerset) (fun p => univ.image fun i : Fin t => (p i : ℕ) + i)
    (fun p _ => ?_) fun p hp q hq h => ?_).trans_eq (by rw [card_powerset, card_range, pow_mul]; rfl)
  · refine mem_powerset.2 (image_subset_iff.2 fun i _ => mem_range.2 ?_)
    omega
  · have := (StrictMono.range_inj (hs p (mem_filter.1 hp).2) (hs q (mem_filter.1 hq).2)).1
      (by simpa using congrArg (fun s : Finset ℕ => (s : Set ℕ)) h)
    exact funext fun i => Fin.ext (Nat.add_right_cancel (congrFun this i))
theorem tree_rare (t : ℕ) : mean (unif (Fin t → X × X)) (fun e => ind (Tree e)) ≤
    .ofReal (Fintype.card X * (8 / (Fintype.card X : ℝ)) ^ t) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine (mean_le_of_card (k := Fintype.card X ^ (t + 1) * (4 ^ t * 2 ^ t)) _ ?_).trans_eq (congrArg _ ?_)
  · refine (card_le_card (t := ((univ : Finset (Fin (t + 1) → X)) ×ˢ
      (univ.filter fun p : Fin t → Fin (t + 1) => Monotone p) ×ˢ (univ : Finset (Fin t → Bool))).image
        fun z i => if z.2.2 i then (z.1 (z.2.1 i), z.1 i.succ) else (z.1 i.succ, z.1 (z.2.1 i))) fun e he => ?_).trans
      (card_image_le.trans ?_)
    · obtain ⟨v, p, hp, h⟩ := (mem_filter.1 he).2
      refine mem_image.2 ⟨(v, p, fun i => decide (e i = (v (p i), v i.succ))), by simpa using hp, funext fun i => ?_⟩
      have := h i
      grind
    · simp only [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      gcongr
      exact card_monotone t
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [← mul_pow, div_pow, mul_pow (Fintype.card X : ℝ)]; field_simp; norm_num; ring
omit [Nonempty X] in
theorem size_cons_le {L : List (X × X)} {t : ℕ} (h : ∀ u, size L u ≤ t) (e : X × X) (u : X) : size (e :: L) u ≤ 2 * t := by
  rw [← card_comp]
  by_cases h' : Joined L e.1 u ∨ Joined L e.2 u
  · rw [comp_cons_in h', two_mul]; exact (card_union_le _ _).trans (add_le_add (h _) (h _))
  · rw [comp_cons_out h']; exact (h u).trans (by omega)
end Vrf.Symmetric.AesSum
