import Choiceless.Tests.Twist.Sums
/-! The run of the program on a system without labels, and the number of its objects. -/
namespace Choiceless.Tests.Twist.Graph
open Finset HF FirstOrder
open scoped Classical
noncomputable section

variable (G : Graph)

/-- The sum of `f` over the first `i` vertices. -/
def sumBefore (f : G.V → ZMod 2) (i : ℕ) : ZMod 2 := ∑ v, if (G.rankV v : ℕ) < i then f v else 0

def links (i : ℕ) : Finset G.Obj := univ.image fun u : G.E × ZMod 2 => pr (G.unknown u.1 u.2) <| set <|
  link (G.total (G.rankE u.1) i)
    (shifted (G.sumBefore (fun v => if v ∈ G.ends u.1 then u.2 else 0) i) (G.total (G.rankE u.1 + 1) i))

/-- The memory after `i` vertices and `j` edges. -/
def stage (i j : ℕ) : G.Obj :=
  memory (G.verticesFrom i) (G.edgesFrom j)
    (link (G.total G.k i) (shifted (G.sumBefore G.c i) (G.total j i))) (G.links i)

variable {G} {f : G.V → ZMod 2} {v : G.V} {e : G.E} {i j : ℕ}

theorem sumBefore_zero : G.sumBefore f 0 = 0 := by simp [sumBefore]

theorem sumBefore_succ : G.sumBefore f (G.rankV v + 1) = G.sumBefore f (G.rankV v) + f v := by
  rw [← (sum_ite_eq' univ v f).trans (ite_eq_left (mem_univ v)), sumBefore, sumBefore, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  simp only [← G.rankV.injective.eq_iff, Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem sumBefore_end : G.sumBefore f G.n = ∑ v, f v := sum_congr rfl fun v _ => ite_eq_left (G.rankV v).2

/-- Each edge has two ends, so its unknowns give the same link at the top level. -/
theorem sumBefore_ends (s : ZMod 2) : G.sumBefore (fun v => if v ∈ G.ends e then s else 0) G.n = 0 := by
  rw [sumBefore_end, sum_ite_mem, univ_inter, sum_const, G.two, two_nsmul, CharTwo.add_self_eq_zero]

theorem total_succ : G.total j (G.rankV v + 1) = add (G.total j (G.rankV v)) (G.sumAt j v) := by
  rw [total, dite_eq_left (G.rankV v).2, Fin.eta, Equiv.symm_apply_apply]

theorem next_zero : next G.input 0 = G.stage 0 0 := by
  rw [next, ite_eq_left rfl, start, stage, equations_eq, unknowns_eq]
  simp [total, sumBefore_zero, links, edgesFrom, image_image, Function.comp_def]

theorem set_eq_zero {A : Type} {s : Finset (HF A)} : set s = 0 ↔ s = ∅ := set_inj

theorem next_vertex : next G.input (G.stage (G.rankV v) 0) = G.stage (G.rankV v + 1) 0 := by
  have more : G.verticesFrom (G.rankV v) ≠ ∅ := ne_empty_of_mem (mem_verticesFrom.2 ⟨v, 0, le_rfl, rfl⟩)
  simp only [next, stage, memory, pr_ne_zero, fst_pr, snd_pr, elems_set, set_eq_zero, more, ite_false, not_false_iff,
    ite_true, nextVertex, first_vertex, other_vertices, twistLink_eq, addLinks_link total_ne sumAt_ne, add_shifted,
    total_succ, sumBefore_succ, links, image_image, Function.comp_def, edgeLink_eq]

theorem next_edge : next G.input (G.stage G.n (G.rankE e)) = G.stage G.n (G.rankE e + 1) := by
  have more : G.edgesFrom (G.rankE e) ≠ ∅ := ne_empty_of_mem (unknown_mem (s := 0).2 le_rfl)
  simp only [next, stage, memory, pr_ne_zero, fst_pr, snd_pr, elems_set, set_eq_zero, more, ite_false, not_false_iff,
    ite_true, nextEdge, verticesFrom_end, not_true, other_edges]
  congr 4
  refine biUnion_const ⟨_, mem_filter.2 ⟨mem_image.2 ⟨(e, 0), mem_univ _, rfl⟩, by simp [mem_first_edge]⟩⟩
    fun u hu => ?_
  obtain ⟨⟨⟨e', s⟩, -, rfl⟩, first⟩ := (mem_filter.1 hu).imp_left mem_image.1
  obtain rfl : e' = e := by simpa [mem_first_edge] using first
  simp only [snd_pr, elems_set, sumBefore_ends, shifted_zero, compose_link total_ne]

theorem done_end : Done G.input (G.stage G.n G.k) := by
  simp [Done, stage, memory, pr_ne_zero, verticesFrom_end, edgesFrom_end, set_eq_zero]

theorem next_of_done {𝔄 : FinStructure (linearWithOrder 2)} {X : HF 𝔄.Elem} (h : Done 𝔄 X) : next 𝔄 X = X := by
  simp [next, h.1, h.2.1, h.2.2]

theorem iterate_vertices (le : i ≤ G.n) : (next G.input)^[i + 1] 0 = G.stage i 0 := by
  induction i with
  | zero => exact next_zero
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simpa using next_vertex (v := G.rankV.symm ⟨i, le⟩)

theorem iterate_edges (le : j ≤ G.k) : (next G.input)^[G.n + j + 1] 0 = G.stage G.n j := by
  induction j with
  | zero => exact iterate_vertices le_rfl
  | succ j ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih (by omega)]
    simpa using next_edge (e := G.rankE.symm ⟨j, le⟩)

theorem untwisted_end : Untwisted G.input (G.stage G.n G.k) ↔ ∑ v, G.c v = 0 := by
  have ne : G.total G.k G.n 0 ≠ G.total G.k G.n 1 := total_ne
  simp only [Untwisted, stage, memory, fst_pr, snd_pr, elems_set, sumBefore_end]
  induction ∑ v, G.c v using bits <;> simp [link, shifted, ne, ne.symm]

/-! ## Few objects -/

/-- A bound on the number of objects, for inputs with fewer than `x` elements. -/
def bound {R : Type} [Semiring R] (x : R) : R :=
  (fun b => (b + 3) ^ 8)^[3]
    ((fun b => (b + 3) ^ 8)^[3] (x + 1 + x * x + x + x + x * (x * 2) + x * (x * 4 + x * 2)) + x)

theorem eval_bound (q : Polynomial ℕ) (n : ℕ) : (bound q).eval n = bound (q.eval n) := by
  simp only [bound, Function.iterate_succ, Function.iterate_zero, Function.comp, id, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]

theorem card_bounds : G.n < G.input.size + 1 ∧ G.k < G.input.size + 1 ∧
    Fintype.card (Σ v, G.At v → ZMod 2) < G.input.size + 1 := by
  have vertices : G.n ≤ Fintype.card (Σ v, G.At v → ZMod 2) :=
    (Fintype.card_fin G.n).symm.trans_le <| Fintype.card_le_of_surjective (fun q => G.rankV q.1)
      fun i => ⟨⟨G.rankV.symm i, 0⟩, by simp⟩
  have edges : G.k ≤ Fintype.card (G.E × ZMod 2) :=
    (Fintype.card_fin G.k).symm.trans_le <| Fintype.card_le_of_surjective (fun u => G.rankE u.1)
      fun i => ⟨⟨G.rankE.symm i, 0⟩, by simp⟩
  have size : G.input.size = Fintype.card (G.E × ZMod 2) + Fintype.card (Σ v, G.At v → ZMod 2) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (.refl _)
  omega

/-- There are two sets at each level of each nest. -/
theorem exists_totals {D : Set G.Obj} {b : ℕ} (hD : IsDomain D) (small : D.ncard ≤ b)
    (sums : ∀ j ≤ G.k, ∀ v s, G.sumAt j v s ∈ D) (n : ℕ) :
    ∃ D', IsDomain D' ∧ D ⊆ D' ∧ (∀ i ≤ n, ∀ j ≤ G.k, ∀ s, G.total j i s ∈ D') ∧
      D'.ncard ≤ b + n * ((G.k + 1) * 4 + (G.k + 1) * 2) := by
  induction n with
  | zero =>
    refine ⟨D, hD, subset_rfl, fun i le j _ s => ?_, by simpa⟩
    obtain rfl := Nat.le_zero.1 le
    rw [total, bit]; split; exacts [hD.one, hD.zero]
  | succ n ih =>
    obtain ⟨D₀, h₀, s₀, m₀, b₀⟩ := ih
    by_cases lt : n < G.n
    · let v := G.rankV.symm ⟨n, lt⟩
      obtain ⟨D₁, h₁, s₁, m₁, b₁⟩ := exists_extension h₀ b₀ (range (G.k + 1) ×ˢ (univ : Finset (ZMod 2 × ZMod 2)))
        (fun x => {G.total x.1 n x.2.1, G.sumAt x.1 v x.2.2}) fun x hx y hy => by
          have le : x.1 ≤ G.k := by simpa [Nat.lt_succ_iff] using hx
          obtain rfl | rfl : _ ∨ _ := by simpa using hy
          exacts [m₀ n le_rfl _ le _, s₀ (sums _ le _ _)]
      have pairs (j) (le : j ≤ G.k) (s t) : up (G.total j n s) (G.sumAt j v t) ∈ D₁ :=
        m₁ (j, s, t) (by simpa [Nat.lt_succ_iff])
      obtain ⟨D₂, h₂, s₂, m₂, b₂⟩ := exists_extension h₁ b₁ (range (G.k + 1) ×ˢ (univ : Finset (ZMod 2)))
        (fun x => (add (G.total x.1 n) (G.sumAt x.1 v) x.2).elems) fun x hx y hy => by
          have le : x.1 ≤ G.k := by simpa [Nat.lt_succ_iff] using hx
          obtain rfl | rfl : _ ∨ _ := by simpa [add] using hy
          exacts [pairs _ le _ _, pairs _ le _ _]
      refine ⟨D₂, h₂, (s₀.trans s₁).trans s₂, fun i le j hj s => ?_, b₂.trans_eq (by simp; ring)⟩
      obtain lt' | rfl := le.lt_or_eq
      · exact s₂ (s₁ (m₀ i (by omega) j hj s))
      · have := m₂ (j, s) (by simpa [Nat.lt_succ_iff])
        rw [total, dite_eq_left lt]
        simpa only [add, up, elems_set] using this
    · refine ⟨D₀, h₀, s₀, fun i le j hj s => ?_, b₀.trans (by gcongr; omega)⟩
      obtain lt' | rfl := le.lt_or_eq
      · exact m₀ i (by omega) j hj s
      · rw [total, dite_eq_right lt]
        exact m₀ n le_rfl j hj s

theorem exists_domain : ∃ D, IsDomain D ∧ (∀ i ≤ G.n, ∀ j ≤ G.k, G.stage i j ∈ D) ∧
    D.ncard ≤ bound (G.input.size + 1) := by
  obtain ⟨hn, hk, hq⟩ := card_bounds (G := G)
  have hV : Fintype.card G.V = G.n := (Fintype.card_congr G.rankV).trans (Fintype.card_fin _)
  obtain ⟨D₀, h₀, -, b₀⟩ := exists_small_domain (A := G.input.Elem) (N := 0) (fun _ => 0) (by simp) 0
  obtain ⟨D₁, h₁, -, choices, b₁⟩ := exists_extension h₀ b₀
    (range (G.k + 1) ×ˢ (univ : Finset (Σ v, G.At v → ZMod 2))) (fun x => G.choice x.1 x.2.1 x.2.2)
    fun _ _ _ h => let ⟨_, _, eq⟩ := mem_image.1 h; eq ▸ h₀.atom _
  obtain ⟨D₂, h₂, s₂, vertices, b₂⟩ := exists_extension h₁ b₁ (range (G.n + 1)) G.verticesFrom
    fun _ _ _ h => let ⟨_, _, eq⟩ := mem_image.1 h; eq ▸ h₁.atom _
  obtain ⟨D₃, h₃, s₃, edges, b₃⟩ := exists_extension h₂ b₂ (range (G.k + 1)) G.edgesFrom
    fun _ _ _ h => let ⟨_, _, eq⟩ := mem_image.1 h; eq ▸ h₂.atom _
  obtain ⟨D₄, h₄, s₄, sums, b₄⟩ := exists_extension h₃ b₃ (range (G.k + 1) ×ˢ (univ : Finset (G.V × ZMod 2)))
    (fun x => (G.sumAt x.1 x.2.1 x.2.2).elems) fun x hx y hy => by
      rw [sumAt, elems_set] at hy
      obtain ⟨z, -, rfl⟩ := mem_image.1 hy
      exact s₃ (s₂ (choices (x.1, ⟨x.2.1, z⟩) (by simpa using hx)))
  obtain ⟨D₅, h₅, s₅, totals, b₅⟩ := exists_totals h₄ b₄ (fun j le v s => by
    simpa only [sumAt, elems_set] using sums (j, v, s) (by simpa [Nat.lt_succ_iff])) G.n
  obtain ⟨x, hx⟩ : ∃ x, x = G.input.size + 1 := ⟨_, rfl⟩
  rw [← hx] at hn hk hq ⊢
  replace b₅ : D₅.ncard ≤ x + 1 + x * x + x + x + x * (x * 2) + x * (x * 4 + x * 2) := b₅.trans <| by
    have : Fintype.card G.input.Elem + (0 + 2) + 0 ≤ x + 1 := by rw [hx]; rfl
    simp only [card_product, card_range, card_univ, Fintype.card_prod, ZMod.card, hV]
    gcongr <;> omega
  obtain ⟨D₆, h₆, s₆, m₆, b₆⟩ := exists_pairs h₅ b₅
  obtain ⟨D₇, h₇, s₇, m₇, b₇⟩ := exists_pairs h₆ b₆
  obtain ⟨D₈, h₈, s₈, m₈, b₈⟩ := exists_pairs h₇ b₇
  have linked (i) (hi : i ≤ G.n) (j) (hj : j ≤ G.k) (j') (hj' : j' ≤ G.k) (s) :
      set (link (G.total j i) (shifted s (G.total j' i))) ∈ D₇ :=
    (m₇ _ (m₆ _ (totals i hi j hj _) _ (totals i hi j' hj' _)).2 _
      (m₆ _ (totals i hi j hj _) _ (totals i hi j' hj' _)).2).1
  obtain ⟨D₉, h₉, s₉, tables, b₉⟩ := exists_extension h₈ b₈ (range (G.n + 1)) G.links fun i hi y hy => by
    obtain ⟨u, -, rfl⟩ := mem_image.1 hy
    exact (m₈ _ (h₇.atom _) _ (linked i (mem_range_succ_iff.1 hi) _ (G.rankE u.1).2.le _ (G.rankE u.1).2 _)).2
  obtain ⟨E₁, k₁, t₁, n₁, c₁⟩ := exists_pairs h₉ (b₉.trans (Nat.add_le_add_left (m := x) (by simpa) _))
  obtain ⟨E₂, k₂, t₂, n₂, c₂⟩ := exists_pairs k₁ c₁
  obtain ⟨E₃, k₃, -, n₃, c₃⟩ := exists_pairs k₂ c₂
  have early : D₃ ⊆ D₉ := fun _ h => s₉ (s₈ (s₇ (s₆ (s₅ (s₄ h)))))
  refine ⟨E₃, k₃, fun i hi j hj => ?_, c₃⟩
  exact (n₃ _ (t₂ (t₁ (early (s₃ (vertices i (mem_range_succ_iff.2 hi)))))) _
    (n₂ _ (t₁ (early (edges j (mem_range_succ_iff.2 hj)))) _
      (n₁ _ (s₉ (s₈ (linked i hi _ le_rfl j hj _))) _ (tables i (mem_range_succ_iff.2 hi))).2).2).2

/-- All the values of the memory are few. -/
theorem iterate_mem {D : Set G.Obj} (hD : IsDomain D) (stages : ∀ i ≤ G.n, ∀ j ≤ G.k, G.stage i j ∈ D) {t : ℕ}
    (le : t ≤ G.n + G.k + 1 + 1) : (next G.input)^[t] 0 ∈ D := by
  obtain rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ :
      t = 0 ∨ t = G.n + G.k + 1 + 1 ∨ (∃ i ≤ G.n, t = i + 1) ∨ ∃ j ≤ G.k, t = G.n + j + 1 := by
    by_cases h : t ≤ G.n + 1
    · obtain _ | t := t
      exacts [.inl rfl, .inr (.inr (.inl ⟨t, by omega, rfl⟩))]
    · by_cases h' : t = G.n + G.k + 1 + 1
      exacts [.inr (.inl h'), .inr (.inr (.inr ⟨t - G.n - 1, by omega, by omega⟩))]
  · exact hD.zero
  · rw [Function.iterate_succ_apply', iterate_edges le_rfl, next_of_done done_end]
    exact stages _ le_rfl _ le_rfl
  · exact iterate_vertices hi ▸ stages i hi 0 (Nat.zero_le _)
  · exact iterate_edges hj ▸ stages _ le_rfl j hj

end
end Graph

/-- One program finds the twist on every ordered graph, with polynomially many steps and objects. -/
theorem exists_program : ∃ (P : Program (linearWithOrder 2)) (q : Polynomial ℕ), ∀ G : Graph,
    P.HaltsWithin G.input (q.eval G.input.size) ∧ (P.Accepts G.input ↔ ∑ v, G.c v = 0) := by
  obtain ⟨P, hP⟩ := exists_loop expressible_next expressible_done expressible_untwisted
  refine ⟨P, Graph.bound (.X + 1) + 2 * .X + 2, fun G => ?_⟩
  have last := Graph.iterate_edges (G := G) le_rfl
  obtain ⟨i, le, done, halts, accepts, few⟩ := hP G.input _ (last ▸ Graph.done_end)
  obtain ⟨D, hD, stages, small⟩ := G.exists_domain
  obtain ⟨hn, hk, -⟩ := G.card_bounds
  have value : (Graph.bound (.X + 1) + 2 * .X + 2 : Polynomial ℕ).eval G.input.size =
      Graph.bound (G.input.size + 1) + 2 * G.input.size + 2 := by simp [Graph.eval_bound]
  have same : (next G.input)^[i] 0 = G.stage G.n G.k := by
    rw [← last, ← Nat.sub_add_cancel le, Function.iterate_add_apply, Function.iterate_fixed (Graph.next_of_done done)]
  refine ⟨⟨⟨_, by omega, halts⟩, ?_⟩, accepts.trans (same ▸ Graph.untwisted_end)⟩
  exact (Set.ncard_le_ncard (few D hD fun _ => Graph.iterate_mem hD stages) hD.finite).trans (by omega)

end Choiceless.Tests.Twist
