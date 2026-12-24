import DegreeFalls.Curve.Interpolation.Trees

/-!
# The Horace method: one pair at a time

This is the induction of Lemma 6.6, whose transcendental values are here called *generic*. Some variables
`R` are *fixed* at generic values and the others are *free*. The claim is that every solution in the free variables
extends to a solution in all variables. A pair of a fixed variable `v` and a free variable `v'` is *pending*, and it
splits the problem in two.

* In the **restriction**, `v'` is tied to `v`. It is fixed in turn at each of the values that the curve joins to the
  value of `v`, and the solution is matched there. Each of these solutions also vanishes *beside* its tie, at the other
  values, so they can simply be added. The tie is paid for at the end of the branch.
* What remains is divisible by the equation of the curve. In the **quotient** the pair is gone, and both its variables
  have lost its cost.

If no pair is pending, the fixed variables are independent of the free ones, and `Trees.lean` supplies their factor.
-/

namespace DegreeFalls.Curve
open Finset Function

variable {K V : Type}

/-- The assignments in which the variables `R` have the values `ξ`. -/
def slice (R : Finset V) (ξ : V → K) : Set (V → K) := {η | ∀ v ∈ R, η v = ξ v}

theorem update_mem_slice [DecidableEq V] {R : Finset V} {ξ η : V → K} {v : V} (h : η ∈ slice R ξ) (free : v ∉ R)
    (a : K) : update η v a ∈ slice R ξ :=
  fun w hw => (update_of_ne (ne_of_mem_of_not_mem hw free) a η).trans (h w hw)

namespace Problem
variable [Field K] (𝓟 : Problem K V)

/-- Where a solution has to vanish: wherever the two variables of a pair in `G` are at the same chosen point, and beside
the ties of the fixed variables. -/
def zeros (G : SimpleGraph V) (R : Finset V) (ξ : V → K) : Set (V → K) :=
  {η | ∃ v v' u, G.Adj v v' ∧ η v = 𝓟.φ v u ∧ η v' = 𝓟.φ v' u ∧ (u ∈ 𝓟.points ∨ v ∈ R ∧ v' ∈ R ∧ 𝓟.BesideTie ξ v v' u)}

open Classical in
/-- The values at which `v'` is tied to the value `a` of `v`. -/
noncomputable def neighbours (v v' : V) (a : K) : Finset K := ((𝓟.φ v).fibre a).image (𝓟.φ v')

variable {𝓟} {G : SimpleGraph V} {R : Finset V} {ξ η : V → K} {e : V → ℕ} {v v' : V} {a b : K} {Ψ : (V → K) → K}

theorem mem_neighbours (ha : 𝓟.IsGeneric v a) : b ∈ 𝓟.neighbours v v' a ↔ ∃ u, 𝓟.φ v u = a ∧ 𝓟.φ v' u = b := by
  simp [neighbours, (𝓟.φ v).mem_fibre ha.ne_zero]

theorem IsGeneric.neighbour (ha : 𝓟.IsGeneric v a) (hb : b ∈ 𝓟.neighbours v v' a) : 𝓟.IsGeneric v' b :=
  ((mem_neighbours ha).1 hb).imp fun _ hu => ⟨ha.mem hu.1, hu.2⟩

theorem card_neighbours (ha : 𝓟.IsGeneric v a) (colours : 𝓟.colour v ≠ 𝓟.colour v') :
    #(𝓟.neighbours v v' a) = (𝓟.φ v).degree := by
  classical
  rw [neighbours, card_image_of_injOn, (𝓟.φ v).card_fibre ha.ne_zero]
  intro u hu u' hu' eq
  rw [mem_coe, (𝓟.φ v).mem_fibre ha.ne_zero] at hu hu'
  exact 𝓟.forest.eq_of_two_colours colours (ha.mem hu') (hu.trans hu'.symm) eq

/-- Within the slice, only the chosen points impose conditions. -/
theorem exists_point (zero : η ∈ 𝓟.zeros G R ξ) (fixed : η ∈ slice R ξ) :
    ∃ v v' p, G.Adj v v' ∧ η v = 𝓟.φ v p ∧ η v' = 𝓟.φ v' p ∧ p ∈ 𝓟.points := by
  obtain ⟨v, v', u, pair, eq, eq', hu⟩ := zero
  exact ⟨v, v', u, pair, eq, eq', hu.resolve_right fun ⟨_, hv', _, moves, _⟩ => moves (eq' ▸ fixed v' hv')⟩

/-- The equation of the curve for a pair, scaled so that it is monic in `v'` at one generic value of `v`. -/
theorem exists_equation [Infinite K] (ha : 𝓟.IsGeneric v a) (colours : 𝓟.colour v ≠ 𝓟.colour v') :
    ∃ W, BidegreeLE (𝓟.φ v').degree (𝓟.φ v).degree W ∧ (∀ u, (∀ w, 𝓟.φ w u ≠ 0) → W (𝓟.φ v u) (𝓟.φ v' u) = 0) ∧
      ∀ x, W a x = ∏ b ∈ 𝓟.neighbours v v' a, (x - b) := by
  classical
  obtain ⟨W, deg, curve⟩ := (𝓟.φ v).exists_equation (𝓟.φ v')
  have roots (b) (hb : b ≠ 0) : W a b = 0 ↔ b ∈ 𝓟.neighbours v v' a :=
    (curve a ha.ne_zero b hb).trans (mem_neighbours ha).symm
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert 0 (𝓟.neighbours v v' a))
  rw [mem_insert, not_or] at hx
  obtain ⟨c, hc, eq⟩ := (deg.2 a).exists_eq_mul_prod (card_neighbours ha colours).ge
    (fun b hb => (roots b (ha.neighbour hb).ne_zero).2 hb) ⟨x, mt (roots x hx.1).1 hx.2⟩
  exact ⟨fun s t => c⁻¹ * W s t, ⟨fun t => (deg.1 t).const_mul _, fun s => (deg.2 s).const_mul _⟩,
    fun u hu => mul_eq_zero_of_right _ ((curve _ (hu v) _ (hu v')).2 ⟨u, rfl, rfl⟩),
    fun x => (inv_mul_eq_iff_eq_mul₀ hc).2 (eq x)⟩

variable [DecidableEq V]

/-- **The restriction.** If solutions extend whenever `v'` is tied to `v`, then one solution matches `Ψ` at all these
values of `v'`. It is the sum of the separate extensions, because each of them vanishes beside its tie. -/
theorem restriction (pair : G.Adj v v') (fixed : v ∈ R) (free : v' ∉ R) (hξ : 𝓟.IsGeneric v (ξ v))
    (tied : ∀ b ∈ 𝓟.neighbours v v' (ξ v),
      Extends e (𝓟.zeros G (insert v' R) (update ξ v' b)) (slice (insert v' R) (update ξ v' b)))
    (deg : DegreesLE e Ψ) (vanishes : ∀ η ∈ 𝓟.zeros G R ξ, η ∈ slice R ξ → Ψ η = 0) :
    ∃ F, DegreesLE e F ∧ (∀ η ∈ 𝓟.zeros G R ξ, F η = 0) ∧
      ∀ η ∈ slice R ξ, η v' ∈ 𝓟.neighbours v v' (ξ v) → F η = Ψ η := by
  have keeps (b : K) {w} (hw : w ∈ R) : update ξ v' b w = ξ w := update_of_ne (ne_of_mem_of_not_mem hw free) b ξ
  have mem_slice (b : K) (η : V → K) : η ∈ slice (insert v' R) (update ξ v' b) ↔ η v' = b ∧ η ∈ slice R ξ := by
    simp +contextual [slice, keeps]
  choose! F deg_F zero_F agrees using fun b hb => tied b hb Ψ deg fun η zero mem => by
    obtain ⟨w, w', p, pair, eq, eq', hp⟩ := exists_point zero mem
    exact vanishes η ⟨w, w', p, pair, eq, eq', .inl hp⟩ ((mem_slice b η).1 mem).2
  refine ⟨fun η => ∑ b ∈ 𝓟.neighbours v v' (ξ v), F b η, .sum deg_F, ?_, fun η mem neighbour => ?_⟩
  · rintro η ⟨w, w', u, pair, eq, eq', hu⟩
    refine sum_eq_zero fun b hb => zero_F b hb η ⟨w, w', u, pair, eq, eq', hu.imp_right fun ⟨hw, hw', beside⟩ => ?_⟩
    exact ⟨mem_insert_of_mem hw, mem_insert_of_mem hw', by rwa [BesideTie, keeps b hw, keeps b hw']⟩
  · rw [← agrees _ neighbour η ((mem_slice _ η).2 ⟨rfl, mem⟩)]
    refine sum_eq_single_of_mem _ neighbour fun b hb ne => ?_
    obtain ⟨u, eq, eq'⟩ := (mem_neighbours hξ).1 neighbour
    refine zero_F b hb η ⟨v, v', u, pair, (mem v fixed).trans eq.symm, eq'.symm,
      .inr ⟨mem_insert_of_mem fixed, mem_insert_self v' R, ?_⟩⟩
    rw [BesideTie, keeps b fixed, update_self, eq']
    exact ⟨eq, ne.symm, (mem_neighbours hξ).1 hb⟩

/-- What the pair of `v` and `v'` costs each variable: the degrees of the equation of the curve. -/
def pairCost (𝓟 : Problem K V) (v v' w : V) : ℕ :=
  (if w = v then (𝓟.φ v').degree else 0) + if w = v' then (𝓟.φ v).degree else 0

theorem cost_deleteEdges [Fintype V] (pair : G.Adj v v') (w : V) :
    𝓟.cost (G.deleteEdges {s(v, v')}) univ w + 𝓟.pairCost v v' w = 𝓟.cost G univ w := by
  have ne := pair.ne
  have opposite := pair.symm
  have : 𝓟.pairCost v v' w = ∑ w', ((if w' = v' then if w = v then (𝓟.φ w').degree else 0 else 0) +
      if w' = v then if w = v' then (𝓟.φ w').degree else 0 else 0) := by simp [pairCost, sum_add_distrib]
  rw [cost, cost, add_assoc, this, sum_filter, sum_filter, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun w' _ => by grind [SimpleGraph.deleteEdges_adj, Sym2.eq_iff])

variable [Infinite K]

/-- **The quotient.** Let `Ψ` vanish whenever `v'` is tied to `v`. Divide it by the equation of the curve, extend the
quotient with no regard to this pair, and multiply by the equation again. -/
theorem quotient (hG : G ≤ 𝓟.allPairs) (pair : G.Adj v v') (fixed : v ∈ R) (free : v' ∉ R)
    (hξ : ∀ w ∈ R, 𝓟.IsGeneric w (ξ w)) (affordable : ∀ w, 𝓟.pairCost v v' w ≤ e w)
    (without : Extends (fun w => e w - 𝓟.pairCost v v' w) (𝓟.zeros (G.deleteEdges {s(v, v')}) R ξ) (slice R ξ))
    (deg : DegreesLE e Ψ) (vanishes : ∀ η ∈ 𝓟.zeros G R ξ, η ∈ slice R ξ → Ψ η = 0)
    (divisible : ∀ η ∈ slice R ξ, η v' ∈ 𝓟.neighbours v v' (ξ v) → Ψ η = 0) :
    ∃ F, DegreesLE e F ∧ (∀ η ∈ 𝓟.zeros G R ξ, F η = 0) ∧ ∀ η ∈ slice R ξ, F η = Ψ η := by
  have ne := pair.ne
  have unchanged {η : V → K} (mem : η ∈ slice R ξ) : update η v (ξ v) = η := mem v fixed ▸ update_eq_self v η
  obtain ⟨Q, deg_Q, division, zero_Q⟩ := (deg.fix v (ξ v)).exists_quotient v' (𝓟.neighbours v v' (ξ v))
  have product {η : V → K} (mem : η ∈ slice R ξ) : Ψ η = (∏ b ∈ 𝓟.neighbours v v' (ξ v), (η v' - b)) * Q η := by
    refine (congrArg Ψ (unchanged mem)).symm.trans (division η fun b hb => ?_)
    rw [unchanged (update_mem_slice mem free b)]
    exact divisible _ (update_mem_slice mem free b) (by rwa [update_self])
  have vanishes_Q (η) (zero : η ∈ 𝓟.zeros (G.deleteEdges {s(v, v')}) R ξ) (mem : η ∈ slice R ξ) : Q η = 0 := by
    obtain ⟨w, w', p, pair, eq, eq', hp⟩ := exists_point zero mem
    replace pair := G.deleteEdges_le _ pair
    by_cases neighbour : η v' ∈ 𝓟.neighbours v v' (ξ v)
    · -- Then `v'` is at no chosen point, so the condition holds along the whole line of `v'`.
      have other {w} (eq : η w = 𝓟.φ w p) (b : K) : update η v' b w = 𝓟.φ w p := by
        rwa [update_of_ne]
        rintro rfl
        exact ((hξ v fixed).neighbour neighbour).notMem_points eq.symm hp
      refine zero_Q η fun b => ?_
      rw [unchanged (update_mem_slice mem free b)]
      exact vanishes _ ⟨w, w', p, pair, other eq b, other eq' b, .inl hp⟩ (update_mem_slice mem free b)
    · refine (mul_eq_zero.1 (product mem ▸ vanishes η ⟨w, w', p, pair, eq, eq', .inl hp⟩ mem)).resolve_left ?_
      exact prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 (ne_of_mem_of_not_mem hb neighbour).symm
  obtain ⟨F, deg_F, zero_F, agrees⟩ := without Q (deg_Q.mono fun w => by
    rw [card_neighbours (hξ v fixed) (hG pair)]
    by_cases h : w = v <;> by_cases h' : w = v' <;> simp [pairCost, h, h', ne, ne.symm]) vanishes_Q
  obtain ⟨W, deg_W, curve, monic⟩ := exists_equation (hξ v fixed) (hG pair)
  refine ⟨fun η => W (η v) (η v') * F η,
    ((deg_W.degreesLE ne).mul deg_F).mono fun w => (Nat.add_sub_of_le (affordable w)).le, ?_,
    fun η mem => by simp only [mem v fixed, monic, agrees η mem, product mem]⟩
  rintro η ⟨w, w', u, mem, eq, eq', hu⟩
  by_cases this_pair : s(w, w') = s(v, v')
  · have on_curve := curve u fun _ =>
      hu.elim (fun hp => 𝓟.ne_zero u hp _) fun ⟨hw, _, keeps, _⟩ => 𝓟.forest.ne_zero _ ((hξ w hw).mem keeps)
    refine mul_eq_zero_of_left ?_ _
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 this_pair
    all_goals rwa [eq, eq']
  · exact mul_eq_zero_of_right _ (zero_F η ⟨w, w', u, G.deleteEdges_adj.2 ⟨mem, this_pair⟩, eq, eq', hu⟩)

variable [Fintype V]

/-- **No pair is pending.** The extension is the product of the given solution with one in the fixed variables. -/
theorem extends_of_no_pending (hG : G ≤ 𝓟.allPairs) (hξ : ∀ v ∈ R, 𝓟.IsGeneric v (ξ v))
    (budget : ∀ v, 𝓟.cost G univ v ≤ e v) (closed : ∀ v ∈ R, ∀ v', G.Adj v v' → v' ∈ R) :
    Extends e (𝓟.zeros G R ξ) (slice R ξ) := by
  classical
  intro Ψ deg vanishes
  obtain ⟨F, deg_F, one, zero⟩ := exists_tree_solution hG hξ
  refine ⟨fun η => F η * Ψ (R.piecewise ξ η), (deg_F.mul (deg.fix_all R ξ)).mono fun v => ?_, ?_, fun η mem => ?_⟩
  · have : 𝓟.cost G R v ≤ e v :=
      (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ R))) _).trans (budget v)
    split_ifs <;> omega
  · rintro η ⟨v, v', u, pair, eq, eq', hu⟩
    by_cases hv : v ∈ R
    · exact mul_eq_zero_of_left (zero v hv v' (closed v hv v' pair) pair u (hu.imp_right (·.2.2)) η eq eq') _
    · have hv' : v' ∉ R := fun h => hv (closed v' h v pair.symm)
      exact mul_eq_zero_of_right _ <| vanishes _
        ⟨v, v', u, pair, by simpa [hv] using eq, by simpa [hv'] using eq', hu⟩ fun w hw => by simp [hw]
  · have : R.piecewise ξ η = η := funext fun w => by by_cases hw : w ∈ R <;> simp [hw, mem w]
    simp only [one η mem, this, one_mul]

/-- **The Horace induction.** If every variable has enough degree for all its pairs and for one tie, then solutions
extend from any generic values of any of the variables. -/
theorem extends_of_generic (hG : G ≤ 𝓟.allPairs) (hξ : ∀ v ∈ R, 𝓟.IsGeneric v (ξ v))
    (budget : ∀ v, 𝓟.cost G univ v ≤ e v) : Extends e (𝓟.zeros G R ξ) (slice R ξ) := by
  induction G using WellFoundedLT.induction generalizing R ξ e with | _ G fewer_pairs => ?_
  induction R using WellFoundedGT.induction generalizing ξ with | _ R fewer_free => ?_
  by_cases closed : ∀ v ∈ R, ∀ v', G.Adj v v' → v' ∈ R
  · exact extends_of_no_pending hG hξ budget closed
  obtain ⟨v, fixed, v', pair, free⟩ : ∃ v ∈ R, ∃ v', G.Adj v v' ∧ v' ∉ R := by simpa using closed
  -- The restriction has one free variable less.
  have tied (b) (hb : b ∈ 𝓟.neighbours v v' (ξ v)) :
      Extends e (𝓟.zeros G (insert v' R) (update ξ v' b)) (slice (insert v' R) (update ξ v' b)) := by
    refine fewer_free _ (ssubset_insert free) fun w hw => ?_
    obtain rfl | hw := mem_insert.1 hw
    · simpa using (hξ v fixed).neighbour hb
    · simpa [ne_of_mem_of_not_mem hw free] using hξ w hw
  -- The quotient has one pair less.
  have split (w : V) := (cost_deleteEdges pair w).trans_le (budget w)
  have smaller : G.deleteEdges {s(v, v')} < G := (G.deleteEdges_le _).lt_of_ne (by simpa using pair)
  have without : Extends (fun w => e w - 𝓟.pairCost v v' w) (𝓟.zeros (G.deleteEdges {s(v, v')}) R ξ) (slice R ξ) :=
    fewer_pairs _ smaller (smaller.le.trans hG) hξ fun w => Nat.le_sub_of_add_le (split w)
  intro Ψ deg vanishes
  obtain ⟨F₁, deg₁, zero₁, agrees₁⟩ := restriction pair fixed free (hξ v fixed) tied deg vanishes
  obtain ⟨F₂, deg₂, zero₂, agrees₂⟩ := quotient hG pair fixed free hξ (fun w => (Nat.le_add_left _ _).trans (split w))
    without (deg.sub deg₁) (fun η zero mem => by simp only [vanishes η zero mem, zero₁ η zero, sub_self])
    fun η mem neighbour => sub_eq_zero.2 (agrees₁ η mem neighbour).symm
  exact ⟨fun η => F₁ η + F₂ η, deg₁.add deg₂, fun η zero => by simp only [zero₁ η zero, zero₂ η zero, add_zero],
    fun η mem => by simp only [agrees₂ η mem, add_sub_cancel]⟩

/-- The case of all pairs and a single fixed variable. Then there are no ties, and only the chosen points impose
conditions. -/
theorem extends_of_one_fixed (generic : 𝓟.IsGeneric v a)
    (budget : ∀ w, #𝓟.points / (𝓟.φ w).degree + ∑ w' with 𝓟.colour w' ≠ 𝓟.colour w, (𝓟.φ w').degree ≤ e w) :
    Extends e {η | ∃ w w', 𝓟.colour w ≠ 𝓟.colour w' ∧ ∃ p ∈ 𝓟.points, η w = 𝓟.φ w p ∧ η w' = 𝓟.φ w' p}
      {η | η v = a} := by
  have cost (w : V) : 𝓟.cost 𝓟.allPairs univ w ≤ e w := by
    simpa [cost, allPairs, sum_filter, eq_comm (a := 𝓟.colour w)] using budget w
  convert extends_of_generic (R := {v}) (ξ := fun _ => a) le_rfl (by simpa using generic) cost using 1
  · refine Set.ext fun η => ⟨fun ⟨w, w', ne, p, hp, eq, eq'⟩ => ⟨w, w', p, ne, eq, eq', .inl hp⟩,
      fun ⟨w, w', p, pair, eq, eq', hp⟩ => ⟨w, w', pair, p, hp.resolve_right fun ⟨hw, hw', _⟩ => ?_, eq, eq'⟩⟩
    exact pair.ne (by rw [mem_singleton.1 hw, mem_singleton.1 hw'])
  · simp [slice]

end Problem
end DegreeFalls.Curve
