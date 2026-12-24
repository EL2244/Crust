import RandomWiring.FiniteTest.Extendable

/-!
# Criteria that shorten the test

Each lemma reduces one condition to a search that Lean's kernel can finish quickly, for columns of three words. The
criterion for (Zero-sum) is that of Section 16.2. For (Alternating) we use a 3-cycle, where the paper uses a long cycle
of prime length. For (Planes) we take only one step, which suffices for both examples.
-/

namespace RandomWiring.Criteria
open Equiv Equiv.Perm

variable {F : Type} [Words F] (S : Perm F) (M : Matrix (Fin 3) (Fin 3) F)

/-! ## (Alternating) -/

/-- Translations by nonzero multiples of `d` are conjugate, and one of them is the product of two others. -/
theorem sign_translation_eq_one {x : F} (nonzero : x ≠ 0) (nonzero' : x + 1 ≠ 0) (d : F) :
    sign (Equiv.addRight d) = 1 := by
  have conjugate {c : F} (nonzero : c ≠ 0) : sign (Equiv.addRight d) = sign (Equiv.addRight (c * d)) :=
    sign_eq_sign_of_equiv _ _ (Equiv.mulLeft₀ c nonzero) fun y => mul_add c y d
  have product : Equiv.addRight ((x + 1) * d) = Equiv.addRight d * Equiv.addRight (x * d) :=
    Equiv.ext fun y => show y + (x + 1) * d = y + x * d + d by ring
  rw [conjugate nonzero', product, map_mul, ← conjugate nonzero, Int.units_mul_self]

/-- A group that contains the translations and can turn the difference 1 into any other is doubly transitive. If it also
contains a 3-cycle, then by Jordan's theorem it contains all even permutations. -/
theorem alternatingGroup_le_of_differences {H : Subgroup (Perm F)} (translations : ∀ d, Equiv.addRight d ∈ H)
    (differences : ∀ u : F, u ≠ 0 → ∃ g ∈ H, ∃ x, g (1 + x) = g x + u) {cycle : Perm F}
    (three : cycle.IsThreeCycle) (mem : cycle ∈ H) : alternatingGroup F ≤ H := by
  have reaches {u u' : F} (ne : u ≠ u') : ∃ g ∈ H, g 0 = u ∧ g 1 = u' := by
    obtain ⟨g, g_mem, x, maps⟩ := differences (u' - u) (sub_ne_zero.2 ne.symm)
    refine ⟨_, H.mul_mem (H.mul_mem (translations (u - g x)) g_mem) (translations x), ?_, ?_⟩
    · show g (0 + x) + (u - g x) = u
      rw [zero_add, add_sub_cancel]
    · show g (1 + x) + (u - g x) = u'
      linear_combination maps
  refine alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem ?_ three mem
  refine MulAction.isPreprimitive_of_is_two_pretransitive (MulAction.is_two_pretransitive_iff.2 ?_)
  intro u u' v v' ne ne'
  obtain ⟨g, g_mem, rfl, rfl⟩ := reaches ne
  obtain ⟨g', g'_mem, rfl, rfl⟩ := reaches ne'
  exact ⟨⟨_, H.mul_mem g'_mem (H.inv_mem g_mem)⟩, congrArg g' (g.symm_apply_apply 0),
    congrArg g' (g.symm_apply_apply 1)⟩

/-- A translation as it is seen through the S-box. -/
def twist (e : F) : Perm F := S * Equiv.addRight e * S⁻¹

/-- A product in which translations and twists take turns. -/
def product : List (F × F) → Perm F
  | [] => 1
  | (d, e) :: rest => Equiv.addRight d * twist S e * product rest

/-- The same criterion for the group that the translations and the twists generate, all of which are even. -/
theorem alternating_of_threeCycle {x : F} (nonzero : x ≠ 0) (nonzero' : x + 1 ≠ 0)
    (differences : ∀ u : F, u ≠ 0 → ∃ l y, product S l (1 + y) = product S l y + u) {l : List (F × F)} {k : ℕ}
    (three : (product S l ^ k).IsThreeCycle) :
    Subgroup.closure (Set.range Equiv.addRight ∪ Set.range (twist S)) = alternatingGroup F := by
  have even := sign_translation_eq_one nonzero nonzero'
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ (⟨d, rfl⟩ | ⟨e, rfl⟩)
    · exact even d
    · exact alternatingGroup.normal.conj_mem _ (even e) S
  generalize closure : Subgroup.closure (Set.range Equiv.addRight ∪ Set.range (twist S)) = H
  have translations (d : F) : Equiv.addRight d ∈ H := closure ▸ Subgroup.subset_closure (.inl ⟨d, rfl⟩)
  have twists (e : F) : twist S e ∈ H := closure ▸ Subgroup.subset_closure (.inr ⟨e, rfl⟩)
  have products (l : List (F × F)) : product S l ∈ H := by
    induction l with
    | nil => exact H.one_mem
    | cons first rest ih => exact H.mul_mem (H.mul_mem (translations first.1) (twists first.2)) ih
  refine alternatingGroup_le_of_differences translations (fun u nonzero => ?_) three (H.pow_mem (products l) k)
  obtain ⟨l, maps⟩ := differences u nonzero
  exact ⟨_, products l, maps⟩

/-! ## Codewords that vanish at two ports -/

/-- The inputs of the codeword that is 1 at the port `p` and 0 at `r` and `r'`, computed as a cross product. -/
def unitInputs (p r r' : Port 3) : Fin 3 → F :=
  let z := crossProduct (Matrix.fromRows 1 M r) (Matrix.fromRows 1 M r')
  (codeword M z p)⁻¹ • z

/-- The words of that codeword, which the paper calls `X ^ (p, {r, r'})`. -/
def unit (p r r' : Port 3) : Port 3 → F := codeword M (unitInputs M p r r')

theorem codeword_unitInputs (c : F) (p r r' q : Port 3) :
    codeword M (c • unitInputs M p r r') q = c * unit M p r r' q :=
  codeword_smul ..

/-- These codewords have the intended words. That is so for every MDS matrix, but it is easier to check it for each. -/
abbrev HasUnits : Prop :=
  ∀ p r r', p ≠ r → r ≠ r' → r' ≠ p → unit M p r r' p = 1 ∧ unit M p r r' r = 0 ∧ unit M p r r' r' = 0

/-- The five ports other than a given one, split into a single port and two pairs. -/
structure Split where
  (q r r' t t' : Port 3)

/-- The fifteen ways to split the ports other than `p`. -/
def splits (p : Port 3) : List Split :=
  let others := [.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2].filter (· ≠ p)
  others.flatMap fun q =>
    match others.filter (· ≠ q) with
    | [w, x, y, z] => [⟨q, w, x, y, z⟩, ⟨q, w, y, x, z⟩, ⟨q, w, z, x, y⟩]
    | _ => []

theorem of_mem_splits : ∀ p, ∀ s ∈ splits p,
    s.q ≠ p ∧ (p ≠ s.r ∧ s.r ≠ s.r' ∧ s.r' ≠ p) ∧ (p ≠ s.t ∧ s.t ≠ s.t' ∧ s.t' ≠ p) ∧
      ∀ u, u ≠ p → u = s.q ∨ u = s.r ∨ u = s.r' ∨ u = s.t ∨ u = s.t' := by
  decide +kernel

/-! ## (Planes) -/

/-- Two codewords have the words `α` and `β` at the port `p`, and span at most a line at every other port: each vanishes
at one pair of ports, and they agree at the last port. -/
abbrev Flattens (p : Port 3) (α β : F) : Prop :=
  ∃ s ∈ splits p, α * unit M p s.r s.r' s.q = β * unit M p s.t s.t' s.q

variable {M} in
/-- A node that flattens a plane passes every multiple of it on to a line. -/
theorem Flattens.passesOn {p : Port 3} {α β : F} (flattens : Flattens M p α β) (units : HasUnits M) (c : F) :
    ∃ q γ, q ≠ p ∧ PassesOn S M p (plane (c * α) (c * β)) q {0, γ} := by
  obtain ⟨⟨q, r, r', t, t'⟩, mem, agree⟩ := flattens
  obtain ⟨ne, ⟨pr, rr', r'p⟩, ⟨pt, tt', t'p⟩, all⟩ := of_mem_splits p _ mem
  have first := units p r r' pr rr' r'p
  have second := units p t t' pt tt' t'p
  refine ⟨q, across S 0 q (c * β * unit M p t t' q) + across S 0 q 0, ne,
    (c * α) • unitInputs M p r r', (c * β) • unitInputs M p t t', ?_, fun u ne ne' => ?_, 0, across S 0 q 0, ?_⟩
  · simp only [codeword_unitInputs, first, second, mul_one]
  · obtain rfl | rfl | rfl | rfl := (all u ne).resolve_left ne' <;> simp [codeword_unitInputs, first, second]
  · have line (y : F) : plane y y = {0, y} := by grind [plane]
    have agree : c * α * unit M p r r' q = c * β * unit M p t t' q := by linear_combination c * agree
    simp only [codeword_unitInputs, agree, line, Set.image_pair, zero_add, CharTwo.add_self_eq_zero]

/-- If one node flattens every plane that contains 1, in some basis, then (Planes) holds for every S-box. -/
theorem planes_of_flattens (units : HasUnits M) (flattens : ∀ p l, ∃ α ∈ [1, l, 1 + l], ∃ β ∈ [1, l, 1 + l],
    [1, l, 1 + l].Perm [α, β, α + β] ∧ (β = 0 ∨ Flattens M p α β)) : Planes S M := by
  intro 𝒱 lines step p c y
  obtain rfl | nonzero := eq_or_ne c 0
  · exact (by simp [plane] : {0, y} = plane 0 y) ▸ lines p y
  obtain ⟨l, rfl⟩ : ∃ l, y = c * l := ⟨_, (mul_inv_cancel_left₀ nonzero y).symm⟩
  obtain ⟨α, -, β, -, basis, flat⟩ := flattens p l
  have same : plane (c * α) (c * β) = plane c (c * l) := Set.ext fun x => or_congr_right <| by
    simpa [mul_add] using (basis.map (c * ·)).symm.mem_iff (a := x)
  rw [← same]
  obtain rfl | flat := flat
  · exact (by grind [plane] : {0, c * α} = plane (c * α) (c * 0)) ▸ lines p (c * α)
  · obtain ⟨q, γ, ne, passes⟩ := flat.passesOn S units c
    exact step p _ q ne fun _ => ⟨_, lines _ γ, passes⟩

/-! ## (Zero-sum)

We use four codewords `Y`, `Y + A`, `Y + B` and `Y + A + B + C`. At the ports `p`, `r` and `r'`, the codewords `C`, `A`
and `B` have the words `(δ, 0, 0)`, `(0, α, 0)` and `(0, 0, β)`. So the four words at `r` and at `r'` are paired. -/

/-- The set `P_q (A, B, δ)`. If the shifted word of `Y` at the port `q` is in it, then the four words there sum to zero
after the S-box. -/
def cancelling (p r r' : Port 3) (δ α β : F) (q : Port 3) : Finset F :=
  let A := α * unit M r r' p q
  let B := β * unit M r' p r q
  let C := δ * unit M p r r' q
  Finset.univ.filter fun v =>
    across S 0 q v + across S 0 q (v + A) + (across S 0 q (v + B) + across S 0 q (v + (A + B + C))) = 0

/-- As `Y` vanishes at `p`, a linear form in its words at the last three ports is zero. These are the values of that
form on the cancelling words, as `(α, β)` runs through the given pairs. -/
def covered (p : Port 3) (δ : F) (s : Split) (pairs : Multiset (F × F)) : Multiset F :=
  pairs.bind fun (α, β) =>
    let P := cancelling S M p s.r s.r' δ α β
    (P s.t ×ˢ P s.t' ×ˢ P s.q).val.map fun (v, v', w) => v * unit M s.t s.t' p s.q + v' * unit M s.t' p s.t s.q + w

/-- If the form takes every value, then some `Y` suits any given shifts. -/
theorem zeroSum_of_covered (units : HasUnits M)
    (covers : ∀ p δ, δ ≠ 0 → ∃ s ∈ splits p, ∃ pairs, ∀ y, y ∈ covered S M p δ s pairs) : ZeroSum S M := by
  intro p δ κ nonzero
  obtain ⟨⟨q, r, r', t, t'⟩, mem, pairs, covers⟩ := covers p δ nonzero
  obtain ⟨-, ⟨pr, rr', r'p⟩, ⟨pt, tt', t'p⟩, all⟩ := of_mem_splits p _ mem
  simp only [covered, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Finset.mem_product] at covers
  obtain ⟨⟨α, β⟩, -, ⟨v, v', w⟩, ⟨at_t, at_t', at_q⟩, equation⟩ :=
    covers (κ t * unit M t t' p q + κ t' * unit M t' p t q - κ q)
  have C_words := units p r r' pr rr' r'p
  have A_words := units r r' p rr' r'p pr
  have B_words := units r' p r r'p pr rr'
  -- Choose `Y` so that its shifted words at `t` and `t'` are `v` and `v'`. Then the one at `q` is `w`.
  obtain ⟨Y, root, cancels⟩ :
      ∃ Y, codeword M Y p = 0 ∧ ∀ u, u ≠ p → codeword M Y u + κ u ∈ cancelling S M p r r' δ α β u := by
    have first := units t t' p tt' t'p pt
    have second := units t' p t t'p pt tt'
    refine ⟨(v - κ t) • unitInputs M t t' p + (v' - κ t') • unitInputs M t' p t, ?_⟩
    simp only [codeword_add, codeword_unitInputs]
    refine ⟨by simp [first, second], fun u ne => ?_⟩
    obtain rfl | rfl | rfl | rfl | rfl := all u ne
    · convert at_q using 1
      linear_combination equation - w * CharTwo.two_eq_zero (R := F)
    · simp [cancelling, A_words, B_words, C_words, CharTwo.add_self_eq_zero]
    · simp [cancelling, A_words, B_words, C_words, CharTwo.add_self_eq_zero]
    · simpa [first, second] using at_t
    · simpa [first, second] using at_t'
  let A := α • unitInputs M r r' p
  let B := β • unitInputs M r' p r
  refine ⟨![Y, Y + A, Y + B, Y + (A + B + δ • unitInputs M p r r')], fun i => ?_, fun u ne => ?_⟩
  · fin_cases i <;> simp [A, B, codeword_add, codeword_unitInputs, root, A_words, B_words, C_words]
  · have sum := (Finset.mem_filter.1 (cancels u ne)).2
    rw [← add_assoc] at sum
    simpa [Fin.sum_univ_four, A, B, codeword_add, codeword_unitInputs, add_right_comm _ (κ u)] using sum

end RandomWiring.Criteria
