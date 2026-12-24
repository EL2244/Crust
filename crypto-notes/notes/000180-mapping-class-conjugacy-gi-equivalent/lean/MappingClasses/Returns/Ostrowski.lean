import MappingClasses.Returns.Bridges
import MappingClasses.Returns.Positions
import MappingClasses.Returns.FirstOccurrences
import MappingClasses.Tracing.Arcs
import MappingClasses.Tracing.Small

/-!
# Every final part of a simple loop is a short product of powers of simple loops

Start at any crossing of a simple loop with an edge, and keep going to the next crossing that is nearer to the start of
the edge. Each step closes up to a simple loop (`Bridges`). The steps change only where the loop takes a route for the
first time since the start, so they form polynomially many runs of equal steps, or spirals. On a torus this is
Ostrowski's way of writing an integer in terms of the denominators of a continued fraction.

The result is not in the paper. On closed surfaces it bounds the norm of a point push along part of a simple arc
(`Closed/Words/Tame`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

variable {T : Triangulation} {p r s : Cusp} {u v w δ : Perm Cusp}

/-- If no later crossing is nearer to the start of `s`, then the rest of the loop closes up to a simple one. -/
private theorem isArc_rest (hδ : δ ∈ T.deck) (hr : T.IsArc (p, δ p)) (hs : T.IsArc (p, s)) (hv : v ∈ T.meets p (δ p) s)
    (last : ∀ w, ¬ T.IsNextNearer p (δ p) s v w) : T.IsArc (v p, δ p) := by
  obtain ⟨v, rfl⟩ : ∃ w, v = δ * w := ⟨δ⁻¹ * v, by simp⟩
  have reverse {z} : δ * z ∈ T.meets p (δ p) s ↔ z ∈ T.meets p (δ⁻¹ p) s := by
    rw [mem_meets, mem_meets, mul_mem_cancel_left hδ, ← (preservesOrder_of_mem hδ).linked_iff (b := δ⁻¹ p),
      linked_swap_left]
    simp
  refine ((mem_returns_iff (hr.inv hδ) hs).2 ⟨reverse.1 hv, fun z hz before => ?_⟩).2.swap.congr (sameArc_smul hδ _)
  replace hz := reverse.2 hz
  have later := (time_le_time hs hv hz).2 (((preservesOrder_of_mem hδ).shields_iff.2 before).reverse hv.2.swap_left)
  have farther : Before p (δ p) (δ * v)⁻¹ (δ * z)⁻¹ := (time_inv_le_time_inv hr hv hz).1 <| le_of_not_gt fun lt => by
    obtain ⟨w, hw, least⟩ := Set.exists_min_image
      {w ∈ T.meets p (δ p) s | T.time p s (δ * v) < T.time p s w ∧ T.time p (δ p) w⁻¹ < T.time p (δ p) (δ * v)⁻¹}
      (T.time p s) ((finite_meets ..).sep _)
      ⟨_, hz, later.lt_of_ne fun e => lt.ne (by rw [eq_of_time_eq hs hv hz e]), lt⟩
    exact last w ⟨hv, hw.1, hw.2.1, hw.2.2, fun y hy h h' => least y ⟨hy, h, h'⟩⟩
  simp only [Before, mul_inv_rev, Perm.mul_apply, Perm.coe_inv, symm_apply_apply] at farther ⊢
  exact farther.swap.symm

/-- `v` is nearer to the start of `s` than all the crossings since `u`. -/
private structure IsRecord (T : Triangulation) (p r s : Cusp) (u v : Perm Cusp) : Prop where
  since : T.time p s u ≤ T.time p s v
  nearest : ∀ z ∈ T.meets p r s, T.time p s u ≤ T.time p s z → T.time p s z < T.time p s v →
    T.time p r v⁻¹ < T.time p r z⁻¹

private theorem IsRecord.le (h : IsRecord T p r s u v) (next : T.IsNextNearer p r s v w) (hs : T.IsArc (p, s))
    {z : Perm Cusp} (hz : z ∈ T.meets p r s) (since : T.time p s u ≤ T.time p s z)
    (early : T.time p s z < T.time p s w) : T.time p r v⁻¹ ≤ T.time p r z⁻¹ := by
  obtain lt | e | gt := lt_trichotomy (T.time p s z) (T.time p s v)
  · exact (h.nearest z hz since lt).le
  · rw [eq_of_time_eq hs hz next.left e]
  · exact le_of_not_gt fun lt => early.not_ge (next.first z hz gt lt)

private theorem IsRecord.next (h : IsRecord T p r s u v) (next : T.IsNextNearer p r s v w) (hs : T.IsArc (p, s)) :
    IsRecord T p r s u w :=
  ⟨h.since.trans next.later.le, fun _ hz since early => next.nearer.trans_le (h.le next hs hz since early)⟩

/-- There are at most two spirals for each seam of the rest of the cutting sequence, and two more. -/
theorem MeetsAt.exists_spirals {n : ℕ} (start : MeetsAt p (δ p) s u n) (hu : u ∈ T.meets p (δ p) s) (hδ : δ ∈ T.deck)
    (hr : T.IsArc (p, δ p)) (edge : Farey p s) : ∃ L : List (Perm Cusp × ℕ),
      L.length ≤ 2 * ((T.cuttingSequence p (δ p)).drop n).seams.length + 2 ∧ u * (L.map fun d => d.1 ^ d.2).prod = δ ∧
      ∀ d ∈ L, (d.1 ∈ T.deck ∧ T.IsArc (p, d.1 p) ∧ weight p (d.1 p) ≤ weight p (δ p)) ∧ d.2 + n ≤ weight p (δ p) := by
  have hs : T.IsArc (p, s) := isArc_of_farey edge
  let Small (d : Perm Cusp) := d ∈ T.deck ∧ T.IsArc (p, d p) ∧ weight p (d p) ≤ weight p (δ p)
  have small {v w} (hv : v ∈ T.deck) (hw : w ∈ T.deck) (simple : T.IsArc (v p, w p))
      (short : weight (v p) (w p) ≤ weight p (δ p)) : Small (v⁻¹ * w) :=
    have same : T.SameArc (v p, w p) (p, (v⁻¹ * w) p) := ⟨v⁻¹, inv_mem hv, by simp, rfl⟩
    ⟨mul_mem (inv_mem hv) hw, simple.congr same, same.weight_eq.ge.trans short⟩
  have order {a b i j} (hi : MeetsAt p (δ p) s a i) (hj : MeetsAt p (δ p) s b j) (ha : a ∈ T.meets p (δ p) s)
      (hb : b ∈ T.meets p (δ p) s) := (time_le_time hs ha hb).trans (hi.before_iff hj ha.1 hb.1)
  generalize hS : ((T.cuttingSequence p (δ p)).drop n).seams = S
  -- We go backwards from the end of the loop. Each of the `left i` seams after the place `i` pays for two spirals.
  let left (i : ℕ) : ℕ := ((S.map (n + ·.val)).toFinset.filter (i < ·)).card
  -- One spiral fewer is enough, unless the first step repeats a route. Such a spiral can be prolonged backwards.
  suffices all : ∀ y v i, T.time p (δ p) v⁻¹ = y → v ∈ T.meets p (δ p) s → MeetsAt p (δ p) s v i →
      IsRecord T p (δ p) s u v → ∃ L : List (Perm Cusp × ℕ), v * (L.map fun d => d.1 ^ d.2).prod = δ ∧
        (∀ d ∈ L, Small d.1 ∧ d.2 + i ≤ weight p (δ p)) ∧ L.length ≤ 2 * left i + 2 ∧
        (L.length ≤ 2 * left i + 1 ∨ ∃ w m L' c d, L = (v⁻¹ * w, m) :: L' ∧ T.IsNextNearer p (δ p) s v w ∧
          (Rises p (δ p) s v ↔ Rises p (δ p) s w) ∧ T.IsRectangle p (δ p) s v w c d ∧
          T.time p s u ≤ T.time p s c ∧ T.time p s c < T.time p s v) by
    obtain ⟨L, prod, good, few, -⟩ := all _ u n rfl hu start ⟨le_rfl, fun _ _ le lt => absurd le lt.not_ge⟩
    have : left n ≤ S.length := (Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans (by simp))
    exact ⟨L, by omega, prod, good⟩
  intro y
  induction y using Nat.strong_induction_on with | _ y ih => ?_
  rintro v i rfl hv hi record
  -- If there is no further step, then the rest of the loop is one simple loop.
  by_cases last : ∀ w, ¬ T.IsNextNearer p (δ p) s v w
  · have short := hv.2.swap_right.weight_add_le
    rw [weight_eq_zero_iff.2 (.inr (edge.symm.map (deck_le_modular hv.1))), weight_comm (δ p)] at short
    exact ⟨[(v⁻¹ * δ, 1)], by simp, List.forall_mem_singleton.2
      ⟨small hv.1 hδ (isArc_rest hδ hr hs hv last) (by omega), by have := hi.lt; omega⟩, by simp, .inl (by simp)⟩
  obtain ⟨w, next⟩ := not_forall_not.1 last
  have hw := next.right
  obtain ⟨j, hj⟩ := exists_meetsAt edge hw
  have lt : i < j := lt_of_not_ge (mt (order hj hi hw hv).2 next.later.not_ge)
  have inside := hj.lt
  have since := (order start hi hu hv).1 record.since
  obtain ⟨L, prod, good, few, spiral⟩ := ih _ next.nearer w j rfl hw hj (record.next next hs)
  have good' : ∀ d ∈ (v⁻¹ * w, 1) :: L, Small d.1 ∧ d.2 + i ≤ weight p (δ p) := List.forall_mem_cons.2
    ⟨⟨small hv.1 hw.1 (next.isArc hr hs) (hi.weight_lt hj).le, by omega⟩, fun d hd => (good d hd).imp_right (by omega)⟩
  have fewer : (S.map (n + ·.val)).toFinset.filter (j < ·) ⊆ (S.map (n + ·.val)).toFinset.filter (i < ·) :=
    Finset.monotone_filter_right _ fun _ _ => lt.trans
  -- A step across a seam begins a spiral of its own.
  obtain ⟨k, hk, across⟩ | ⟨i', early, same⟩ := ((T.cuttingSequence p (δ p)).drop n).exists_seam_or_earlier
    (i := i - n) (j := j - n) (by omega) (by simp [toList_cuttingSequence]; omega)
  · have : left j < left i := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fewer).2
      ⟨_, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem (hS ▸ hk)), by omega⟩, by simp; omega⟩
    exact ⟨_, by simpa [mul_assoc] using prod, good', by simp; omega, .inl (by simp; omega)⟩
  -- Any other step repeats a route. It uses the spare spiral if there is one, and otherwise equals the next step.
  have : left j ≤ left i := Finset.card_le_card fewer
  obtain ⟨c, d, copy, hc, hd⟩ := hi.exists_copy hj hv.1 hw.1 lt.le (i' := n + i') (by omega) fun k hk => by
    simpa [← add_assoc, Nat.add_sub_of_le since] using same k (by omega)
  have c₁ := (order start hc hu copy.hc).2 (by omega)
  have c₂ := lt_of_not_ge (mt (order hi hc hv copy.hc).1 (by omega))
  have direction := copy.rises_iff hr (record.nearest c copy.hc c₁ c₂) ((record.next next hs).nearest d copy.hd
    ((order start hd hu copy.hd).2 (by omega)) (lt_of_not_ge (mt (order hj hd hw copy.hd).1 (by omega))))
  obtain spare | ⟨w', m, L, c', d', rfl, next', direction', copy', c₁', c₂'⟩ := spiral
  · exact ⟨(v⁻¹ * w, 1) :: L, by simpa [mul_assoc] using prod, good', by simp; omega,
      .inr ⟨w, 1, L, c, d, rfl, next, direction, copy, c₁, c₂⟩⟩
  have step : w⁻¹ * w' = v⁻¹ * w := by
    simp [next.step_eq next' hr hs direction direction' copy' (record.le next hs copy'.hc c₁' c₂'), mul_assoc]
  simp only [step, List.forall_mem_cons] at prod good good'
  exact ⟨(v⁻¹ * w, m + 1) :: L, by simpa [pow_succ', mul_assoc] using prod,
    List.forall_mem_cons.2 ⟨good.1.imp_right (by omega), good'.2.2⟩, few.trans (by omega),
    .inr ⟨w, m + 1, L, c, d, rfl, next, direction, copy, c₁, c₂⟩⟩

/-- A part of the cutting sequence of a simple arc has polynomially many seams. -/
theorem exists_length_seams_le : ∃ c, ∀ (T : Triangulation) (a : Chord) (H n : ℕ), weight a.1 a.2 < 2 ^ H → n < 2 ^ H →
    2 * ((T.cuttingSequence (T.tidyArc a).1 (T.tidyArc a).2).drop n).seams.length + 2 ≤ (T.size + H + 2) ^ c := by
  obtain ⟨k, tidy⟩ := exists_codeLength_tidyArc_le
  have chords : SmallIf (enc : ℕ → Tree) fun N (a : Chord) => codeLength a ≤ (N + 2) ^ k :=
    ⟨fun N => (N + 2) ^ k, by polytime, fun _ _ h => by rwa [← codeLength_eq]⟩
  obtain ⟨c, h⟩ := exists_exponent_of_smallIf <| smallIf_image
    ((smallIf_size_le pbound_unary).prod (chords.prod (.lt_two_pow pbound_unary)))
    (f := fun I => 2 * ((I.1.cuttingSequence I.2.1.1 I.2.1.2).drop I.2.2.val).seams.length + 2) (by polytime)
  refine ⟨c, fun T a H n short early => le_trans ?_ (h (T.size + H) _ ⟨(T, T.tidyArc a, ⟨n⟩),
    ⟨Nat.le_add_right .., tidy T a H short, early.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))⟩, rfl⟩)⟩
  rw [codeLength_eq, size_enc_nat]
  dsimp only
  omega

/-- **The rest of a simple loop after any of its crossings with an edge is a product of polynomially many powers of
simple loops.** -/
theorem exists_spirals : ∃ c, ∀ (T : Triangulation) (p s : Cusp) (δ : Perm Cusp) (H : ℕ), δ ∈ T.deck →
    T.IsArc (p, δ p) → Farey p s → weight p (δ p) < 2 ^ H → ∀ u ∈ T.meets p (δ p) s,
      ∃ L : List (Perm Cusp × ℕ), L.length ≤ (T.size + H + 2) ^ c ∧ (u * (L.map fun d => d.1 ^ d.2).prod) p = δ p ∧
        ∀ d ∈ L, d.1 ∈ T.deck ∧ (d.1 p = p ∨ T.IsArc (p, d.1 p)) ∧ weight p (d.1 p) < 2 ^ (H + 2) ∧ d.2 ≤ 2 ^ H := by
  obtain ⟨c, few⟩ := exists_length_seams_le
  refine ⟨c, fun T p s δ H hδ hr edge short u hu => ?_⟩
  -- Move the whole picture to the lift of the loop that has a short code.
  obtain ⟨γ, hγ, h₁, h₂⟩ := hr.sameArc_tidyArc
  have lift := IsLift.of_mem hγ
  have weights := modular.weight_apply (deck_le_modular hγ)
  have stop : (γ * δ * γ⁻¹) (γ p) = γ (δ p) := by simp
  have hu' := stop ▸ lift.conj_mem_meets.2 hu
  obtain ⟨n, start⟩ := exists_meetsAt (edge.map (deck_le_modular hγ)) hu'
  obtain ⟨L, length, prod, good⟩ := start.exists_spirals hu' (lift.conj_mem hδ) (stop ▸ hr.map lift)
    (edge.map (deck_le_modular hγ))
  have early := start.lt
  simp only [stop, weights] at early length good
  refine ⟨L.map fun d => (γ⁻¹ * d.1 * γ, d.2), ?_, ?_, List.forall_mem_map.2 fun d hd => ?_⟩
  · have := few T (p, δ p) H n short (early.trans short)
    rw [← h₁, ← h₂] at this
    exact (List.length_map _).trans_le (length.trans this)
  · have : ((L.map fun d => (γ⁻¹ * d.1 * γ, d.2)).map fun d => d.1 ^ d.2).prod =
        γ⁻¹ * (L.map fun d => d.1 ^ d.2).prod * γ := by
      simp only [← MulAut.conj_symm_apply, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [this, eq_inv_mul_of_mul_eq prod]
    simp
  · obtain ⟨⟨mem, simple, light⟩, count⟩ := good d hd
    refine ⟨lift.inv_conj_mem mem, .inr (simple.congr ⟨γ⁻¹, inv_mem hγ, by simp, rfl⟩), ?_, by dsimp only; omega⟩
    rw [← weights, pow_add]
    simp only [Perm.mul_apply, Perm.coe_inv, apply_symm_apply]
    omega

end MappingClasses
