import DepthThree.Circuits
import DepthThree.Correlation
import Shared.Complexity.Boolean.Switching

/-!
# A small circuit gives a correlated CNF (Lemma 6.3, and Step 2 of Section 11)

The top two layers of a circuit write the function, or its negation, as an OR of few ANDs. If the wires below them are
CNFs of width `k`, or nearly so, then one of these ANDs is a CNF of width `k` that is correlated with the function. At
depth three the wires below are clauses and terms, and long clauses are shortened. At greater depth the switching lemma
makes them narrow.

A circuit is given here by the set `S` of the functions that its gates compute, and `InNetwork .andOr S d u` says that
`u` is computed by one of its wires at depth at most `d`.
-/

@[expose] public noncomputable section

namespace DepthThree

open Complexity Finset

variable {ι : Type} {S : Finset ((ι → Bool) → Bool)} {h u : (ι → Bool) → Bool} {d k : ℕ}

/-! ## The top two layers -/

/-- The set `A` is an AND of wires of depth at most `d` and their negations. -/
def IsConjunction (S : Finset ((ι → Bool) → Bool)) (d : ℕ) (A : (ι → Bool) → Prop) : Prop :=
  ∀ x, ¬A x → ∃ u, InNetwork .andOr ↑S d u ∧ ∀ y, u y = u x → ¬A y

theorem isConjunction_self (hu : InNetwork .andOr ↑S d u) (b : Bool) : IsConjunction S d (u · = b) :=
  fun _ hx => ⟨u, hu, fun _ same hy => hx (same.symm.trans hy)⟩

/-- A gate or its negation is an AND. -/
theorem exists_isConjunction (hu : InNetwork .andOr ↑S (d + 1) u) : ∃ b, IsConjunction S d (u · = b) := by
  cases hu with
  | input _ i => exact ⟨true, isConjunction_self (.input d i) _⟩
  | const _ b => exact ⟨true, isConjunction_self (.const d b) _⟩
  | @gate _ g arg hg wires _ =>
    obtain ⟨s, t, eq⟩ := GateSet.andOr_iff.1 hg
    have and (v) : g.fn v = !t ↔ ∀ a, v a = s a := by cases t <;> simp [eq]
    refine ⟨!t, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := not_forall.1 (mt (and _).2 hx)
    exact ⟨arg a, wires a, fun y same hy => ha (same.symm.trans ((and _).1 hy a))⟩

/-- A function or its negation is an OR of wires, each of which is an AND of wires two layers below the top. -/
theorem exists_cover (hh : InNetwork .andOr ↑S (d + 2) h) : ∃ b, ∀ x, h x ≠ b →
    ∃ w, InNetwork .andOr ↑S (d + 1) w ∧ IsConjunction S d (w · = w x) ∧ ∀ y, w y = w x → h y ≠ b := by
  obtain ⟨b, top⟩ := exists_isConjunction hh
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨w, hw, implies⟩ := top x hx
  obtain ⟨c, middle⟩ := exists_isConjunction hw
  by_cases eq : w x = c
  · exact ⟨w, hw, eq ▸ middle, implies⟩
  · -- An OR below the OR is replaced by one of its inputs.
    obtain ⟨u, hu, below⟩ := middle x eq
    refine ⟨u, hu.mono subset_rfl d.le_succ, isConjunction_self hu _, fun y same => implies y ?_⟩
    exact (Bool.eq_not.2 (below y same)).trans (Bool.eq_not.2 eq).symm

variable [Fintype ι]

theorem exists_wires (S : Finset ((ι → Bool) → Bool)) : ∃ wires : Finset ((ι → Bool) → Bool),
    #wires ≤ #S + Fintype.card ι + 2 ∧ ∀ d u, InNetwork .andOr ↑S d u → u ∈ wires := by
  classical
  refine ⟨S ∪ univ.image (fun i x => x i) ∪ univ.image fun b _ => b, ?_, fun d u hu => ?_⟩
  · grw [card_union_le, card_union_le, card_image_le, card_image_le]
    rfl
  · cases hu with
    | input _ i => exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨i, mem_univ i, rfl⟩))
    | const _ b => exact mem_union_right _ (mem_image.2 ⟨b, mem_univ b, rfl⟩)
    | gate _ _ mem => exact mem_union_left _ (mem_union_left _ mem)

/-- The set `A` becomes the solution set of a CNF of width `k` when a `2^(-k)` fraction of the cube is taken out. -/
def NearlyNarrow (k : ℕ) (A : (ι → Bool) → Prop) : Prop :=
  ∃ N, Narrow k N ∧ (∀ x, N x → A x) ∧ ((unif (ι → Bool)).pr fun x => A x ∧ ¬N x) ≤ 1 / 2 ^ k

theorem Narrow.nearly {A : (ι → Bool) → Prop} (hA : Narrow k A) : NearlyNarrow k A :=
  ⟨A, hA, fun _ => id, by simp⟩

/-- A CNF on whose solutions `h` is constant is as correlated with `h` as it is large. -/
theorem Narrow.pr_le {N : (ι → Bool) → Prop} (hN : Narrow k N) {b : Bool} (constant : ∀ x, N x → h x ≠ b) :
    (unif (ι → Bool)).pr N ≤ cnfCorrelation k fun x => bitSign (h x) := by
  classical
  refine le_of_eq_of_le ?_ (hN.correlation_le _)
  rw [correlation_eq, Law.ex_congr _ (ψ := fun x => if N x then bitSign (!b) else 0)
    fun x => if_ctx_congr Iff.rfl (fun hx => congrArg _ (Bool.eq_not.2 (constant x hx))) fun _ => rfl,
    Law.ex_ite, mul_zero, add_zero, abs_mul, abs_bitSign, mul_one, abs_of_nonneg (Law.pr_nonneg _ _)]

/-- Suppose that, after a substitution `φ`, the wires two layers below the top are nearly CNFs of width `k`, and the
function has correlation at most `2^(-k)` with such CNFs. Then the circuit has about `2^k / 8` wires or more. -/
theorem two_pow_le_of_nearlyNarrow (hh : InNetwork .andOr ↑S (d + 2) h) (φ : (ι → Bool) → ι → Bool)
    (low : ∀ u, InNetwork .andOr ↑S d u → ∀ b, NearlyNarrow k fun x => u (φ x) = b)
    (uncorrelated : (cnfCorrelation k fun x => bitSign (h (φ x))) ≤ 1 / 2 ^ k) :
    2 ^ k ≤ 8 * (#S + Fintype.card ι + 2) + 1 := by
  classical
  obtain ⟨wires, few, mem⟩ := exists_wires S
  obtain ⟨b, cover⟩ := exists_cover hh
  choose! short narrow inside rarely using low
  let lower := {t ∈ wires ×ˢ (univ : Finset Bool) | InNetwork .andOr ↑S d t.1}
  let upper := {t ∈ wires ×ˢ (univ : Finset Bool) | IsConjunction S d (t.1 · = t.2) ∧ ∀ y, t.1 y = t.2 → h y ≠ b}
  -- The CNF for the wire `t` is the AND of the shortened wires that it implies.
  let cnf (t : ((ι → Bool) → Bool) × Bool) (x : ι → Bool) :=
    ∀ u c, InNetwork .andOr ↑S d u → (∀ y, t.1 y = t.2 → u y = c) → short u c x
  have lost := Law.pr_exists_mem_le_card_mul (unif (ι → Bool)) lower fun t ht => rarely t.1 (mem_filter.1 ht).2 t.2
  have kept := Law.pr_exists_mem_le_card_mul (unif (ι → Bool)) upper (E := cnf) (p := 1 / 2 ^ k) fun t ht => by
    obtain ⟨-, and, implies⟩ := mem_filter.1 ht
    refine (Narrow.pr_le (b := b) (.all fun u => .all fun c => .all fun hu => .all fun _ => narrow u hu c)
      fun x hx => implies _ (by_contra fun out => ?_)).trans uncorrelated
    obtain ⟨u, hu, rejects⟩ := and _ out
    simpa using inside u hu _ x (hx u (!u (φ x)) hu fun y hy => Bool.eq_not.2 fun same => rejects y same hy)
  have covered := (Law.pr_le_add (unif (ι → Bool)) (E := fun x => h (φ x) ≠ b) fun x hx => by
    obtain ⟨w, hw, good⟩ := cover _ hx
    refine or_iff_not_imp_left.2 fun intact =>
      ⟨(w, w (φ x)), mem_filter.2 ⟨mem_product.2 ⟨mem _ w hw, mem_univ _⟩, good⟩, ?_⟩
    exact fun u c hu implied => by_contra fun out =>
      intact ⟨(u, c), mem_filter.2 ⟨mem_product.2 ⟨mem _ u hu, mem_univ _⟩, hu⟩, implied _ rfl, out⟩).trans
    (add_le_add lost kept)
  have balanced : 1 - 1 / 2 ^ k ≤ 2 * (unif (ι → Bool)).pr fun x => h (φ x) ≠ b := by
    have mean := abs_le.1 ((abs_ex_le_cnfCorrelation k _).trans uncorrelated)
    have agree := Law.ex_bitSign_mul (unif (ι → Bool)) (fun x => h (φ x)) fun _ => b
    rw [Law.ex_mul_const] at agree
    rw [Law.pr_not]
    rcases bitSign_eq_or b with eq | eq <;> rw [eq] at agree <;> linarith [mean.1, mean.2]
  have count : (#lower + #upper : ℝ) ≤ 4 * (#S + Fintype.card ι + 2) := by
    have : #(wires ×ˢ (univ : Finset Bool)) = #wires * 2 := card_product _ _
    have : #lower ≤ _ := card_filter_le _ _
    have : #upper ≤ _ := card_filter_le _ _
    norm_cast
    omega
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← one_le_div (by positivity), div_eq_mul_one_div]
  linarith [mul_le_mul_of_nonneg_right count (by positivity : (0 : ℝ) ≤ 1 / 2 ^ k)]

/-- When the number of inputs is negligible, such a bound on the wires is a bound on the gates. -/
theorem two_rpow_le_of_wires {t : ℝ} {s n : ℕ} (wires : 2 ^ ⌊t⌋₊ ≤ 8 * (s + n + 2) + 1) (large : 10 ≤ t)
    (inputs : n + 3 ≤ (2 : ℝ) ^ (t / 2)) : (2 : ℝ) ^ (t / 2) ≤ s := by
  have wires : (2 : ℝ) ^ ⌊t⌋₊ ≤ 8 * (s + n + 2) + 1 := by exact_mod_cast wires
  have := Real.rpow_le_rpow_of_exponent_le one_le_two
    (by push_cast; linarith [Nat.lt_floor_add_one t] : t / 2 + (4 : ℕ) ≤ ⌊t⌋₊)
  rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast] at this
  linarith

/-! ## Depth three: shorten the clauses -/

/-- The negation of an AND of literals is a clause. Cutting it down to `k` literals loses few of its solutions. -/
theorem Narrow.nearly_not {A : (ι → Bool) → Prop} (hA : Narrow 1 A) (k : ℕ) : NearlyNarrow k fun x => ¬A x := by
  classical
  by_cases nonempty : ∃ z, A z
  swap
  · exact Narrow.nearly fun x hx => absurd ⟨x, not_not.1 hx⟩ nonempty
  obtain ⟨z, hz⟩ := nonempty
  let V : Finset ι := {i | ∀ x, A x → x i = z i}
  have term (x) : A x ↔ ∀ i ∈ V, x i = z i := by
    refine ⟨fun hx i hi => (mem_filter.1 hi).2 x hx, fun same => by_contra fun out => ?_⟩
    obtain ⟨I, one, rejects⟩ := hA x out
    refine rejects z (fun i hi => (same i (mem_filter.2 ⟨mem_univ i, fun y hy => ?_⟩)).symm) hz
    have other (y) (hy : A y) : y i = !x i :=
      Bool.eq_not.2 fun eq => rejects y (fun l hl => card_le_one.1 one i hi l hl ▸ eq) hy
    rw [other y hy, other z hz]
  have clause {I : Finset ι} (small : #I ≤ k) : Narrow k fun x => ¬∀ i ∈ I, x i = z i :=
    .of_dependsOn small fun x y same => propext (not_congr (forall₂_congr fun i hi => by rw [same i hi]))
  rcases le_total #V k with short | long
  · exact ((clause short).congr fun x => not_congr (term x)).nearly
  obtain ⟨I, sub, card⟩ := exists_subset_card_eq long
  refine ⟨_, clause card.le, fun x no hx => no fun i hi => (term x).1 hx i (sub hi),
    (Law.pr_mono _ fun x hx => not_not.1 hx.2).trans ?_⟩
  rw [unif_fun, Law.iid, Law.pr_pi_forall_mem _ I fun i b => b = z i]
  simp [pr_unif_eq, card]

/-- **Lemma 6.3.** A function whose correlation with CNFs of width `k` is at most `2^(-k)` needs about `2^k / 8` gates
and inputs at depth three. -/
theorem size_three_of_uncorrelated {f : (ι → 𝔽₂) → 𝔽₂} (pos : 1 ≤ k)
    (uncorrelated : cnfCorrelation k (sign f) ≤ 1 / 2 ^ k) :
    2 ^ k ≤ 8 * (size 3 f + Fintype.card ι + 2) + 1 := by
  obtain ⟨S, small, network⟩ := mapInSizeDepth_iff_network.1 ((size_le_iff (f := f) (D := 3) (by omega)).1 le_rfl)
  refine (two_pow_le_of_nearlyNarrow (network ()) id (fun u hu b => ?_) uncorrelated).trans (by omega)
  obtain ⟨c, and⟩ := exists_isConjunction hu
  have term : Narrow 1 (u · = c) := fun x hx => by
    obtain ⟨v, hv, rejects⟩ := and x hx
    cases hv with
    | input _ i => exact ⟨{i}, le_rfl, fun y same => rejects y (same i (mem_singleton_self i))⟩
    | const _ b => exact ⟨∅, Nat.zero_le 1, fun y _ => rejects y rfl⟩
  by_cases eq : b = c
  · exact eq ▸ (term.mono pos).nearly
  · simpa only [Bool.eq_not.2 eq, Bool.eq_not, id] using term.nearly_not k

/-! ## Greater depth: the switching lemma -/

/-- The same bound at depth `d + 3`, for a function that is still uncorrelated with CNFs of width `k` after most of the
restrictions that the switching lemma asks for. -/
theorem size_of_uncorrelated_after_restriction [DecidableEq ι] {f : (ι → 𝔽₂) → 𝔽₂} (pos : 1 ≤ k) {bad : Finset ι → Prop}
    (rare : (randomSubset ι (1 / (10 * (10 * k) ^ d))).pr bad ≤ 1 / 2)
    (uncorrelated : ∀ P, ¬bad P → ∀ x, (cnfCorrelation k fun y => sign f (P.piecewise y x)) ≤ 1 / 2 ^ k) :
    2 ^ k ≤ 8 * (size (d + 3) f + Fintype.card ι + 2) + 1 := by
  obtain ⟨S, small, network⟩ := mapInSizeDepth_iff_network.1 ((size_le_iff (f := f) (D := d + 3) (by omega)).1 le_rfl)
  rcases le_or_gt (2 ^ k) #S with large | lt
  · omega
  have switching := (mapInSizeDepth_iff_network (F := fun x (u : {u // InNetwork .andOr ↑S (d + 1) u}) => u.1 x)).2
    ⟨S, le_rfl, fun u => u.2⟩ |>.switching pos
  have half : (#S : ℝ) / 2 ^ (k + 1) < 1 / 2 := by
    rify at lt
    rw [div_lt_iff₀ (by positivity), pow_succ]
    linarith
  let deep (t : Finset ι × (ι → Bool)) :=
    ∃ u : {u // InNetwork .andOr ↑S (d + 1) u}, ¬HasDecisionTree (fun y => u.1 (t.1.piecewise y t.2)) k
  simp only [randomRestriction_eq_bind, Law.pr_bind, Law.pr_map, fill_eq_piecewise] at switching
  rw [← Law.pr_prod _ _ deep] at switching
  rw [← Law.prod_map_fst (randomSubset ι _) (unif (ι → Bool)), Law.pr_map] at rare
  obtain ⟨⟨P, x⟩, -, good⟩ := Law.exists_not_of_pr_lt_one _
    (((Law.pr_or_le _ _ _).trans (add_le_add rare switching)).trans_lt (by linarith))
  refine (two_pow_le_of_nearlyNarrow (network ()) (P.piecewise · x) (fun u hu b => Narrow.nearly fun y hy => ?_)
    (uncorrelated P (fun h => good (.inl h)) x)).trans (by omega)
  have shallow : HasDecisionTree (fun y => u (P.piecewise y x)) k := by_contra fun h => good (.inr ⟨⟨u, hu⟩, h⟩)
  exact (shallow.exists_certificate y).imp fun I hI => ⟨hI.1, fun z same hz => hy ((hI.2 z same).symm.trans hz)⟩

end DepthThree
