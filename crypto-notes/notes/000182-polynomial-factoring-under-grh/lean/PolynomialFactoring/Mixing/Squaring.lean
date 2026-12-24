import PolynomialFactoring.Mixing.Counts

/-!
# Squaring the number of classes (Proposition 11.3)

If no quadruple of rank three were correlated, each eighty fixed points would square the number of classes, and after
`log log n` rounds there would be more classes than points.

The matrix may have many zero entries. Call two points *neighbors* if their entry has the largest size, one. The
argument goes back and forth between the neighborhoods of the two ends of such an entry, and counts only the classes
that meet a set of common neighbors.

The paper runs this argument on any type of rank one. Here it is needed only for points.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω : Type} [Fintype Ω] {M : Coloring Ω} {g : Ω → Ω → ℝ} {P Q : Finset Ω} {D D' : ℕ}

/-- A large invariant set of points contains independent tuples. -/
theorem Invariant.exists_independent (hP : M.Invariant () (· ∈ P)) {x : Ω} (hx : x ∈ P) (one : M.rank x = 1) (l : ℕ)
    (le : l ≤ 1024) : ∃ a : Fin l → Ω, (∀ j, a j ∈ P) ∧ l ≤ M.rank a := by
  induction l with
  | zero => exact ⟨![], (·.elim0), Nat.zero_le _⟩
  | succ l ih =>
    have : M.Short 990 (Fin l → Ω) := Short.fewPoints (le := ⟨by omega⟩)
    have : M.Short 990 (Fin (l + 1) → Ω) := Short.fewPoints (le := ⟨le⟩)
    obtain ⟨a, inside, rank⟩ := ih (by omega)
    obtain ⟨y, same, generic⟩ := M.exists_generic x () a
    obtain ⟨b, rfl, rfl⟩ : ∃ b : Fin (l + 1) → Ω, b 0 = y ∧ Fin.tail b = a := ⟨Fin.cons y a, rfl, rfl⟩
    have tail : M.Determines b (Fin.tail b) := .tuple fun j => M.determines_entry b j.succ
    refine ⟨b, Fin.cases ((hP same).mp hx) inside, ?_⟩
    ranks only [rank, generic.trans one, M.determines_entry b 0]

variable (M g P) in
/-- The generic common neighbors in `P` of forty-one points. -/
def neighbors (z : (Fin 40 → Ω) × Ω) : Finset Ω := {y ∈ P | M.rk y z = 1 ∧ |g y z.2| = 1 ∧ ∀ j, |g y (z.1 j)| = 1}

variable (M g P Q D) in
/-- The induction hypothesis: the common neighbors in `P` of any independent points of `Q` meet at least `D` classes. -/
structure Spread : Prop where
  invariant : M.Invariant () (· ∈ P)
  large : ∃ y ∈ P, M.rank y = 1
  many : ∀ z : (Fin 40 → Ω) × Ω, z.2 ∈ Q → (∀ j, z.1 j ∈ Q) → M.rank z = 41 →
    D ≤ #((M.neighbors g P z).image (M.tp · ()))

theorem tp_fix_unit {l : ℕ} {W : Fin l → Ω} [M.Short 0 (Fin l → Ω)] {deep : 0 < M.depth} (y : Ω) :
    (M.fix W deep).tp y () = M.tp y W := by
  ext
  simp only [mem_tp, same_over_fix]
  exact ⟨fun h => by rearrange h, fun h => by rearrange h⟩

/-- At the start, once the two ends of an edge are fixed, there is a common neighbor. -/
theorem Quasirandom.spread_one (hg : M.Quasirandom g) (deep : 0 < M.depth) {W : Fin 2 → Ω} {y₀ u₀ : Ω}
    (ends : M.Determines W (y₀, u₀) ∧ M.Determines (y₀, u₀) W) (two : M.rank (y₀, u₀) = 2) (edge : |g y₀ u₀| = 1) :
    (M.fix W deep).Spread g (M.tp y₀ u₀) (M.tp u₀ y₀) 1 where
  invariant := invariant_fix.2 (by invariant)
  large := by
    obtain ⟨y, same, generic⟩ := M.exists_generic y₀ u₀ W
    refine ⟨y, mem_tp.2 same, rank_fix.trans ?_⟩
    ranks [M.rk_point_le y₀ u₀, M.rk_point_le u₀ ()]
  many z last others independent := by
    rw [rank_fix] at independent
    obtain ⟨y, same, generic⟩ := M.exists_generic y₀ (z, u₀) W
    have row : M.Invariant y₀ fun u => |g y₀ u| = 1 := by invariant [hg.invariant]
    have common : M.Invariant (z, u₀) fun y => |g y z.2| = 1 ∧ ∀ j, |g y (z.1 j)| = 1 := by invariant [hg.invariant]
    refine card_pos.2 ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_tp.2 (show M.Same (y₀, u₀) (y, u₀) by rearrange same),
      rk_fix.trans ?_, (common same).mp ⟨(row (mem_tp.1 last)).mp edge, fun j => (row (mem_tp.1 (others j))).mp edge⟩⟩)⟩
    ranks [M.rk_point_le y₀ (z, u₀), M.rk_point_le u₀ z, M.rk_point_le z.2 z.1, M.rk_tuple_le z.1 ()]

/-- If fixing `a` breaks each large class into `k` large pieces, the number of classes is multiplied by `k`. -/
theorem Spread.mul (h : M.Spread g P Q D) (hg : M.Quasirandom g) (deep : 0 < M.depth) (a : Fin 40 → Ω) (k : ℕ)
    (pieces : ∀ z : (Fin 40 → Ω) × Ω, M.rk a z = M.rank a → ∀ y₁ ∈ P, M.rk y₁ (z, a) = 1 →
      k ≤ #({y ∈ M.tp y₁ z | M.rk y (z, a) = 1}.image (M.tp · a))) : (M.fix a deep).Spread g P Q (k * D) where
  invariant := (M.fix_refines a deep).invariant h.invariant
  large := by
    obtain ⟨y, hy, one⟩ := h.large
    obtain ⟨y', same, generic⟩ := M.exists_generic y () a
    exact ⟨y', (h.invariant same).mp hy, rank_fix.trans (by ranks)⟩
  many z last others independent := by
    rw [rank_fix] at independent
    have before : M.rank z = 41 := by ranks [M.rk_point_le z.2 z.1, M.rk_tuple_le z.1 ()]
    simp only [tp_fix_unit]
    -- Each new class lies in an old one.
    let old (C : Finset Ω) : Finset Ω := C.biUnion (M.tp · ())
    have old_eq (y : Ω) : old (M.tp y a) = M.tp y () := Finset.ext fun x => mem_biUnion.trans
      ⟨fun ⟨y', hy', hx⟩ => mem_tp.2 (Same.trans (by rearrange mem_tp.1 hy') (mem_tp.1 hx)),
        fun hx => ⟨y, M.self_mem_tp y a, hx⟩⟩
    let new := ((M.fix a deep).neighbors g P z).image (M.tp · a)
    have each : ∀ C ∈ (M.neighbors g P z).image (M.tp · ()), k ≤ #{C' ∈ new | old C' = C} := by
      intro C hC
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hC
      obtain ⟨inside, one, adjacent⟩ := mem_filter.1 hy
      obtain ⟨y₁, same, generic⟩ := M.exists_generic y z a
      have common : M.Invariant z fun y => y ∈ P ∧ |g y z.2| = 1 ∧ ∀ j, |g y (z.1 j)| = 1 := by
        invariant [hg.invariant, h.invariant]
      refine (pieces z (by ranks only [before, independent]) y₁ ((common same).mp ⟨inside, adjacent⟩).1
        (generic.trans one)).trans (card_le_card fun C' hC' => ?_)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hC'
      have alike := same.trans (mem_tp.1 (mem_filter.1 hx).1)
      have too := (common alike).mp ⟨inside, adjacent⟩
      exact mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨too.1, rk_fix.trans (mem_filter.1 hx).2, too.2⟩),
        (old_eq x).trans (tp_eq (by rearrange alike.symm))⟩
    calc k * D ≤ k * #((M.neighbors g P z).image (M.tp · ())) := Nat.mul_le_mul_left k (h.many z last others before)
      _ = ∑ _C ∈ (M.neighbors g P z).image (M.tp · ()), k := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum each
      _ ≤ #new := (sum_card_fiberwise_eq_card_filter _ _ _).trans_le (card_filter_le _ _)

/-- Fixing more points loses no classes. -/
theorem Spread.fix (h : M.Spread g P Q D) (hg : M.Quasirandom g) (deep : 0 < M.depth) (a : Fin 40 → Ω) :
    (M.fix a deep).Spread g P Q D :=
  Nat.one_mul D ▸ h.mul hg deep a 1 fun _ _ _ _ one =>
    card_pos.2 ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨M.self_mem_tp _ _, one⟩)⟩

theorem Spread.of_le (h : M.Spread g P Q D) (le : D' ≤ D) : M.Spread g P Q D' :=
  ⟨h.invariant, h.large, fun z h₁ h₂ h₃ => le.trans (h.many z h₁ h₂ h₃)⟩

/-- Half a round: forty rows from `P` multiply the classes of `P` by more than the number of classes of `Q`. -/
theorem Spread.square (rows : M.Spread g P Q D) (columns : M.Spread g Q P D') (hg : M.Quasirandom g)
    (four : FourAtATime g Q) (deep : 0 < M.depth) :
    ∃ M' : Coloring Ω, M'.depth + 1 = M.depth ∧ M'.Quasirandom g ∧ M'.Spread g P Q ((D' + 1) * D) ∧
      M'.Spread g Q P D' := by
  obtain ⟨x, hx, one⟩ := rows.large
  obtain ⟨a, inside, rank⟩ := rows.invariant.exists_independent hx one 40 (by omega)
  refine ⟨M.fix a deep, M.depth_fix a deep, hg.refine (M.fix_refines a deep),
    rows.mul hg deep a _ fun z independent y₁ hy generic => ?_, columns.fix hg deep a⟩
  have forty : M.rank a = 40 := (M.rk_tuple_le a ()).antisymm rank
  refine (Nat.succ_le_succ (columns.many (a, y₁) hy inside (by ranks [M.rk_point_le y₁ a]))).trans
    (hg.many_pieces four columns.invariant (independent.trans forty) generic fun v hv => ?_)
  obtain ⟨hv, one, last, others⟩ := mem_filter.1 hv
  refine ⟨hv, one, ?_⟩
  rw [← sq_abs, abs_mul, abs_prod, hg.abs_comm, last, prod_eq_one fun j _ => (hg.abs_comm _ _).trans (others j)]
  norm_num

/-- Each round squares the number of classes, and there are never more classes than points. -/
theorem Spread.pow_le (fourP : FourAtATime g P) (fourQ : FourAtATime g Q) (t : ℕ) {M : Coloring Ω} {D : ℕ}
    (hg : M.Quasirandom g) (rows : M.Spread g P Q D) (columns : M.Spread g Q P D) (deep : 2 * t + 2 ≤ M.depth) :
    ((D + 1) * D) ^ 2 ^ t ≤ Fintype.card Ω := by
  obtain ⟨M₁, depth₁, hg, rows, columns⟩ := rows.square columns hg fourQ (by omega)
  match t with
  | 0 =>
    obtain ⟨x, hx, one⟩ := columns.large
    obtain ⟨a, inside, rank⟩ := columns.invariant.exists_independent hx one 40 (by omega)
    obtain ⟨y, same, generic⟩ := M₁.exists_generic x () a
    have := rows.many (a, y) ((columns.invariant same).mp hx) inside
      (by ranks only [rank, generic.trans one, M₁.rk_tuple_le a ()])
    simpa using this.trans (Finset.card_image_le.trans (card_le_univ _))
  | t + 1 =>
    have grows : D ≤ (D + 1) * D := Nat.le_mul_of_pos_left D D.succ_pos
    obtain ⟨M₂, depth₂, hg, columns, rows⟩ := columns.square rows hg fourP (by omega)
    refine le_trans ?_ (Spread.pow_le fourP fourQ t hg rows
      (columns.of_le (Nat.mul_le_mul_right D (Nat.succ_le_succ grows))) (by omega))
    rw [pow_succ', pow_mul, sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _

/-- **Proposition 11.3**, for points. A quasirandom matrix with a generic entry of size one has a correlated quadruple
of rank three. -/
theorem Quasirandom.exists_correlated (hg : M.Quasirandom g) (deep : 2 * rounds Ω ≤ M.depth + 10) {y₀ u₀ : Ω}
    (two : M.rank (y₀, u₀) = 2) (edge : |g y₀ u₀| = 1) : ∃ p q, Correlated g p q ∧ 3 ≤ M.rank (p, q) := by
  by_contra none
  have four {y u : Ω} (one : M.rank y = 1) : FourAtATime g (M.tp y u) :=
    hg.four_at_a_time (fun p q h => Nat.le_of_not_lt fun k => none ⟨p, q, h, k⟩) one fun x hx => by
      rearrange mem_tp.1 hx
  have := ten_le_rounds (Ω := Ω)
  have pos : 0 < M.depth := by omega
  obtain ⟨W, first, second⟩ : ∃ W : Fin 2 → Ω, M.Determines W (y₀, u₀) ∧ M.Determines (y₀, u₀) W :=
    ⟨![y₀, u₀], (M.determines_entry ![y₀, u₀] 0).pair (M.determines_entry ![y₀, u₀] 1),
      .tuple (Fin.forall_fin_two.2 ⟨(Determines.refl M (y₀, u₀)).fst, (Determines.refl M (y₀, u₀)).snd⟩)⟩
  have := M.rk_point_le y₀ ()
  have := M.rk_point_le u₀ ()
  have rows := hg.spread_one pos ⟨first, second⟩ two edge
  have columns := hg.spread_one pos (W := W) (y₀ := u₀) (u₀ := y₀) ⟨by determined, by determined⟩ (by ranks)
    ((hg.abs_comm _ _).trans edge)
  have many := Spread.pow_le (four (y := y₀) (by ranks)) (four (y := u₀) (by ranks)) (rounds Ω - 10 + 1)
    (hg.refine (M.fix_refines W pos)) rows columns (by have := M.depth_fix W pos; omega)
  exact (many.trans card_le_two_pow_two_pow).not_gt
    (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)))

end PolynomialFactoring.Coloring
