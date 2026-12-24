import ThresholdCircuits.Shrink.Pool
import ThresholdCircuits.Shrink.Mosaic

/-!
# Collecting a mosaic into a few formulas

A mosaic has far too many terms. We add up all terms of one branch that have the same total counters, checks and
degree. One formula computes this sum, and its degree is about that of a single term, although the long strings and the
expensive tiles may be anywhere. These formulas take the place of the paper's two networks for all outcomes.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared Magnitude Pool

section

variable {V G A Label D : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype A] [Fintype Label]
  [Fintype D] (act : G → V → V)

/-- The directed edge on which the vertex `v` sends (`true`) or receives (`false`), named after its sender. -/
def sentOn (v : V) (k : G × Bool) : G × V := (k.1, bif k.2 then v else act k.1 v)

/-- Matching tiles are the same thing as a string for each edge and a label for each vertex. -/
theorem sum_tiles_withTotals (B : ℕ) (T : V → Label → (G × Bool → List A) → ℤ) (stat : Label → D → ℕ) (a : D → ℕ) :
    ∑ x : V → Tile Label G A B, (if ∑ v, stat (x v).1 = a then tileValue act T x else 0) =
      ∑ z : G × V → Str A B, withTotals stat (fun v d => T v d fun k => (z (sentOn act v k)).1) a := by
  classical
  let lay (p : (G × V → Str A B) × (V → Label)) (v : V) : Tile Label G A B := (p.2 v, fun k => p.1 (sentOn act v k))
  let read (x : V → Tile Label G A B) := (fun k : G × V => (x k.2).2 (k.1, true), fun v => (x v).1)
  unfold withTotals
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective lay (Function.LeftInverse.injective (g := read) fun _ => rfl) _ _
    (fun x hx => ?_) fun p => ?_).symm
  · refine ite_eq_right_iff.2 fun _ => ite_eq_right fun matched => hx ⟨read x, ?_⟩
    refine funext fun v => Prod.ext rfl (funext fun ⟨g, sends⟩ => ?_)
    cases sends
    exacts [Subtype.ext (matched v g).symm, rfl]
  · exact if_congr .rfl (ite_eq_left fun _ _ => rfl).symm rfl

end

/-- **One formula sums over all ways to lay tiles with the totals `a`.** The statistic `k₀` bounds the degree of a tile
and the length of its strings. -/
theorem eventually_cheap_sum_tiles (G : Type) [Fintype G] [DecidableEq G] : ∀ᶠ c in atTop,
    ∀ {V Label D Ω ι : Type} [Fintype V] [DecidableEq V] [Fintype Label] [Fintype D] {N σ Z j : ℕ} {cells : Ω → ι → ℕ}
      (act : G → V → V) (B : ℕ) {T : Ω → V → Label → (G × Bool → List (Bits N)) → ℤ} (stat : Label → D → ℕ) (k₀ : D)
      {a : D → ℕ} (_cheap : ∀ v d, CheapOnStrings (wordCode N) cells (mag σ) (stat d k₀) (T · v d))
      (_short : ∀ ω v d z, T ω v d z ≠ 0 → ∀ k, (z k).length ≤ stat d k₀) (_vertices : Fintype.card V ≤ 2 ^ j)
      (_totals : ∀ k, a k < Z) (_halving : (2 * Z ^ Fintype.card D + 1) ^ j ≤ mag σ)
      (_labels : Fintype.card Label ≤ mag σ) (_tokens : N ≤ 2 ^ σ)
      (_edges : Fintype.card G * (Z + Fintype.card V) < mag σ),
      Cheap cells (mag (σ + c)) (c * (a k₀ + 2 ^ j)) fun ω =>
        ∑ x : V → Tile Label G (Bits N) B, if ∑ v, stat (x v).1 = a then tileValue act (T ω) x else 0 := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card ((G × Bool) × Bool) = q := ⟨_, rfl⟩
  let S (Y : ℕ) := Y * ((Y + 1) * (Y ^ q * (q * Y + 1 + Y) + 1 + 1) + 1)
  have poly : PolyBounded fun Y => Y * (Y * pairSize Y + 1 + S Y + Y * Y + Y * Y) + 1 := by
    simp only [S, pairSize]; fun_prop
  filter_upwards [eventually_le_mag_add poly, eventually_ge_atTop (q + 5 * Fintype.card G + 8)] with c size hc
  intro V Label D Ω ι _ _ _ _ N σ Z j cells act B T stat k₀ a cheap short vertices totals halving labels tokens edges
  rw [mul_add] at edges
  let g (ω : Ω) (z : G × V → List (Bits N)) := withTotals stat (fun v d => T ω v d fun k => z (sentOn act v k)) a
  -- Each tile looks up where its strings are. Then we sum over the labels, by halving.
  have overLabels : CheapOnPool (wordCode N) cells (mag σ) (S (mag σ)) ((q + 2) * a k₀ + 2 ^ j) g := by
    intro Ω' ι' cells' φ pool n pos hφ hpool small
    refine (Cheap.withTotals (c := q + 2) (s := mag σ ^ q * (q * mag σ + 1 + mag σ) + 1) (fun v d => ?_) vertices
      totals).mono (by simp only [S]; gcongr) le_rfl
    refine (Cheap.branch (fun k : (G × Bool) × Bool => pos (sentOn act v k.1, k.2)) (fun ω _ => small ω _)
      (f := fun i ω => T (φ ω) v d fun k => (pool ω).extract (i (k, false)) (i (k, true)))
      fun i => cheap v d _ _ _ φ _ hφ fun k => isString_extract hpool _ _).mono (by rw [hq]) ?_
    linarith only [hq, Nat.le_mul_of_pos_right (q + 1) (cheap v d).one_le.2]
  have total (ω : Ω) (z : _) (ne : g ω z ≠ 0) : ∑ e, (z e).length ≤ Fintype.card G * a k₀ := by
    obtain ⟨d, -, term⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨e, product⟩ := ite_ne_right_iff.1 term
    rw [← e, Fintype.sum_prod_type, Finset.sum_apply]
    exact (sum_le_sum fun g _ => sum_le_sum fun v hv =>
      short _ _ _ _ (prod_ne_zero_iff.1 product v hv) (g, true)).trans (sum_const _).le
  have := Nat.mul_le_mul_left (Fintype.card G) (totals k₀).le
  have overStrings := overLabels.sum total (by omega) (by rw [Fintype.card_prod]; omega)
    ((one_mul _).trans_le (two_pow_le_mag tokens)) B
  refine (overStrings.mono (size σ) (le_trans ?_ (Nat.mul_le_mul_right _ hc))).congr fun ω => sum_tiles_withTotals ..
  simp only [wordCode, Fintype.card_prod]
  linarith only [Nat.mul_le_mul_left (Fintype.card G) vertices, j.two_pow_pos,
    Nat.zero_le (q * 2 ^ j + 4 * (Fintype.card G * a k₀) + 6 * a k₀)]

namespace Mosaic

section Statistics

variable {Ω Branch V G Check : Type} {N B : ℕ} {Λ : Layout Ω Branch V} {act : G → V → V} (M : Mosaic Λ act Check N B)
  (r Z : ℕ)

/-- The checks of a label, and its counters in the first `r` rounds. -/
def signed (l : M.Label) : Check ⊕ Fin r × Counter → ℤ := Sum.elim (M.check l) fun k => M.counters l k.1 k.2

/-- The statistics of a label: its degree, and its checks and counters, raised by `Z` so that they are not negative. -/
def stat (l : M.Label) : Option (Check ⊕ Fin r × Counter) → ℕ
  | none => M.degree l
  | some k => (M.signed r l k + Z).toNat

variable [Fintype V] {M r Z}

theorem sum_signed_eq (small : ∀ l k, |M.signed r l k| ≤ Z) {d d' : V → M.Label}
    (e : ∑ v, M.stat r Z (d v) = ∑ v, M.stat r Z (d' v)) (k : Check ⊕ Fin r × Counter) :
    ∑ v, M.signed r (d v) k = ∑ v, M.signed r (d' v) k := by
  have cast (l : M.Label) : (M.stat r Z l (some k) : ℤ) = M.signed r l k + Z :=
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.1 (abs_le.1 (small l k)).1)
  simpa only [Finset.sum_apply, Nat.cast_sum, cast, sum_add_distrib, add_left_inj] using
    congrArg (fun t : _ → ℕ => (t (some k) : ℤ)) e

theorem sum_stat_le (small : ∀ l k, |M.signed r l k| ≤ Z) (degree : ∀ l, M.degree l ≤ Z) (d : V → M.Label)
    (k : Option (Check ⊕ Fin r × Counter)) : (∑ v, M.stat r Z (d v)) k ≤ Fintype.card V * (Z + Z) := by
  rw [Finset.sum_apply]
  refine (sum_le_sum fun v _ => ?_).trans (sum_const (Z + Z)).le
  obtain _ | k := k
  · exact le_add_right (degree _)
  · have := abs_le.1 (small (d v) k)
    simp only [stat]
    omega

/-- The terms with the same branch and totals as a valid term are valid too. -/
theorem sum_value_eq [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype Branch] [DecidableEq Branch] [Fintype Check]
    (small : ∀ l k, |M.signed r l k| ≤ Z) {b : Branch} {d : V → M.Label} (valid : M.Valid b d) (ω : Ω) :
    ∑ t : M.Term, (if (t.1, ∑ v, M.stat r Z (t.2 v).1) = (b, ∑ v, M.stat r Z (d v)) then M.value ω t else 0) =
      ∑ x : V → Tile M.Label G (Bits N) B,
        if ∑ v, M.stat r Z (x v).1 = ∑ v, M.stat r Z (d v) then tileValue act (M.tile b ω) x else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single b fun b' ne => by
    exact sum_eq_zero fun _ _ => ite_eq_right fun e => ne (congrArg Prod.fst e)]
  refine sum_congr rfl fun x _ => ite_congr (by simp) (fun e => ite_eq_left fun k => ?_) fun _ => rfl
  exact (valid k).trans_eq (sum_signed_eq small e (.inl k)).symm

end Statistics

/-- **A mosaic can be collected into formulas,** if their size is enough to remember the totals at all levels of the
halving. -/
theorem eventually_simplifies (G : Type) [Fintype G] [DecidableEq G] : ∀ᶠ c : ℕ in atTop,
    ∀ {Ω ι Branch V Check : Type} [Fintype Branch] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype Check]
      {Λ : Layout Ω Branch V} {act : G → V → V} {N B a σ j e W : ℕ} {M : Mosaic Λ act Check N B} {R : Rounds}
      {f : Ω → ℤ} {cells : Ω → ι → ℕ} {target : ℝ} (_h : M.Represents (wordCode N) R f a σ W target)
      (_stored : ∀ b v i, IsCell cells fun ω => Λ.cells (Λ.kind b v) (Λ.view b v ω) i)
      (_branches : Fintype.card Branch ≤ mag a) (_vertices : Fintype.card V ≤ mag j) (_worst : W ≤ mag a)
      (_dimension : Fintype.card Check + R.count * 3 + 1 ≤ 2 ^ e) (_tokens : N ≤ 2 ^ σ)
      (_room : j ≤ a ∧ a + e + j + c ≤ σ),
      Simplifies (R.scale c c.cast_nonneg) cells f (a + e + c) (σ + c) (c * (Fintype.card V * W)) (c * target) := by
  obtain ⟨c₀, formula⟩ := (eventually_cheap_sum_tiles G).exists
  filter_upwards [eventually_ge_atTop (3 * c₀ + Fintype.card G + 6)] with c hc
  intro Ω ι Branch V Check _ _ _ _ _ Λ act N B a σ j e W M R f cells target h stored branches vertices worst dimension
    tokens room
  have := Classical.decEq Branch
  have := Classical.decEq Check
  replace dimension : Fintype.card (Option (Check ⊕ Fin R.count × Counter)) ≤ 2 ^ e := by
    simpa [show Fintype.card Counter = 3 by decide] using dimension
  have small (l : M.Label) : ∀ k, |M.signed R.count l k| ≤ mag a := Sum.rec (h.check_le l) fun _ => h.counters_le l _ _
  have totals (d : V → M.Label) (k : _) : (∑ v, M.stat R.count (mag a) (d v)) k < mag (a + 3) :=
    ((sum_stat_le small (fun l => (h.degree_le l).trans worst) d k).trans
      (mul_le_mag (z := a + 2) vertices (add_le_mag (z := a + 1) le_rfl le_rfl))).trans_lt mag_lt_mag
  have allTotals := pow_le_mag (le_refl (mag (a + 3))) dimension le_rfl
  refine (ExpandsInto.of_summary h.expands (fun t => (t.1, ∑ v, M.stat R.count (mag a) (t.2 v).1))
    (range := univ ×ˢ Fintype.piFinset fun _ => range (mag (a + 3)))
    (fun t => mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun k => mem_range.2 (totals ..)⟩)
    ?counters ?formulas).mono le_rfl ?count fun _ _ => id
  case counters =>
    refine fun t t' same r hr => funext fun k => ?_
    simp only [Finset.sum_apply]
    exact sum_signed_eq small (congrArg Prod.snd same) (.inr (⟨r, hr⟩, k))
  case count =>
    simp only [card_product, card_univ, Fintype.card_piFinset, card_range, prod_const]
    exact mul_le_mag branches allTotals
  rintro ⟨b, x⟩ ⟨ω, ne⟩
  obtain ⟨i, levels, fit, tight⟩ := exists_two_pow_near Fintype.card_pos vertices
  have halving := pow_le_mag (z := σ) (add_le_mag (z := a + e + 5)
    (mul_le_mag (z := a + e + 4) (two_le_mag 0) allTotals) (mag_pos 0)) levels
  have edges := mul_le_mag (z := σ - 1) (le_mag_of_le (le_refl (Fintype.card G)))
    (add_le_mag (z := a + 4) (le_refl (mag (a + 3))) vertices)
  have length (l : M.Label) : M.length l < M.degree l := (mul_one _).ge.trans (h.strings_le l)
  have cheap := formula act B (T := M.tile b) (M.stat R.count (mag a)) none
    (fun v l => (h.cheap _ l).comp (Λ.view b v) (stored b v)) (fun _ _ l _ ne k => (M.short _ _ _ _ ne k).trans
    (length l).le) fit (totals fun v => (x v).1) halving (le_mag h.card_label) tokens (edges.trans_lt mag_lt_mag)
  refine ⟨(Counters.Bounded.sum _ fun v => h.counters_le _).mono (mul_le_mag vertices le_rfl),
    c * ∑ v, M.degree (x v).1,
    (cheap.mono (le_mag le_rfl) ?_).congr (sum_value_eq small (ite_ne_right_iff.1 ne).1),
    Nat.mul_le_mul_left c ((sum_le_sum fun v _ => h.degree_le _).trans (sum_const W).le), ?_⟩
  · have : Fintype.card V ≤ ∑ v, M.degree (x v).1 :=
      le_trans (by simp) (sum_le_sum fun v _ => Nat.one_le_of_lt (length (x v).1))
    rw [Finset.sum_apply]
    calc c₀ * (∑ v, M.degree (x v).1 + 2 ^ i) ≤ c₀ * (3 * ∑ v, M.degree (x v).1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ c * ∑ v, M.degree (x v).1 := (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (by omega))
  · rw [Rounds.scale_excess, Nat.cast_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.total_le ω _ ne) c.cast_nonneg

end Mosaic

end ThresholdCircuits
