import SuperlinearShares.Plane.Grid

/-!
# The forbidden graph access structure of the grid

Remark 12.6. The scheme has two independent parts over a prime field: one lets a point and a line learn the secret
exactly if they are incident, and the other is Shamir's scheme with threshold three.
-/

noncomputable section

namespace SuperlinearShares

open Finset AccessStructure

variable {F : Type} [Field F] {Δ n : ℕ} {s t : F}

/-! ## Pairs -/

/-- Between them, the point `(x, y)` and the line `(a, b)` know `s + (y - a x - b) ρ₃`. -/
def pairShare (s : F) (ρ : F × F × F) : GridPoint Δ ⊕ GridLine Δ → F × F
  | .inl p => (s + p.1.val * ρ.1 + ρ.2.1 + p.2.val * ρ.2.2, 0)
  | .inr ℓ => (ρ.1 + ℓ.1.val * ρ.2.2, ρ.2.1 + ℓ.2.val * ρ.2.2)

theorem pairShare_determines {ρ ρ' : F × F × F} {e} (edge : e ∈ incidences Δ)
    (point : pairShare s ρ (.inl e.1) = pairShare t ρ' (.inl e.1))
    (line : pairShare s ρ (.inr e.2) = pairShare t ρ' (.inr e.2)) : s = t := by
  simp only [pairShare, Prod.mk.injEq, (mem_filter.1 edge).2, Nat.cast_add, Nat.cast_mul] at point line
  linear_combination point.1 - e.1.1.val * line.1 - line.2

theorem pairShare_hides (s t : F) {A : Finset (GridPoint Δ ⊕ GridLine Δ)} (small : #A ≤ 2)
    (off : ∀ p ℓ, .inl p ∈ A → .inr ℓ ∈ A → (p.2.val : F) ≠ ℓ.1.val * p.1.val + ℓ.2.val) :
    ∃ shift, ∀ ρ, ∀ v ∈ A, pairShare s (ρ + shift) v = pairShare t ρ v := by
  by_cases points : ∃ p, .inl p ∈ A
  swap
  · exact ⟨0, fun ρ => by rintro (p | ℓ) h; exacts [absurd ⟨p, h⟩ points, by simp [pairShare]]⟩
  by_cases lines : ∃ ℓ, .inr ℓ ∈ A
  swap
  · exact ⟨(0, t - s, 0), fun ρ => by rintro (p | ℓ) h; exacts [by simp [pairShare]; ring, absurd ⟨ℓ, h⟩ lines]⟩
  obtain ⟨p, hp⟩ := points
  obtain ⟨ℓ, hℓ⟩ := lines
  obtain ⟨c, hc⟩ : ∃ c : F, c * (p.2.val - (ℓ.1.val * p.1.val + ℓ.2.val)) = t - s :=
    ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 (off p ℓ hp hℓ))⟩
  obtain rfl : {.inl p, .inr ℓ} = A :=
    eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.2 hℓ)) (by simpa using small)
  refine ⟨(-ℓ.1.val * c, -ℓ.2.val * c, c), fun ρ => ?_⟩
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, pairShare, Prod.fst_add, Prod.snd_add,
    Prod.mk.injEq, and_true]
  exact ⟨by linear_combination hc, by ring, by ring⟩

/-! ## Triples -/

/-- The value at `x` of a quadratic polynomial whose constant term is the secret. -/
def shamirShare (s : F) (c : F × F) (x : F) : F := s + c.1 * x + c.2 * x ^ 2

theorem shamirShare_determines {c c' : F × F} {x y z : F} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : shamirShare s c x = shamirShare t c' x) (hy : shamirShare s c y = shamirShare t c' y)
    (hz : shamirShare s c z = shamirShare t c' z) : s = t := by
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 xy) (sub_ne_zero.2 xz)) (sub_ne_zero.2 yz)) ?_
  unfold shamirShare at hx hy hz
  linear_combination y * z * (y - z) * hx - x * z * (x - z) * hy + x * y * (x - y) * hz

theorem shamirShare_hides (s t : F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ shift, ∀ c, shamirShare s (c + shift) x = shamirShare t c x ∧
      shamirShare s (c + shift) y = shamirShare t c y := by
  obtain ⟨k, hk⟩ : ∃ k, k * (x * y) = t - s := ⟨_, div_mul_cancel₀ _ (mul_ne_zero hx hy)⟩
  refine ⟨(k * (x + y), -k), fun c => ?_⟩
  simp only [shamirShare, Prod.fst_add, Prod.snd_add]
  constructor <;> linear_combination hk

/-! ## The two parts together -/

theorem exists_forbiddenGraph_scheme [Fintype F] (hn : 2 ≤ n) (large : ∀ i ≤ n, ∀ j ≤ n, (i : F) = j → i = j) :
    ∃ σ : Scheme (Fin n) Bool, σ.Realizes (forbiddenGraph (gridGraph n)) 0 0 ∧
      ∀ v, σ.shareSize v ≤ 3 * log₂ (Fintype.card F) := by
  let point (v : Fin n) : F := (v.val + 1 : ℕ)
  have distinct {v w} (ne : v ≠ w) : point v ≠ point w := fun h =>
    ne (Fin.ext (Nat.succ_injective (large _ v.isLt _ w.isLt h)))
  have nonzero (v) : point v ≠ 0 := fun h =>
    Nat.succ_ne_zero _ (large _ v.isLt 0 n.zero_le (h.trans Nat.cast_zero.symm))
  let share (s : Bool) (r : (F × F × F) × F × F) (v : Fin n) : (F × F) × F :=
    (Function.extend (vertex n) (pairShare (bit s) r.1) 0 v, shamirShare (bit s) r.2 (point v))
  refine ⟨_, (perfect_iff_no_errors _ _ _).2 ⟨Scheme.ofDealer_uniform _, perfect_of_pads share ?_ ?_⟩, fun v => ?_⟩
  · rintro A (⟨_, hv, _, hw, -, v, w, ⟨-, edge⟩, rfl, rfl⟩ | three) s t r r' same <;> apply bit_injective (F := F)
    · have pair {v} (hv : vertex n v ∈ A) : pairShare (bit s) r.1 v = pairShare (bit t) r'.1 v := by
        simpa only [share, (vertex n).injective.extend_apply] using congrArg Prod.fst (same _ hv)
      rcases edge with ⟨e, edge, rfl, rfl⟩ | ⟨e, edge, rfl, rfl⟩
      exacts [pairShare_determines edge (pair hv) (pair hw), pairShare_determines edge (pair hw) (pair hv)]
    · obtain ⟨u, hu, v, hv, w, hw, uv, uw, vw⟩ := two_lt_card.1 three
      exact shamirShare_determines (distinct uv) (distinct uw) (distinct vw) (congrArg Prod.snd (same u hu))
        (congrArg Prod.snd (same v hv)) (congrArg Prod.snd (same w hw))
  · intro A hA s t
    have small : #A ≤ 2 := not_lt.1 fun h => hA (.inr h)
    obtain ⟨shift, hidden⟩ := pairShare_hides (F := F) (bit s) (bit t) (A := {v | vertex n v ∈ A})
      ((card_le_card_of_injOn (vertex n) (fun v hv => by simpa using hv) (vertex n).injective.injOn).trans small)
      fun p ℓ hp hℓ on => by
        -- The field is so large that a point that is off a line stays off it.
        have height : 2 * (gridWidth n * gridWidth n) ≤ n := by
          linarith [le_gridWidth_iff.1 (le_refl (gridWidth n)), Nat.pow_le_pow_right p.1.pos (Nat.le_succ 2),
            Nat.zero_le (gridWidth n ^ 3)]
        have edge := large p.2 (p.2.isLt.le.trans height) (ℓ.1 * p.1 + ℓ.2)
          (by linarith [Nat.mul_le_mul ℓ.1.isLt.le p.1.isLt.le, ℓ.2.isLt]) (by push_cast; exact on)
        exact hA (.inl ⟨_, (mem_filter.1 hp).2, _, (mem_filter.1 hℓ).2, SimpleGraph.map_adj_apply.2
          ⟨Sum.inl_ne_inr, .inl ⟨(p, ℓ), mem_filter.2 ⟨mem_univ _, edge⟩, rfl, rfl⟩⟩⟩)
    obtain ⟨B, sub, two⟩ := exists_superset_card_eq small (by simpa using hn)
    obtain ⟨v, w, -, rfl⟩ := card_eq_two.1 two
    obtain ⟨shift', hidden'⟩ := shamirShare_hides (bit s) (bit t) (nonzero v) (nonzero w)
    refine ⟨(shift, shift'), fun r u hu => Prod.ext ?_ ?_⟩
    · by_cases inGrid : ∃ u', vertex n u' = u
      · obtain ⟨u, rfl⟩ := inGrid
        simp only [share, (vertex n).injective.extend_apply]
        exact hidden r.1 u (mem_filter.2 ⟨mem_univ _, hu⟩)
      · simp only [share, Function.extend_apply' _ _ _ inGrid]
    · obtain rfl | rfl : u = v ∨ u = w := by simpa using sub hu
      exacts [(hidden' r.2).1, (hidden' r.2).2]
  · refine (dealers_keep_sizes _ _ _ _ v univ fun _ _ _ => mem_univ _).trans_eq ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, ← pow_three', Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat]

/-- **Remark 12.6.** -/
theorem forbidden_graphs_are_cheap : ForbiddenGraphsAreCheap := by
  refine ⟨gridGraph, isHardFamily_gridGraph, fun n hn => ?_⟩
  obtain ⟨q, prime, above, below⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have := Fact.mk prime
  obtain ⟨σ, realizes, short⟩ := exists_forbiddenGraph_scheme (F := ZMod q) (n := n) (by omega) fun i hi j hj same =>
    CharP.natCast_injOn_Iio (ZMod q) q (hi.trans_lt above) (hj.trans_lt above) same
  refine ⟨σ, realizes, fun v => (short v).trans ?_⟩
  rw [ZMod.card]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 prime.pos) (by exact_mod_cast below)) (by norm_num)

end SuperlinearShares
