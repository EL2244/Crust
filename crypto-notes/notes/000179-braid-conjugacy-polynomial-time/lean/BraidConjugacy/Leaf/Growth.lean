import BraidConjugacy.Leaf.Core
import BraidConjugacy.Counting.FewReturns

/-!
# Iterates grow, and small loops stay away from the leaves

Each iteration adds a closest return, and small loops have only polynomially many. So an iterate with a large exponent
is not small, and no small loop is very close to an attracting leaf. These two facts do the work of the paper's lower
bound on the stretch factor (Fact 8.7) and of its inequality (17.1).

We make no attempt to keep the polynomials small. Each estimate simply moves a few steps up a fixed scale of them.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

variable {n H i j : ℕ} {a r s u v x z : F} {g h : Braid} {k t : ℤ}

/-! ## The scale of polynomials -/

theorem exists_scale : ∃ scale : ℕ → ℕ → ℕ, ∀ H, scale H 0 = H ∧ ∀ i, scale H (i + 1) =
    (2 * scale H i + 2) ^ card_returns_le.choose + 20 * (scale H i * scale H i + scale H i + 1) :=
  ⟨fun H i => (fun S => (2 * S + 2) ^ card_returns_le.choose + 20 * (S * S + S + 1))^[i] H,
    fun _ => ⟨rfl, fun _ => Function.iterate_succ_apply' ..⟩⟩

/-- Polynomials in `H`, each of which bounds the square of the one before, and the number of returns of loops of that
size. They are chosen from an existence statement so that the kernel never tries to multiply them out. -/
@[irreducible] def scale : ℕ → ℕ → ℕ := exists_scale.choose

@[simp] theorem scale_zero : scale H 0 = H := by
  unfold scale
  exact (exists_scale.choose_spec H).1

theorem scale_succ : scale H (i + 1) =
    (2 * scale H i + 2) ^ card_returns_le.choose + 20 * (scale H i * scale H i + scale H i + 1) := by
  unfold scale
  exact (exists_scale.choose_spec H).2 i

theorem polyTime_scale (i : ℕ) : PolyTime fun H => scale H i := by
  induction i with
  | zero => simp only [scale_zero]; polytime
  | succ i ih =>
    simp only [scale_succ]
    generalize card_returns_le.choose = e
    have step : PolyTime fun S : ℕ => (2 * S + 2) ^ e + 20 * (S * S + S + 1) := by polytime
    exact (step.call ih.ptime).polyTime

theorem mul_le_scale {p q : ℕ} (hp : p ≤ scale H i) (hq : q ≤ scale H i) :
    20 * (p * q + scale H i + 1) ≤ scale H (i + 1) := by
  have := Nat.mul_le_mul hp hq
  rw [scale_succ]
  omega

theorem scale_lt (H i j : ℕ) (h : i < j := by omega) : 20 * (scale H i + 1) ≤ scale H j := by
  induction h with
  | refl => rw [Nat.succ_eq_add_one, scale_succ]; omega
  | step _ ih => rw [Nat.succ_eq_add_one, scale_succ]; omega

theorem scale_mono (h : i ≤ j) : scale H i ≤ scale H j :=
  h.eq_or_lt.elim (· ▸ le_rfl) fun h => by have := scale_lt H i j; omega

theorem le_scale (H i : ℕ) : H ≤ scale H i := by simpa using scale_mono (H := H) (Nat.zero_le i)

theorem Small.raise (hx : Small (scale H i) x) (j : ℕ) (h : i ≤ j := by omega) : Small (scale H j) x :=
  hx.mono (scale_mono h)

theorem Short.small_zpow (hg : Short H g) (hx : Small (scale H i) x) (hk : k.natAbs ≤ 6 * scale H i) :
    Small (scale H (i + 1)) (g ^ k • x) := by
  refine ((hg.zpow k).small hx).mono ?_
  have := mul_le_scale le_rfl (le_scale H i)
  have := Nat.mul_assoc .. ▸ Nat.mul_le_mul_right H hk
  omega

/-! ## Growth and depth -/

/-- The braid `g` stretches, and `H` bounds its length and all that depends on the number of pegs. -/
structure Modest (n H : ℕ) (g : Braid) : Prop extends Stretches n g where
  short : Short H g
  short_turn : Short H (turn n)
  pegs_le : n + iterations n ≤ H

theorem Modest.inv (hg : Modest n H g) : Modest n H g⁻¹ := ⟨hg.toStretches.inv, hg.short.inv, hg.short_turn, hg.pegs_le⟩

theorem Modest.mono {H' : ℕ} (hg : Modest n H g) (le : H ≤ H') : Modest n H' g :=
  ⟨hg.toStretches, hg.short.mono le, hg.short_turn.mono le, hg.pegs_le.trans le⟩

theorem Modest.le_scale (hg : Modest n H g) (i : ℕ) : n + iterations n ≤ scale H i ∧ 2 ≤ iterations n :=
  ⟨hg.pegs_le.trans (BraidConjugacy.le_scale H i), Nat.le_add_left ..⟩

theorem Modest.small_crossing (hg : Modest n H g) (hu : IsLoop n u) (hr : Small (scale H i) r)
    (hs : Small (scale H i) s) (h : u ∈ crossings r s) : Small (scale H (i + 1)) u :=
  (hu.small_of_crossing hr hs h).mono (by have := hg.le_scale i; have := scale_lt H i (i + 1); omega)

theorem Modest.ncard_returns_le (hg : Modest n H g) (lr : IsLoop n r) (ls : IsLoop n s) (hr : Small (scale H i) r)
    (hs : Small (scale H i) s) : (returns r s).ncard ≤ scale H (i + 1) := by
  rw [Set.ncard_eq_toFinset_card _ (finite_returns r s), scale_succ]
  exact (card_returns_le.choose_spec n _ r s lr ls hr hs _ (by simp)).trans
    ((Nat.pow_le_pow_left (by have := hg.le_scale i; omega) _).trans (Nat.le_add_right ..))

theorem Modest.small_of_onAxis (hg : Modest n H g) (ha : Essential n a) (small : Small (scale H i) a)
    (hu : OnAxis g a (iterations n - 1) 0 u) : Small (scale H (i + 2)) u :=
  hg.small_crossing (hg.essential_of_onAxis ha hu).toIsLoop
    (hg.short.small_zpow small (by have := hg.le_scale i; omega)) (small.raise (i + 1))
    (hu.mem_returns (zpow_smul_mem_basin _) le_rfl).1

/-- **Growth.** Two small iterates of a loop are only polynomially many iterations apart. -/
theorem Modest.growth (hg : Modest n H g) (hu : Essential n u) (small : Small (scale H i) u)
    (small' : Small (scale H i) (g ^ k • u)) : k.natAbs ≤ scale H (i + 2) := by
  have rising {g : Braid} {u : F} (k : ℤ) (hg : Modest n H g) (hu : Essential n u) (up : u < g • u)
      (small : Small (scale H i) u) (small' : Small (scale H i) (g ^ k • u)) : k ≤ scale H (i + 2) := by
    -- Nearly `k` iterates of a loop on the axis are returns of `g ^ k • u` to `u`.
    obtain ⟨v, hv⟩ := hg.exists_onAxis hu up
    have few := hg.ncard_returns_le (hu.smul (zpow_mem hg.mem k)).toIsLoop hu.toIsLoop small' small
    have many := Set.ncard_le_ncard_of_injOn (s := Finset.range (k - iterations n).toNat) (fun t : ℕ => g ^ (t : ℤ) • v)
      (fun t ht => (hv.later up t).mem_returns (zpow_smul_mem_basin k)
        (iterate_le up (by have := Finset.mem_range.1 ht; omega)))
      (fun _ _ _ _ e => Nat.cast_injective (injective_iterates (hg.moved (hg.essential_of_onAxis hu hv)) e))
      (finite_returns _ _)
    rw [Set.ncard_coe_finset, Finset.card_range] at many
    have := hg.le_scale (i + 1)
    have := scale_lt H (i + 1) (i + 2)
    omega
  have either {g : Braid} (k : ℤ) (hg : Modest n H g) (up : u < g • u) (small' : Small (scale H i) (g ^ k • u)) :
      k.natAbs ≤ scale H (i + 2) := by
    have := rising k hg hu up small small'
    have := rising (-k) hg (hu.smul (zpow_mem hg.mem k)) (lt_smul_of_mem_basin up (zpow_smul_mem_basin k)) small'
      (by simpa)
    omega
  rcases lt_or_gt_of_ne (hg.moved hu) with down | up
  · simpa using either (-k) hg.inv (lt_inv_smul down) (by simpa)
  · exact either k hg up small'

/-- The same holds up to turns. -/
theorem Modest.growth_turns (hg : Modest n H g) (hu : Essential n u) (small : Small H u)
    (small' : Small H (g ^ k • turn n ^ t • u)) : k.natAbs ≤ scale H 3 := by
  have et := hu.smul (zpow_mem (turn_mem n) t)
  have ek := et.smul (zpow_mem hg.mem k)
  -- The iterations make less than one turn, so `t` is small.
  have upper : t < 2 * H + 1 + 1 := (strictMono_iterates hu.lt_turn).lt_iff_lt.1 <| by
    simpa only [zpow_neg, inv_smul_smul, smul_zpow_smul] using
      (hg.lt_turn ek (-k)).trans ((act_lt_act _).2 (lt_turns_of_small ek hu small' small))
  have lower : 0 < 2 * H + 1 + (t + 1) := (strictMono_iterates hu.lt_turn).lt_iff_lt.1 <| by
    simpa only [smul_zpow_smul, zpow_smul_zpow, zpow_zero, one_smul] using
      (lt_turns_of_small hu ek small small').trans ((act_lt_act _).2 (hg.lt_turn et k))
  have := hg.short_turn.small_zpow (i := 0) (k := -t) (small'.mono (BraidConjugacy.le_scale H 0))
    (by have := hg.le_scale 0; have := BraidConjugacy.le_scale H 0; omega)
  rw [turns_smul_comm (zpow_mem hg.mem k), zpow_neg, inv_smul_smul] at this
  exact hg.growth hu (small.mono (BraidConjugacy.le_scale H 1)) this

/-- **Depth.** A small loop in the basin of a small loop is only polynomially many iterations away from it. Otherwise a
distant part of the axis would consist of crossings of the two loops, and so be small. -/
theorem Modest.depth (hg : Modest n H g) (ha : Essential n a) (up : a < g • a) (small : Small (scale H i) a)
    (small' : Small (scale H i) x) (hx : x ∈ basin g a) (ht : scale H (i + 5) ≤ t) :
    g ^ (-t) • a < x ∧ x < g ^ t • a := by
  obtain ⟨u, hu⟩ := hg.exists_onAxis ha up
  have eu := hg.essential_of_onAxis ha hu
  have near {k : ℤ} {r s : F} (hr : Small (scale H i) r) (hs : Small (scale H i) s) (h : g ^ k • u ∈ crossings r s) :
      k.natAbs ≤ scale H (i + 4) := hg.growth eu (hg.small_of_onAxis ha small hu)
    ((hg.small_crossing (eu.smul (zpow_mem hg.mem k)).toIsLoop hr hs h).raise (i + 2))
  have := hg.le_scale (i + 4)
  have := scale_lt H (i + 4) (i + 5)
  constructor <;> refine not_le.1 fun le => ?_
  · have := near small small' ((hu.zpow_smul (-t)).mem a mem_basin_self x hx
      ((iterate_le up (j := 0) (by omega)).trans_eq (by simp)) (by rwa [add_zero]))
    omega
  · have := near small' small ((hu.zpow_smul (t - iterations n)).mem x hx a mem_basin_self
      ((iterate_le up (by omega)).trans le) (le_trans (by simp) (iterate_le up (i := 0) (by omega))))
    omega

/-! ## Approaching a leaf from either side -/

/-- The iterates of `a` go up to the leaf that those of `z` approach from one side or the other. -/
structure SameLeaf (n : ℕ) (g : Braid) (a z : F) : Prop where
  essential : Essential n a
  essential' : Essential n z
  up : a < g • a
  side : z ∈ basin g a ∨ Adjacent g a z

theorem SameLeaf.of_mem_basin (h : SameLeaf n g a z) (hx : Essential n x) (mem : x ∈ basin g a) : SameLeaf n g x z :=
  ⟨hx, h.essential', lt_smul_of_mem_basin h.up mem,
    h.side.imp (mem_basin_trans (mem_basin_symm mem)) (·.of_mem_basin mem mem_basin_self)⟩

/-- There is a small loop below the leaf. If `z` is above it, we find one by walking almost all the way around. -/
theorem Modest.exists_sameLeaf (hg : Modest n H g) (hz : Essential n z) (small : Small H z) :
    ∃ a, SameLeaf n g a z ∧ Small (scale H 3) a ∧ ∀ t : ℤ, 0 ≤ t → a ≤ g ^ t • z := by
  rcases lt_or_gt_of_ne (hg.moved hz) with down | up
  swap
  · exact ⟨z, ⟨hz, hz, up, .inl mem_basin_self⟩, small.mono (BraidConjugacy.le_scale H 3),
      fun t ht => by simpa using iterate_le up ht⟩
  obtain ⟨w, walk, rfl, covers⟩ := hg.exists_walk hz
  obtain ⟨_ | k, hk, mem⟩ := covers _ hz.lt_turn.le le_rfl
  · exact absurd (Above.lt (hg.lt_turn hz) mem) (lt_irrefl _)
  have falls := smul_lt_of_mem_basin (by rwa [← turn_smul_comm hg.mem, act_lt_act]) (mem_basin_symm mem)
  have step := (walk.steps k hk).resolve_right fun s => s.adjacent.smul_lt.not_gt (lt_inv_smul falls)
  have adjacent := (step.adjacent.of_mem_basin mem_basin_self mem).act ((commute_turn hg.mem).zpow_left (-1))
  rw [zpow_smul_smul, neg_add_cancel, zpow_zero, one_smul] at adjacent
  refine ⟨_, ⟨(walk.essential k (by omega)).smul (zpow_mem (turn_mem n) _), hz, ?_, .inr adjacent⟩,
    hg.short_turn.small_zpow ((walk.small hg.short small k (by omega)).mono ?_) (by have := hg.le_scale 2; omega),
    fun t _ => ((adjacent.above.zpow_smul t).lt mem_basin_self).le⟩
  · rw [← turns_smul_comm hg.mem, act_lt_act]
    exact step.up
  -- It remains to bound the size of that loop.
  have h₀ := hg.le_scale 0
  have h₁ := hg.le_scale 1
  have growth : stepGrowth n H ≤ scale H 1 :=
    le_trans (by unfold stepGrowth; omega) (mul_le_scale (p := iterations n) (by omega) (BraidConjugacy.le_scale H 0))
  exact le_trans (by have := BraidConjugacy.le_scale H 1; omega) (mul_le_scale (p := k) (by omega) growth)

/-- The late iterates of `z` lie below every small loop that is above the leaf. -/
theorem Modest.iterate_lt (hg : Modest n H g) (same : SameLeaf n g a z) (small : Small (scale H i) z)
    (small' : Small (scale H i) x) (above : Above g a x) (ht : scale H (i + 5) ≤ t) : g ^ t • z < x := by
  rcases same.side with mem | adjacent
  · exact above.lt (zpow_smul_mem mem t)
  rcases lt_or_ge z x with lt | le
  · exact lt_of_le_of_lt (by simpa using iterate_ge adjacent.smul_lt.le (show 0 ≤ t by omega)) lt
  · simpa using (hg.inv.depth same.essential' (lt_inv_smul adjacent.smul_lt) small small'
      (basin_inv (g := g) (a := z) ▸ adjacent.mem_basin above le) ht).1

/-- The late iterates of `z` make the returns on the axis, from whichever side they approach the leaf. -/
theorem Modest.mem_returns_iterate (hg : Modest n H g) (same : SameLeaf n g a z) (small : Small (scale H i) a)
    (small' : Small (scale H i) z) (hv : OnAxis g a (iterations n - 1) 0 v) (hk : k = 0 ∨ k = -1)
    (ht : scale H (i + 8) ≤ t) : v ∈ returns (g ^ t • z) (g ^ k • a) := by
  have crosses {r : F} (hr : r ∈ basin g a) late :=
    hv.mem r hr _ (zpow_smul_mem_basin k) late (iterate_le same.up (by omega))
  rcases same.side with mem | adjacent
  · have := (hg.depth (t := t - iterations n) same.essential same.up small small' mem
      (by have := hg.le_scale (i + 5); have := scale_lt H (i + 5) (i + 8); omega)).1
    rw [← act_lt_act (g ^ t), zpow_smul_zpow] at this
    exact ⟨crosses (zpow_smul_mem mem t) ((iterate_le same.up (by omega)).trans this.le), hv.simple⟩
  -- The far end of the chord of `v` is small and above the leaf, so the iterates of `z` soon come down past it.
  have sv := hg.small_of_onAxis same.essential small hv
  have sva : Small (scale H (i + 3)) (v * g ^ k • a) :=
    (sv.mul ((hg.short.small_zpow small (by have := hg.le_scale i; omega)).raise (i + 2))
      (sv.abs_wind_le (between_right 1 v))).mono (by have := scale_lt H (i + 2) (i + 3); omega)
  have tail (k : ℤ) := mem_crossings.1 (crosses (zpow_smul_mem_basin _) (iterate_le same.up (le_max_right k _)))
  have le (k : ℤ) := iterate_le same.up (le_max_left k (iterations n - 1))
  refine ⟨mem_crossings.2 ((tail 0).imp (fun h => ?_) fun h => ?_), hv.simple⟩ <;>
    refine ⟨h.1, h.2.1.trans (adjacent.above.zpow_smul t _), ?_⟩
  · exact hg.iterate_lt same (small'.raise (i + 3)) sva (fun k => (le k).trans_lt
      ((tail k).resolve_right fun h' => (h.2.1.trans h.2.2).not_gt (h'.2.1.trans h'.2.2)).2.2) ht
  · exact hg.iterate_lt same (small'.raise (i + 3)) (sv.raise (i + 3)) (fun k => (le k).trans_lt
      ((tail k).resolve_left fun h' => (h.2.1.trans h.2.2).not_gt (h'.2.1.trans h'.2.2)).2.2) ht

end BraidConjugacy
