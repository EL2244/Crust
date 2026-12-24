import ConcreteGap.Circuit.Family
import Shared.Complexity.Math.Log2

/-!
# Changing the number of columns

Within a range of sizes only the number of columns changes. Most costs are proportional to it, and the others grow no
faster. So a bound at the start of the range holds throughout.
-/

noncomputable section
namespace ConcreteGap
open Complexity Circuit Layout Finset

theorem Circuit.treeSum_le {forks : Finset (List F2)} {fork leaf fork' leaf' : List F2 → ℕ} {u v D : ℕ}
    (at_forks : ∀ y, y.length < D → v * fork y ≤ u * fork' y) (at_leaves : ∀ y, y.length ≤ D → v * leaf y ≤ u * leaf' y) :
    v * treeSum forks fork leaf D [] ≤ u * treeSum forks fork' leaf' D [] := by
  suffices ∀ d y, y.length + d = D → v * treeSum forks fork leaf d y ≤ u * treeSum forks fork' leaf' d y from this D [] (by simp)
  intro d
  induction d with
  | zero => exact fun y h => at_leaves y h.le
  | succ d ih =>
    intro y h
    have side (b) := ih (b :: y) (by simp; omega)
    simp only [treeSum]
    split
    · linarith [side 0, side 1, at_forks y (by omega)]
    · exact at_leaves y (by omega)

theorem Layout.hullSize_congr {L L' : Layout} (same : L.word = L'.word) : L.hullSize = L'.hullSize := by
  funext y j
  induction j with
  | zero => rfl
  | succ j ih => rw [hullSize_succ, hullSize_succ, ih, same]

theorem Layout.Wired.depth_le {L : Layout} (wired : L.Wired) {j : ℕ} (hj : j < L.K) : L.depth j ≤ L.depth 0 :=
  j.eq_zero_or_pos.elim (· ▸ le_rfl) (wired.2 j hj 0)

theorem Circuit.hashCost_eq (H : Hash) (d ℓ : ℕ) :
    hashCost H d ℓ = hashCost H 0 ℓ + d * karatsubaCost (H.F.degree / 2 ^ 9 + 1) 1 H.f 0 9 := by
  have affine (b n r k) : karatsubaCost b (d + n) (H.f * d) r k = karatsubaCost b n 0 r k + d * karatsubaCost b 1 H.f 0 k := by
    induction k <;> simp only [karatsubaCost, *] <;> ring
  simp only [hashCost, condenseCost, productsCost, affine, Nat.zero_add, Nat.mul_zero]; ring

theorem Circuit.monomials_mono {w w' : ℕ} (h : w ≤ w') (k : ℕ) : monomials w k ≤ monomials w' k := by
  cases k
  · simp [monomials]
  · simpa only [monomials_succ] using Nat.add_le_add_left (sum_le_sum_of_subset (range_mono h)) 1

namespace Parameters
variable (p : Parameters)

/-- The same parameters with `u` runs of columns, each as long as a bucket of the deepest class. -/
def withRuns (u : ℕ) : Parameters := { p with columns := u * 2 ^ p.depth 0 }

/-- The coins and gates that are proportional to the number of columns. -/
def gridCost : ℕ :=
  p.q + ∑ j ∈ range p.K, p.buckets j * (p.talkLength j + p.visitCost j) +
    ∑ y ∈ p.classes, p.columns / 2 ^ y.length * (p.a * (p.a + p.W + 3) + 2 + drawCost p.a p.W) +
    ∑ y ∈ p.forks, p.columns / 2 ^ (y.length + 1) * (2 * 2 ^ p.a) +
    p.positionsCost alice + p.positionsCost bob + 2 * (p.passCost + p.dealCost)

theorem size_eq : p.size = p.seedLength 0 + p.gridCost + 2 * ∑ j ∈ range p.K, (p.masksCost j + p.digestCost j) := by
  simp only [size, coinCount, preparationCost, stageCost, gridCost, mul_add, sum_add_distrib, ← mul_sum]; ring

/-- The number of windows, without rounding down. -/
def windowsBound (j : ℕ) : ℚ := p.buckets j / ((p.stage j).μ * 2 ^ (p.stage j).κ : ℕ) + 1

/-- A bound on the gates for the next seed that may be scaled up. -/
def digestBound (j : ℕ) : ℚ :=
  let H := (p.stage j).hash
  p.windowsBound j * compactCost 1 (p.stage j).μ (p.stage j).κ p.lam +
    (p.windowsBound j * 2 ^ (p.stage j).κ * p.lam / H.F.degree + 1) * karatsubaCost (H.F.degree / 2 ^ 9 + 1) 1 H.f 0 9 +
    (hashCost H 0 (p.seedLength (j + 1)) + p.samplerLength (j + 1) : ℕ)

/-- A bound on the gates for the masks that may be scaled up, as far as `N` buckets. -/
def masksBound (j N : ℕ) : ℕ :=
  let θ := (p.stage j).θ
  let groups := (p.talkLength j + (θ - 1) * (p.stage j).maskField.degree) / 14 + 1
  let digits := Nat.log 2 N + 1
  groups * 2 ^ 14 + p.talkLength j * (groups * monomials digits θ.log2 + θ.log2 * min (2 * p.buckets j + 2) (2 ^ digits))

variable {p} (wired : p.Wired) {u v w j : ℕ}

theorem runs_div (u : ℕ) {k : ℕ} (hk : k ≤ p.depth 0) : (p.withRuns u).columns / 2 ^ k = u * (2 ^ p.depth 0 / 2 ^ k) :=
  Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 hk)

include wired

theorem buckets_withRuns (hj : j < p.K) (u : ℕ) : (p.withRuns u).buckets j = u * (2 ^ p.depth 0 / 2 ^ p.depth j) :=
  runs_div u (wired.depth_le hj)

theorem gridCost_le : v * (p.withRuns u).gridCost ≤ u * (p.withRuns v).gridCost := by
  have term {k} (hk : k ≤ p.depth 0) (x) :
      v * ((p.withRuns u).columns / 2 ^ k * x) ≤ u * ((p.withRuns v).columns / 2 ^ k * x) := by
    rw [runs_div u hk, runs_div v hk]; linarith
  have whole (x) : v * ((p.withRuns u).columns * x) ≤ u * ((p.withRuns v).columns * x) := by simpa using term (Nat.zero_le _) x
  have add {x y x' y'} (h : v * x ≤ u * x') (h' : v * y ≤ u * y') : v * (x + y) ≤ u * (x' + y') := by linarith
  have sum {κ : Type} {s : Finset κ} {f g : κ → ℕ} (h : ∀ i ∈ s, v * f i ≤ u * g i) : v * ∑ i ∈ s, f i ≤ u * ∑ i ∈ s, g i := by
    simpa only [mul_sum] using sum_le_sum h
  have visit (j) : (p.withRuns u).visitCost j = (p.withRuns v).visitCost j := by
    simp only [visitCost, openingCost, hullSize_congr (L := (p.withRuns u).toLayout) (L' := (p.withRuns v).toLayout) rfl]; rfl
  have positions (X) : v * (p.withRuns u).positionsCost X ≤ u * (p.withRuns v).positionsCost X :=
    treeSum_le (fun _ h => term h _) fun _ h => term h _
  have pass : v * ((p.withRuns u).passCost + (p.withRuns u).dealCost) ≤ u * ((p.withRuns v).passCost + (p.withRuns v).dealCost) :=
    add (whole _) (treeSum_le (fun _ h => term h _) fun _ _ => le_rfl)
  refine add (add (add (add (add (add ?_ (sum fun j hj => ?_)) (sum fun y hy => term ?_ _)) (sum fun y hy => term ?_ _))
    (positions _)) (positions _)) (by linarith)
  · simp only [q, mul_assoc]; exact whole _
  · rw [visit]; exact term (wired.depth_le (mem_range.1 hj)) _
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact wired.depth_le (mem_range.1 hj)
  · obtain ⟨j, hj, hy⟩ := mem_biUnion.1 hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    refine le_trans (b := (p.withRuns u).depth j) ?_ (wired.depth_le (mem_range.1 hj))
    rw [mem_range] at hn; rw [List.length_drop, ← Layout.depth]; omega

variable (hj : j < p.K)
include hj

theorem buckets_mono (h : u ≤ w) : (p.withRuns u).buckets j ≤ (p.withRuns w).buckets j := by
  simp only [buckets_withRuns wired hj]; gcongr

theorem windows_mono (h : u ≤ w) : (p.withRuns u).windows j ≤ (p.withRuns w).windows j :=
  Nat.succ_le_succ (Nat.div_le_div_right (buckets_mono wired hj h))

/-! The number of runs grows from `v` to `u`, by the factor `r`. -/

variable {r : ℚ} (factor : (u : ℚ) = r * v) (grows : 1 ≤ r)
include factor

theorem buckets_scale : ((p.withRuns u).buckets j : ℚ) = r * (p.withRuns v).buckets j := by
  simp only [buckets_withRuns wired hj, Nat.cast_mul, factor, mul_assoc]

include grows

theorem windows_scale : ((p.withRuns u).windows j : ℚ) ≤ r * (p.withRuns v).windowsBound j := by
  rw [windows, windowsBound, mul_add, Nat.cast_succ, ← mul_div_assoc, ← buckets_scale wired hj factor, mul_one]
  exact add_le_add Nat.cast_div_le grows

theorem digestCost_scale : ((p.withRuns u).digestCost j : ℚ) ≤ r * (p.withRuns v).digestBound j := by
  have windows := windows_scale wired hj factor grows
  have array : ((p.withRuns u).arrayLength j : ℚ) ≤
      r * ((p.withRuns v).windowsBound j * 2 ^ (p.stage j).κ * p.lam / (p.stage j).hash.F.degree + 1) := by
    change (((p.withRuns u).windows j * 2 ^ (p.stage j).κ * p.lam / (p.stage j).hash.F.degree + 1 : ℕ) : ℚ) ≤ _
    rw [Nat.cast_succ, mul_add, mul_one, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    exact add_le_add (Nat.cast_div_le.trans (by push_cast; gcongr)) grows
  have split : (p.withRuns u).digestCost j = (p.withRuns u).windows j * compactCost 1 (p.stage j).μ (p.stage j).κ p.lam +
      (p.withRuns u).arrayLength j * karatsubaCost ((p.stage j).hash.F.degree / 2 ^ 9 + 1) 1 (p.stage j).hash.f 0 9 +
      (hashCost (p.stage j).hash 0 ((p.withRuns u).seedLength (j + 1)) + (p.withRuns u).samplerLength (j + 1)) := by
    rw [digestCost, hashCost_eq, compactCost, compactCost, show (p.withRuns u).stage = p.stage from rfl,
      show (p.withRuns u).lam = p.lam from rfl]
    ring
  rw [split, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, digestBound, mul_add r, mul_add r,
    ← mul_assoc r, ← mul_assoc r]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right windows (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right array (Nat.cast_nonneg _))) (le_mul_of_one_le_left (Nat.cast_nonneg _) grows)

theorem masksCost_scale (many : (p.stage j).θ ≠ 2) (h : u ≤ w) :
    ((p.withRuns u).masksCost j : ℚ) ≤ r * (p.withRuns v).masksBound j ((p.withRuns w).buckets j) := by
  rw [masksBound, ← Nat.log2_eq_log_two]
  suffices ∀ {N N₀ N₁ : ℕ}, (N : ℚ) = r * N₀ → N ≤ N₁ → ∀ c ℓ g k : ℕ,
      ((c + ℓ * (g * monomials (N.log2 + 1) k + k * 2 ^ (N.log2 + 1)) : ℕ) : ℚ) ≤
        r * (c + ℓ * (g * monomials (N₁.log2 + 1) k + k * min (2 * N₀ + 2) (2 ^ (N₁.log2 + 1))) : ℕ) from
    (congrArg Nat.cast (ite_eq_right many)).trans_le (this (buckets_scale wired hj factor) (buckets_mono wired hj h) ..)
  intro N N₀ N₁ scale le c ℓ g k
  have up {x y : ℕ} (h : x ≤ y) : (x : ℚ) ≤ r * y := (Nat.cast_le.2 h).trans (le_mul_of_one_le_left y.cast_nonneg grows)
  have digits := Nat.succ_le_succ (log2_mono le)
  have table : ((2 ^ (N.log2 + 1) : ℕ) : ℚ) ≤ r * (min (2 * N₀ + 2) (2 ^ (N₁.log2 + 1)) : ℕ) := by
    rcases min_choice (2 * N₀ + 2) (2 ^ (N₁.log2 + 1)) with h | h <;> rw [h]
    · exact (Nat.cast_le.2 (two_pow_log2_succ_le N)).trans (by push_cast; linarith)
    · exact up (Nat.pow_le_pow_right two_pos digits)
  simp only [Nat.cast_add c, Nat.cast_mul, Nat.cast_add (g * _)]
  linarith [up (le_refl c), mul_le_mul_of_nonneg_left table (by positivity : (0 : ℚ) ≤ ℓ * k),
    mul_le_mul_of_nonneg_left (up (monomials_mono digits k)) (by positivity : (0 : ℚ) ≤ ℓ * g)]

end Parameters
end ConcreteGap
