import ConcreteGap.Cut.Defs
import Shared.Probability.Concentration.SubGaussian

/-!
# The color of a vertex

The random cut gives four colors at each vertex, and the vertex takes a vote among them. A half-edge that differs from the
result is a *misfit*. An edge can join vertices of different colors only if one of its halves is a misfit.

The edges of a circuit come into use one after another, and at every moment we want at most `c/3` misfits, on average, for
each half-edge in use. If one half-edge comes before the others, it must have two votes.
-/

namespace ConcreteGap
open Finset

/-- A color as `±1`. -/
def colorSign (b : Bool) : ℝ := if b then 1 else -1

theorem colorSign_not (b : Bool) : colorSign (!b) = -colorSign b := by cases b <;> simp [colorSign]

theorem abs_colorSign (b : Bool) : |colorSign b| = 1 := by cases b <;> simp [colorSign]

/-- The majority of the three half-edges. If a half-edge is named, it has a second vote, and the vertex has one too. -/
def vote (first : Option (Fin 3)) (x : FourColors) : Bool :=
  match first with
  | none => 2 ≤ (x.2 0).toNat + (x.2 1).toNat + (x.2 2).toNat
  | some i => 3 ≤ (x.2 0).toNat + (x.2 1).toNat + (x.2 2).toNat + (x.2 i).toNat + x.1.toNat

/-- The number of half-edges in `s` that lose the vote. -/
def misfits (first : Option (Fin 3)) (s : Finset (Fin 3)) (x : FourColors) : ℕ := #{i ∈ s | x.2 i ≠ vote first x}

/-- The vote suits the set `s` of half-edges in use: the named half-edge comes first, or none comes alone. -/
def Leads (first : Option (Fin 3)) (s : Finset (Fin 3)) : Prop :=
  (first = none → #s ≠ 1) ∧ ∀ i, first = some i → s.Nonempty → i ∈ s

theorem vote_not : ∀ first (x : FourColors), vote first (!x.1, fun i => !x.2 i) = !vote first x := by decide +kernel

theorem misfits_not (first s) (x : FourColors) : misfits first s (!x.1, fun i => !x.2 i) = misfits first s x := by
  simp [misfits, vote_not]

theorem vote_mono {first} {x y : FourColors} (h : x ≤ y) (hx : vote first x = true) : vote first y = true := by
  have vertex := Bool.toNat_le_toNat h.1
  have edge (i) := Bool.toNat_le_toNat (h.2 i)
  have := edge 0; have := edge 1; have := edge 2
  rcases first with _ | i <;> simp only [vote, decide_eq_true_eq] at hx ⊢
  · omega
  · have := edge i
    omega

theorem misfits_le (first s x) : misfits first s x ≤ min #s (if first = none then 1 else 2) := by
  have all : ∀ first x, misfits first univ x ≤ if first = none then 1 else 2 := by decide +kernel
  exact le_min (card_filter_le _ _) ((card_le_card (filter_subset_filter _ (subset_univ s))).trans (all first x))

/-- `f` is a difference of two increasing functions, and `w` is the sum of the squared lengths of their ranges. -/
def IsMonotoneDifference (f : FourColors → ℝ) (w : ℝ) : Prop :=
  ∃ (F F' : FourColors → ℝ) (l l' : ℝ), Monotone F ∧ Monotone F' ∧ (∀ x y, F x - F y ≤ l) ∧ (∀ x y, F' x - F' y ≤ l') ∧
    (∀ x, f x = F x - F' x) ∧ w = l ^ 2 + l' ^ 2

theorem IsMonotoneDifference.const_mul {f w} (h : IsMonotoneDifference f w) (z : ℝ) :
    IsMonotoneDifference (fun x => z * f x) (z ^ 2 * w) := by
  obtain ⟨F, F', l, l', mono, mono', range, range', diff, rfl⟩ := h
  rcases le_total 0 z with hz | hz
  · exact ⟨fun x => z * F x, fun x => z * F' x, z * l, z * l', mono.const_mul hz, mono'.const_mul hz,
      fun x y => by nlinarith [range x y], fun x y => by nlinarith [range' x y], fun x => by simp only [diff]; ring, by ring⟩
  · have hz := neg_nonneg.2 hz
    exact ⟨fun x => -z * F' x, fun x => -z * F x, -z * l', -z * l, mono'.const_mul hz, mono.const_mul hz,
      fun x y => by nlinarith [range' x y], fun x y => by nlinarith [range x y], fun x => by simp only [diff]; ring, by ring⟩

/-- As the colors rise, the misfits increase until the vote turns, and then decrease. -/
theorem isMonotoneDifference_misfits {first s s'} {n n' : ℕ} (hn : ∀ x, misfits first s x ≤ n)
    (hn' : ∀ x, misfits first s' x ≤ n') {w : ℝ} (hw : 0 ≤ w) (b : ℝ) :
    IsMonotoneDifference (fun x => w * misfits first s x + misfits first s' x + b * colorSign (vote first x))
      ((w * n + n') ^ 2 + (w * n + n' + 2 * |b|) ^ 2) := by
  obtain ⟨f, hf⟩ : ∃ f : FourColors → ℝ, ∀ x, w * misfits first s x + misfits first s' x = f x := ⟨_, fun _ => rfl⟩
  have sum_le {m m' k k' : ℕ} (h : m ≤ k) (h' : m' ≤ k') : w * m + m' ≤ w * k + k' := by gcongr
  have le (x) : f x ≤ w * n + n' := hf x ▸ sum_le (hn x) (hn' x)
  have nonneg (x) : 0 ≤ f x := by rw [← hf]; positivity
  have rising {x y : FourColors} (h : x ≤ y) (hx : ¬vote first x = true) (hy : ¬vote first y = true) : f x ≤ f y := by
    have more (s) : misfits first s x ≤ misfits first s y := card_le_card fun i => by have := Bool.le_iff_imp.1 (h.2 i); grind
    exact hf x ▸ hf y ▸ sum_le (more s) (more s')
  have falling {x y : FourColors} (h : x ≤ y) (hx : vote first x = true) (hy : vote first y = true) : f y ≤ f x := by
    have fewer (s) : misfits first s y ≤ misfits first s x := card_le_card fun i => by have := Bool.le_iff_imp.1 (h.2 i); grind
    exact hf x ▸ hf y ▸ sum_le (fewer s) (fewer s')
  simp only [hf]
  generalize w * n + n' = l at le ⊢
  have := le_abs_self b
  have := neg_le_abs b
  refine ⟨fun x => (if vote first x then l + (|b| + b) else f x) - b,
    fun x => if vote first x then l - f x + (|b| - b) else 0, l + (|b| + b), l + (|b| - b),
    fun x y h => ?_, fun x y h => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, ?_⟩
  · dsimp only
    split_ifs with hx hy hy
    exacts [le_rfl, absurd (vote_mono h hx) hy, by linarith [le x], by linarith [rising h hx hy]]
  · dsimp only
    split_ifs with hx hy hy
    exacts [by linarith [falling h hx hy], absurd (vote_mono h hx) hy, by linarith [le y], le_rfl]
  · dsimp only
    split_ifs <;> linarith [le x, le y, nonneg x, nonneg y]
  · dsimp only
    split_ifs <;> linarith [le x, le y, nonneg x, nonneg y]
  · simp only [colorSign]
    split_ifs <;> ring
  · rcases abs_choice b with h | h <;> rw [h] <;> ring

namespace CubicGraph.IsRandomCut
variable {V : Type} [Fintype V] {G : CubicGraph V} {c Λ : ℝ} {μ : Law (V → FourColors)} (cut : G.IsRandomCut c Λ μ)
include cut

/-- On average, each half-edge is a misfit with probability at most `c/3`. -/
theorem ex_misfits_le {first : Option (Fin 3)} {s : Finset (Fin 3)} (fair : Leads first s) (v : V) :
    μ.ex (fun x => misfits first s (x v)) ≤ c / 3 * #s := by
  have : #s ≤ 3 := card_le_univ s
  obtain h | h | h | h : #s = 0 ∨ #s = 1 ∨ #s = 2 ∨ #s = 3 := by omega
  · simp [card_eq_zero.1 h, misfits]
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h
    have bound : ∀ first i, Leads first {i} → ∀ x, misfits first {i} x ≤ if x.2 i ≠ x.1 then 1 else 0 := by
      unfold Leads
      decide +kernel
    rw [h, Nat.cast_one, mul_one]
    refine le_trans ?_ (cut.vertex_differs v i)
    rw [μ.pr_eq]
    exact μ.ex_mono fun x => by exact_mod_cast bound first i fair (x v)
  · obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 h
    have bound : ∀ first i j, Leads first {i, j} → i ≠ j →
        ∀ x, misfits first {i, j} x ≤ if x.2 i ≠ x.2 j then 1 else 0 := by
      unfold Leads
      decide +kernel
    refine le_trans ?_ ((cut.edges_differ v i j).trans_eq (by rw [h]; push_cast; ring))
    rw [μ.pr_eq]
    exact μ.ex_mono fun x => by exact_mod_cast bound first i j fair ne (x v)
  · obtain rfl : s = univ := eq_univ_of_card s h
    have bound : ∀ first x, misfits first univ x ≤ ∑ i, if x.2 i ≠ x.1 then 1 else 0 := by decide +kernel
    calc μ.ex (fun x => misfits first univ (x v)) ≤ ∑ i, μ.pr fun x => (x v).2 i ≠ (x v).1 := by
          simp only [μ.pr_eq, ← μ.ex_sum]
          exact μ.ex_mono fun x => by exact_mod_cast bound first (x v)
      _ ≤ ∑ _i : Fin 3, c / 3 := sum_le_sum fun i _ => cut.vertex_differs v i
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- A sum of differences of increasing functions is sub-Gaussian. -/
theorem subGaussian {f : V → FourColors → ℝ} {w : V → ℝ} (h : ∀ v, IsMonotoneDifference (f v) (w v)) :
    μ.SubGaussian (fun x => ∑ v, f v (x v)) (Λ * ((∑ v, w v) / 4)) := fun z => by
  choose F F' l l' mono mono' range range' diff squares using fun v => (h v).const_mul z
  have := cut.concentrated F F' l l' mono mono' range range'
  simp only [← diff, ← squares, ← mul_sum, μ.ex_const_mul, ← mul_sub] at this
  exact this.trans_eq (congrArg _ (by ring))

end CubicGraph.IsRandomCut
end ConcreteGap
