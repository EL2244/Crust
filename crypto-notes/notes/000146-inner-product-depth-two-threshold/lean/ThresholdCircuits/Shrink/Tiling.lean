import ThresholdCircuits.Shrink.Defs
import ThresholdCircuits.Tower.Embed

/-!
# To shrink formulas, it is enough to shrink tilings

A formula of degree `m` is a tiling with about `m` vertices, up to a power of 2. The tokens are wider than the cells of
the formula by a factor that is polynomial in `log m`.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Counters Magnitude

variable {Ω ι : Type}

/-- Dividing by a power of 2 takes one more round, whose weights are free. -/
theorem Simplifies.of_scaled {R : Rounds} {cells : Ω → ι → ℕ} {f F : Ω → ℤ} {a s W e H : ℕ} {target : ℝ}
    (h : Simplifies R cells F a s W target) (scaled : ∀ ω, F ω = 2 ^ e * f ω) (small : ∀ ω, |f ω| ≤ 2 ^ H)
    (room : e + H ≤ mag a) : Simplifies ((Rounds.free 1).append R) cells f a s W target := by
  have first : ExpandsInto 1 f 1 1 fun κ G => κ.Bounded (mag a) ∧ G = F := by
    refine ⟨Unit, inferInstance, _, fun _ => F, by simp, fun ω => .shift H ?_, fun _ =>
      ⟨((bounded_only_neg .exponent e).add (bounded_only_neg .weight H)).mono room, rfl⟩⟩
    exact (Expands.of_eq (fun _ => -e) (by simp [scaled])).mono (by rw [mul_one]; exact_mod_cast small ω)
  refine (first.bind (ℓ := 0) le_rfl ?_).mono le_rfl (one_mul _).le fun _ _ => id
  rintro κ₀ _ ⟨bounded₀, rfl⟩
  refine ExpandsInto.mono h le_rfl le_rfl fun κ G ⟨bounded, m, cheap, worst, target⟩ =>
    ⟨bounded₀.append (bounded.add (bounded_only_neg _ 0)), m, cheap, worst, target.trans_eq (congrArg _ ?_)⟩
  exact (((Rounds.free 1).append_excess R).trans (by simp)).symm

namespace Tower

/-- A tiling on `V t`, with tokens of `N` bits. Each input `i : ι` goes to one vertex, and the entries are arbitrary. -/
structure WithInputs (𝒯 : Tower) (t N : ℕ) (ι : Type) where
  input : 𝒯.V t → Option ι
  entry : 𝒯.V t → ℕ → Bits N → (𝒯.Gen → Bits N) → ℤ
  once : ∀ i, ∃! v, input v = some i
  abs_le : ∀ v a z nb, |entry v a z nb| ≤ 2 ^ N

namespace WithInputs

variable {𝒯 : Tower} {t N : ℕ} (T : 𝒯.WithInputs t N ι)

/-- The input that the vertex `v` reads, or 0. -/
def read (x : ι → ℕ) (v : 𝒯.V t) : ℕ := (T.input v).elim 0 x

/-- The value of the tiling on the inputs `x`. -/
def value (x : ι → ℕ) : ℤ := 𝒯.tiling fun v => T.entry v (T.read x v)

theorem read_lt {x : ι → ℕ} {L : ℕ} (h : ∀ i, x i < 2 ^ L) (v : 𝒯.V t) : T.read x v < 2 ^ L := by
  unfold read
  cases T.input v
  exacts [L.two_pow_pos, h _]

theorem card_inputs [Fintype ι] : #{v | (T.input v).isSome} ≤ Fintype.card ι := by
  choose site _ unique using T.once
  refine (card_le_card fun v hv => ?_).trans (card_image_le (f := site) (s := univ))
  obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hv).2
  exact mem_image.2 ⟨i, mem_univ i, (unique i v e).symm⟩

end WithInputs

/-- In the rounds `R`, every tiling on `V t` whose inputs and tokens have magnitude `2 δ` expands into formulas. The
target for their degree depends on the number of inputs. -/
def TilingsSimplify (𝒯 : Tower) (R : Rounds) (t δ count size worst : ℕ) (target : ℕ → ℝ) : Prop :=
  ∀ (Ω ι : Type) [Fintype ι] (cells : Ω → ι → ℕ) (T : 𝒯.WithInputs t (2 ^ (2 * δ)) ι),
    (∀ ω i, cells ω i < mag (2 * δ)) →
    Simplifies R cells (fun ω => T.value (cells ω)) count size worst (target (Fintype.card ι))

theorem eventually_card_le (𝒯 : Tower) : ∀ᶠ c in atTop, ∀ u, ∀ t ≤ 2 ^ u, Fintype.card (𝒯.V t) ≤ mag (u + c) := by
  filter_upwards [eventually_gt_atTop (Fintype.card (𝒯.V 0) + 𝒯.growth)] with c hc u t ht
  rw [𝒯.card_vertex]
  exact mul_le_mag (le_mag_of_le le_rfl) (two_pow_le_mag (mul_le_two_pow Nat.lt_two_pow_self.le ht le_rfl) le_rfl)

/-- If the tilings on `V t` simplify, then so do the formulas that fit into them. -/
theorem eventually_simplifies (𝒯 : Tower) : ∀ᶠ u in atTop,
    ∀ {Ω ι : Type} [Fintype ι] {R : Rounds} {t δ count size worst m : ℕ} {target : ℕ → ℝ} {cells : Ω → ι → ℕ}
      {f : Ω → ℤ} (_h : 𝒯.TilingsSimplify R t (δ + 5 * u) count size worst target) (_level : t ≤ 2 ^ u)
      (_room : δ + 6 * u ≤ count) (_small : ∀ ω i, cells ω i < mag (2 * δ)) (_cheap : Cheap cells (mag (2 * δ)) m f)
      (_fits : m + Fintype.card ι ≤ 2 ^ (𝒯.growth * t)),
      Simplifies ((Rounds.free 1).append R) cells f count size worst (target (Fintype.card ι)) := by
  obtain ⟨C, embed⟩ := 𝒯.exists_tiling_of_formula
  filter_upwards [eventually_ge_atTop (C + 𝒯.growth + 8)] with u hu
  intro Ω ι _ R t δ count size worst m target cells f h level room small cheap fits
  have bound := cheap.abs_le
  obtain ⟨F, formula, eF⟩ := cheap
  have wide : C * (t + 1) ^ 7 * (2 ^ (2 * δ) + 1) ≤ 2 ^ (2 * (δ + 5 * u)) :=
    mul_le_two_pow (y := 2 * δ + 1) (mul_le_two_pow C.lt_two_pow_self.le
      ((Nat.pow_le_pow_left (add_le_two_pow (z := u + 1) level u.two_pow_pos) 7).trans (pow_mul ..).ge) le_rfl)
      (add_le_two_pow (y := 0) le_rfl le_rfl)
  obtain ⟨e, input, T, he, once, bounded, value⟩ := embed t _ _ ι F (formula.mono le_rfl (by omega)) (by omega) wide
  refine (h Ω ι cells ⟨input, T, once, bounded⟩ fun ω i => le_mag (small ω i)).of_scaled (e := e)
    (H := 2 ^ (2 * δ) * m) (fun ω => ?_) (by simpa [mag, pow_mul _ _ m] using bound) ?_
  · have same (i : ι) : min (cells ω i) (2 ^ 2 ^ (2 * δ)) = cells ω i := min_eq_left (small ω i).le
    simpa only [eF, same, WithInputs.value, WithInputs.read] using value (cells ω)
  have vertices : 2 ^ (𝒯.growth * t) ≤ mag (2 * u) :=
    two_pow_le_mag (mul_le_two_pow 𝒯.growth.lt_two_pow_self.le level le_rfl)
  exact add_le_mag (x := δ + 5 * u + 2) (y := δ + 5 * u + 2) (he.trans (mul_le_mag (four_pow_le_mag _) vertices))
    (mul_le_mag (four_pow_le_mag _) (le_self_add.trans (fits.trans vertices)))

end Tower

end ThresholdCircuits
