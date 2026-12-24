import FourierGrowth.Existence.Adjunction
import FourierGrowth.Modules.Charge
import FourierGrowth.Modules.Function
import FourierGrowth.Modules.Splitting
/-!
# The stability condition with no variables (Lemma 4.4)

An object of D₀ is a direct sum of shifts of bars. A bar that never ends has one unit arrow, and a bar from `a` to `b`
has the difference of two. We let these two arrows cancel when they are at most a half turn apart, and otherwise break
the bar into two pieces.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits Real Arrows
open GradedModule hiding twist

variable {σ : Parameters} {φ ψ : ℝ} {a b : ℤ} {M N : GradedModule σ.K 0} {E X Y : 𝒟 σ.K 0}

variable (σ) in
/-- The endless bars and the short ones, with their phases. -/
inductive IsShortOrEndless : ℝ → GradedModule σ.K 0 → Prop
  | line (a : ℤ) : IsShortOrEndless (-a * σ.ϑ) (line σ.K a)
  | bar {a b : ℤ} (lt : a < b) (short : (b - a) * σ.ϑ ≤ π) : IsShortOrEndless (π / 2 - (a + b) * σ.ϑ / 2) (bar σ.K a b)

theorem IsShortOrEndless.isFinite : IsShortOrEndless σ φ M → M.IsFinite
  | .line .. => isFinite_line
  | .bar .. => isFinite_bar

variable (σ) in
/-- The paper's set 𝒮 consists of their shifts. -/
inductive IsPiece (φ : ℝ) : ObjectProperty (𝒟 σ.K 0)
  | shift {ψ : ℝ} {M : GradedModule σ.K 0} (h : IsShortOrEndless σ ψ M) (i : ℤ) (phase : φ = ψ + i * π) :
    IsPiece φ ((𝒟.of h.isFinite)⟦i⟧)

/-! ## Maps do not lower the phase -/

/-- The five cases of the paper's table. -/
theorem IsShortOrEndless.phase_le (hM : IsShortOrEndless σ φ M) (hN : IsShortOrEndless σ ψ N) {k : ℕ}
    {e : Abelian.Ext.{1} M N k} (nonzero : e ≠ 0) : φ ≤ ψ + k * π := by
  have turn (a b : ℤ) (le : a ≤ b) : a * σ.ϑ ≤ b * σ.ϑ := mul_le_mul_of_nonneg_right (Int.cast_le.2 le) σ.pos.le
  obtain a | @⟨a, b, ab, short⟩ := hM <;> obtain c | @⟨c, d, cd, short'⟩ := hN
  · obtain ⟨rfl, mem⟩ := of_ext_line nonzero
    push_cast
    linarith [turn c a mem]
  · obtain ⟨rfl, mem⟩ := of_ext_line nonzero
    push_cast
    linarith [turn c a mem.1]
  · obtain ⟨rfl, le⟩ : k = 1 ∧ c ≤ b :=
      (of_ext_bar ab nonzero).elim (fun h => absurd (le_trans h.2.1 ab.le) h.2.2) fun h => ⟨h.1, h.2.2⟩
    push_cast
    linarith [turn c b le]
  · obtain ⟨rfl, mem, out⟩ | ⟨rfl, -, mem⟩ := of_ext_bar ab nonzero <;> push_cast
    · linarith [turn c a mem.1, turn d b (not_lt.1 fun lt => out ⟨mem.1.trans ab.le, lt⟩)]
    · linarith [turn c b mem.1]

theorem IsPiece.orthogonal (hX : IsPiece σ φ X) (hY : IsPiece σ ψ Y) (lt : ψ < φ) : X ⟂ Y := by
  obtain ⟨hM, i, rfl⟩ := hX
  obtain ⟨hN, j, rfl⟩ := hY
  refine 𝒟.orthogonal_of_ext _ _ fun k eq e => by_contra fun nonzero => ?_
  push_cast [eq] at lt
  linarith [hM.phase_le hN nonzero]

/-! ## The arrows and the functions of the pieces -/

/-- The triangle O_b → O_a → T_ab. -/
theorem isExtension_bar (K : Type) [Field K] (le : a ≤ b) :
    IsExtension (𝒟.of (isFinite_line (K := K) (a := b))) (.of (isFinite_line (a := a)))
      (.of (isFinite_bar (a := a) (b := b))) :=
  𝒟.isExtension_of (barResolution_shortExact le) ..

/-- Equation (4.2), for an endless bar. -/
theorem Z_line : Z (𝒟.of (isFinite_line (K := σ.K) (a := a))) = arrow (-a * σ.ϑ) := by
  have dim (j : ℤ) : Module.finrank σ.K ((line σ.K a).obj ⟨j⟩) = if a ≤ j then 1 else 0 := finrank_onlyIf σ.K (a ≤ j)
  refine (charge_of ..).trans ((finsum_eq_single _ a fun j ne => ?_).trans ?_) <;> rw [dim, dim]
  · simp only [show a ≤ j - 1 ↔ a ≤ j by omega, sub_self, zero_mul]
  · simp [arrow]

theorem r_line {K : Type} [Field K] (x) : r (𝒟.of (isFinite_line (K := K) (a := a))) x = 1 := by
  obtain ⟨j, same, le⟩ :=
    (((isFinite_line (K := K) (a := a)).finrank_fibre x).and (Filter.eventually_ge_atTop a)).exists
  rw [r_of, same, Nat.cast_eq_one]
  exact (finrank_onlyIf K (a ≤ j)).trans (ite_eq_left le)

/-- The difference of two unit arrows is at a right angle to the direction between them. -/
theorem arrow_sub_arrow (γ τ : ℝ) : arrow (γ - π / 2 + τ) - arrow (γ - π / 2 - τ) = (2 * sin τ) • arrow γ := by
  apply Complex.ext <;> simp [-Complex.ofReal_sin, cos_add, sin_add, cos_sub, sin_sub] <;> ring

/-- Equation (4.2): the arrow points in the direction of the phase, and is not too short. -/
theorem IsShortOrEndless.charge (h : IsShortOrEndless σ φ M) :
    ∃ m ≥ sin (σ.ϑ / 2), Z (𝒟.of h.isFinite) = m • arrow φ := by
  cases h with
  | line a => exact ⟨1, sin_le_one _, by rw [Z_line, one_smul]⟩
  | @bar a b lt short =>
    set γ := π / 2 - (a + b) * σ.ϑ / 2 with hγ
    set τ := (b - a) * σ.ϑ / 2 with hτ
    have first : -a * σ.ϑ = γ - π / 2 + τ := by rw [hγ, hτ]; ring
    have second : -b * σ.ϑ = γ - π / 2 - τ := by rw [hγ, hτ]; ring
    have long : σ.ϑ ≤ (b - a) * σ.ϑ := le_mul_of_one_le_left σ.pos.le (by exact_mod_cast Int.sub_pos_of_lt lt)
    have positive : 0 ≤ sin (σ.ϑ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [σ.pos]) (by linarith [σ.pos])
    have : sin (σ.ϑ / 2) ≤ sin τ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [σ.pos]) (by linarith) (by linarith)
    refine ⟨2 * sin τ, by linarith, ?_⟩
    rw [eq_sub_of_add_eq' (Z_additive (isExtension_bar σ.K lt.le)).symm, Z_line, Z_line, first, second]
    exact arrow_sub_arrow γ τ

theorem IsAdditive.map_shift_int {F : Type} [Field F] {χ : 𝒟 σ.K 0 → F} (additive : IsAdditive χ) (X) (i : ℤ) :
    χ (X⟦i⟧) = (-1) ^ i * χ X := by
  have step (i : ℤ) : χ (X⟦i + 1⟧) = (-1) ^ (i + 1) * χ X ↔ χ (X⟦i⟧) = (-1) ^ i * χ X := by
    rw [additive.congr (shiftAdd X i 1), additive.map_shift, zpow_add_one₀ (by simp), mul_neg_one, neg_mul, neg_inj]
  induction i with
  | zero => rw [additive.congr (shiftZero ℤ X), zpow_zero, one_mul]
  | succ i ih => exact (step i).2 ih
  | pred i ih => exact (step _).1 (by rwa [sub_add_cancel])

theorem IsPiece.charge (piece : IsPiece σ φ X) : ∃ m ≥ sin (σ.ϑ / 2), Z X = m • arrow φ := by
  obtain ⟨h, i, rfl⟩ := piece
  obtain ⟨m, long, eq⟩ := h.charge
  have turn : arrow (i * π) = (-1) ^ i := by simp [arrow, mul_assoc, Complex.exp_int_mul]
  exact ⟨m, long, by rw [Z_additive.map_shift_int, eq, arrow_add, turn, mul_comm, smul_mul_assoc]⟩

/-- A bar that ends represents zero, and an endless one represents ±1. -/
theorem IsPiece.abs_r_le (piece : IsPiece σ φ X) (x) : |r X x| ≤ ‖Z X‖ := by
  have additive : IsAdditive fun E : 𝒟 σ.K 0 => r E x := fun _ _ _ t => congrFun (r_additive t) x
  obtain ⟨h, i, -⟩ := piece
  rw [additive.map_shift_int, Z_additive.map_shift_int]
  cases h with
  | line a => simp [r_line, Z_line]
  | bar lt _ =>
    have zero := additive (isExtension_bar σ.K lt.le)
    simp only [r_line, left_eq_add] at zero
    simp only [zero, mul_zero, abs_zero, norm_nonneg]

/-! ## The stability condition -/

variable (σ) in
/-- The class 𝒫₀(φ). -/
abbrev baseSemistable (φ : ℝ) : ObjectProperty (𝒟 σ.K 0) := extClosure (IsPiece σ φ)

/-- The shift of a bar is a piece, or breaks into two pieces of decreasing phase. -/
theorem GradedModule.IsBar.hasFiltration (isBar : M.IsBar) (i : ℤ) :
    HasFiltration (baseSemistable σ) .univ ((𝒟.of isBar.isFinite)⟦i⟧) := by
  have single {φ M} (h : IsShortOrEndless σ φ M) (i : ℤ) :
      HasFiltration (baseSemistable σ) {φ + i * π} ((𝒟.of h.isFinite)⟦i⟧) := .single (.basic (.shift h i rfl)) rfl
  cases isBar with
  | line a => exact (single (.line a) i).mono (Set.subset_univ _)
  | @bar a b lt =>
    obtain short | long := le_or_gt ((b - a) * σ.ϑ) π
    · exact (single (.bar lt short) i).mono (Set.subset_univ _)
    refine (HasFiltration.append ((isExtension_bar σ.K lt.le).shift i).rotate (single (.line a) i)
      ((single (.line b) (i + 1)).congr (shiftAdd ..)) ?_).mono (Set.subset_univ _)
    rintro _ rfl _ rfl
    push_cast
    linarith

theorem GradedModule.IsFinite.hasFiltration (finite : M.IsFinite) (i : ℤ) :
    HasFiltration (baseSemistable σ) .univ ((𝒟.of finite)⟦i⟧) := by
  let ι := (hasFiniteCohomology σ.K 0).ι
  let single := DerivedCategory.singleFunctor (GradedModule σ.K 0) 0
  have := preservesBinaryBiproducts_of_preservesBiproducts ι
  have := preservesBinaryBiproducts_of_preservesBiproducts single
  have := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor (𝒟 σ.K 0) i)
  induction M, finite using IsFinite.induction_on_bars with
  | zero M finite zero => exact .zero (Functor.map_isZero _ (𝒟.isZero_of finite zero))
  | sum X N M hN hM isBar e rest =>
    have split : 𝒟.of hM ≅ .of isBar.isFinite ⊞ .of hN := ι.preimageIso <|
      single.mapIso e ≪≫ single.mapBiprod X N ≪≫ (ι.mapBiprod (𝒟.of isBar.isFinite) (𝒟.of hN)).symm
    exact ((isBar.hasFiltration i).sum rest).congr ((shiftFunctor _ i).mapIso split ≪≫ Functor.mapBiprod ..).symm

theorem Parameters.sin_pos (σ : Parameters) : 0 < sin (σ.ϑ / 2) :=
  sin_pos_of_pos_of_lt_pi (half_pos σ.pos) (by linarith [σ.pos, σ.small])

variable (σ) in
/-- **Lemma 4.4**: the reasonable stability condition (Z, 𝒫₀). -/
def baseStability : Stability (Z : 𝒟 σ.K 0 → ℂ) where
  semistable := baseSemistable σ
  shift_mem {φ _} hE := extClosure_le _ (fun _ => id) <| isSymmetry_shift.extClosure (S' := baseSemistable σ (φ + π))
    (fun _ ⟨h, i, _⟩ => ExtClosed.congr _ (shiftAdd ..) (.basic (.shift h (i + 1) (by push_cast; linarith)))) hE
  orthogonal lt := orthogonal_extClosure fun _ _ hX hY => hX.orthogonal hY lt
  filtration E := 𝒟.induction_on_modules (fun _ => .zero)
    (fun _ _ _ finite i e rest => (rest.sum (finite.hasFiltration i)).congr e.symm) E
  additive := Z_additive
  μ := sin (σ.ϑ / 2)
  μ_pos := σ.sin_pos
  charge {φ E} hE := by
    induction hE with
    | basic piece => exact fun _ => piece.charge
    | zero zero => exact absurd zero
    | @extension X E Y t _ _ hX hY =>
      intro nonzero
      rw [Z_additive t]
      by_cases zeroX : IsZero X
      · simpa only [Z_additive.eq_zero zeroX, zero_add] using hY fun zeroY => nonzero (t.isZero zeroX zeroY)
      by_cases zeroY : IsZero Y
      · simpa only [Z_additive.eq_zero zeroY, add_zero] using hX zeroX
      obtain ⟨m, _, eqX⟩ := hX zeroX
      obtain ⟨m', _, eqY⟩ := hY zeroY
      exact ⟨m + m', by linarith [σ.sin_pos], by rw [eqX, eqY, add_smul]⟩

/-- The ring A₀ has phase 0. -/
theorem baseStability_line : (baseStability σ).semistable 0 (𝒟.of (isFinite_line (a := 0))) :=
  ExtClosed.congr (baseSemistable σ 0) (shiftZero ℤ _) (.basic (.shift (.line 0) 0 (by simp)))

theorem IsShortOrEndless.twist (k : ℤ) :
    IsShortOrEndless σ φ M → ∃ ψ N, IsShortOrEndless σ ψ N ∧ ψ = φ + k * σ.ϑ ∧ Nonempty (M.twist k ≅ N)
  | .line a => ⟨_, _, .line (a - k), by push_cast; ring, ⟨intervalTwist k (by simp)⟩⟩
  | .bar lt short => ⟨_, _, .bar (sub_lt_sub_right lt k) (by simpa using short), by push_cast; ring,
    ⟨intervalTwist k (by simp [lt_sub_iff_add_lt])⟩⟩

/-- The stability condition satisfies (Twist). -/
theorem baseStability_twist : (baseStability σ).Twist := fun k φ _ => by
  refine extClosure_le ((baseSemistable σ (φ + k * σ.ϑ)).inverseImage (𝒟.twist k)) ?_
  rintro _ ⟨h, i, rfl⟩
  obtain ⟨_, N, h', rfl, ⟨e⟩⟩ := h.twist k
  have moved : (𝒟.twist k).obj (.of h.isFinite) ≅ .of h'.isFinite := 𝒟.liftOf _ _ ≪≫ 𝒟.ofIso _ _ e
  exact ExtClosed.congr (baseSemistable σ _)
    (((𝒟.twist k).commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso moved).symm
    (.basic (.shift h' i (add_right_comm ..)))

/-- And |r_E| ≤ m(E). -/
theorem abs_r_le_mass (E : 𝒟 σ.K 0) (x) : |r E x| ≤ (baseStability σ).mass E := by
  have subadditive {X E Y : 𝒟 σ.K 0} (t : IsExtension X E Y) : |r E x| ≤ |r X x| + |r Y x| :=
    r_additive t ▸ abs_add_le ..
  refine (baseStability σ).le_mass (|r · x|) subadditive (fun φ E (hE : baseSemistable σ φ E) => ?_) E
  rw [← (baseStability σ).along_semistable hE]
  induction hE with
  | basic piece => exact (piece.abs_r_le x).trans ((baseStability σ).along_semistable (.basic piece)).ge
  | zero zero => simp [r_additive.eq_zero zero, Z_additive.eq_zero zero]
  | extension t _ _ hX hY => rw [Z_additive t, map_add]; linarith [subadditive t]

end FourierGrowth
