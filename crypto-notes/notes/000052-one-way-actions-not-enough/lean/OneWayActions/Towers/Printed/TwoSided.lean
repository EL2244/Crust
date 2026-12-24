import OneWayActions.Towers.Printed.Gaps
import OneWayActions.Towers.Printed.Subspaces
import OneWayActions.Towers.Printed.Flags
import OneWayActions.Towers.Printed.Tuples
import OneWayActions.LinearGroups.Misses

/-!
# Section 8.1: hashing a matrix and its inverse gives a tower

A descriptor is a uniform space of rows with an independent uniform space of columns, and the classes are the cosets `K z`.
The four conditions of Definition 6.2 are checked as in the paper, followed by the two bounds on `K` that give hardness.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Matrix MatrixGroups LinearGroups
open Matrix.SpecialLinearGroup (toGL)
open scoped RightActions
open Fintype (card)

/-! ## Independent pairs -/

section Pairs
variable {D D' E E' : Type} {μ : Law D} {μ' : Law D'} {given : D' → Law D} {ν : Law E} {ν' : Law E'}
  {other : E' → Law E} {ε : ℝ}

/-- A pair of independent couplings inherits the condition. Split a function into its mean over the second coordinate and
the rest. The factor 10 is within what Section 8.1 has to spare. -/
theorem CorrelationLe.prod (first : CorrelationLe μ μ' given ε) (second : CorrelationLe ν ν' other ε)
    (marginal : μ'.bind given = μ) (nonneg : 0 ≤ ε) :
    CorrelationLe (μ.prod ν) (μ'.prod ν') (fun ω' => (given ω'.1).prod (other ω'.2)) (10 * ε) := by
  intro f zero
  have two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]
  let mean (a : D) : ℂ := ν.cex fun b => f (a, b)
  let total (a : D) : ℝ := ν.ex fun b => ‖f (a, b)‖ ^ 2
  have small (a : D) : ‖mean a‖ ^ 2 ≤ total a := ν.norm_cex_sq_le _
  have rest (a : D) : (ν'.ex fun b' => ‖(other b').cex fun b => f (a, b) - mean a‖ ^ 2) ≤ ε * (4 * total a) := by
    refine (second _ (by rw [Law.cex_sub, Law.cex_const, sub_self])).trans (mul_le_mul_of_nonneg_left ?_ nonneg)
    calc _ ≤ ν.ex fun b => 2 * ‖f (a, b)‖ ^ 2 + 2 * ‖mean a‖ ^ 2 :=
          ν.ex_mono fun b => by simpa only [sub_eq_add_neg, norm_neg] using two (f (a, b)) (-mean a)
      _ ≤ _ := by rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]; linarith [small a]
  have split (a' : D') (b' : E') : ((given a').prod (other b')).cex f =
      (given a').cex mean + (given a').cex fun a => (other b').cex fun b => f (a, b) - mean a := by
    rw [← Law.cex_add]
    simp only [Law.cex_sub, Law.cex_const, add_sub_cancel]
    rfl
  have one := (first mean zero).trans (mul_le_mul_of_nonneg_left (μ.ex_mono small) nonneg)
  have two' : (μ'.ex fun a' => ν'.ex fun b' =>
      ‖(given a').cex fun a => (other b').cex fun b => f (a, b) - mean a‖ ^ 2) ≤ ε * (4 * μ.ex total) :=
    calc _ ≤ μ'.ex fun a' => (given a').ex fun a => ε * (4 * total a) := μ'.ex_mono fun a' =>
          (ν'.ex_mono fun _ => Law.norm_cex_sq_le _ _).trans ((Law.ex_comm _ _ _).trans_le ((given a').ex_mono rest))
      _ = _ := by rw [← Law.ex_bind, marginal, Law.ex_const_mul, Law.ex_const_mul]
  calc _ ≤ μ'.ex fun a' => ν'.ex fun b' => 2 * ‖(given a').cex mean‖ ^ 2 +
          2 * ‖(given a').cex fun a => (other b').cex fun b => f (a, b) - mean a‖ ^ 2 :=
        μ'.ex_mono fun a' => ν'.ex_mono fun b' => (congrArg (‖·‖ ^ 2) (split a' b')).trans_le (two _ _)
    _ ≤ 10 * ε * μ.ex total := by
        simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const]
        linarith

theorem prod_cond_fst {P : D → Prop} (pos : 0 < μ.pr P) : (μ.prod ν).cond (P ·.1) = (μ.cond P).prod ν := by
  simpa [Law.cond_eq_self (μ := ν) (E := fun _ => True) fun _ _ => trivial] using
    Law.prod_cond (ν := ν) (G := fun _ => True) pos (by simp)

theorem prod_cond_snd {P : E → Prop} (pos : 0 < ν.pr P) : (μ.prod ν).cond (P ·.2) = μ.prod (ν.cond P) := by
  simpa [Law.cond_eq_self (μ := μ) (E := fun _ => True) fun _ _ => trivial] using
    Law.prod_cond (μ := μ) (E := fun _ => True) (by simp) pos

end Pairs

/-! ## The descriptors -/

variable {F : Type} [Field F] [Fintype F] {d ρ m g : ℕ}

variable (F d) in
/-- A space of rows and a space of columns. -/
abbrev Spaces : Type := Submodule F (Fin d → F) × Submodule F (Fin d → F)

/-- Independent uniform subspaces of dimension `ρ` in the two spaces. -/
def Spaces.within (ω : Spaces F d) (ρ : ℕ) : Law (Spaces F d) := (between ⊥ ω.1 ρ).prod (between ⊥ ω.2 ρ)

variable (F d) in
/-- Independent uniform spaces of rows and of columns, of dimension `ρ`. -/
abbrev spaces (ρ : ℕ) : Law (Spaces F d) := Spaces.within (⊤, ⊤) ρ

/-- Two positions are in one class if `x z = x z'` on the rows and `z⁻¹ y = z'⁻¹ y` on the columns. -/
def sameCoset (ω : Spaces F d) : Setoid (GL (Fin d) F) where
  r z z' := (∀ x ∈ ω.1, x ᵥ* z.val = x ᵥ* z'.val) ∧ ∀ y ∈ ω.2, z⁻¹.val *ᵥ y = z'⁻¹.val *ᵥ y
  iseqv := ⟨fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun h => ⟨fun x hx => (h.1 x hx).symm, fun y hy => (h.2 y hy).symm⟩,
    fun h h' => ⟨fun x hx => (h.1 x hx).trans (h'.1 x hx), fun y hy => (h.2 y hy).trans (h'.2 y hy)⟩⟩

theorem finrank_top_eq : finrank F (⊤ : Submodule F (Fin d → F)) = d := by simp

theorem finrank_of_mem_support {U B : Submodule F (Fin d → F)} (lower : finrank F U ≤ m) (upper : m ≤ d)
    (mem : B ∈ (between U ⊤ m).support) : U ≤ B ∧ finrank F B = m :=
  have := (mem_support_between le_top lower (upper.trans finrank_top_eq.ge)).1 mem
  ⟨this.1, this.2.2⟩

theorem finrank_of_mem_spaces (upper : m ≤ d) {ω : Spaces F d} (mem : ω ∈ (spaces F d m).support) :
    finrank F ω.1 = m ∧ finrank F ω.2 = m :=
  have := Law.mem_support_prod.1 mem
  ⟨(finrank_of_mem_support (by simp) upper this.1).2, (finrank_of_mem_support (by simp) upper this.2).2⟩

theorem coupled_spaces (le : ρ ≤ m) (upper : m ≤ d) :
    Coupled sameCoset (spaces F d ρ) (spaces F d m) (·.within ρ) where
  marginal := by
    have one := bind_between (F := F) (X := Fin d → F) (U := ⊥) (by simp) le (by simpa using upper)
    rw [spaces, spaces, Spaces.within, Spaces.within, Law.prod_bind]
    simp only [Spaces.within, Law.bind_prod_right, Law.bind_prod_left, one]
  refines ω' mem' ω mem z z' same := by
    obtain ⟨rows, columns⟩ := finrank_of_mem_spaces upper mem'
    obtain ⟨first, second⟩ := Law.mem_support_prod.1 mem
    rw [mem_support_between bot_le (by simp) (by omega)] at first second
    exact ⟨fun x hx => same.1 x (first.2.1 hx), fun y hy => same.2 y (second.2.1 hy)⟩

/-- **(Conditional universality).** -/
theorem pr_sameCoset_le (le : ρ ≤ m) (upper : m ≤ d) {ω' : Spaces F d} (mem : ω' ∈ (spaces F d m).support)
    {z z' : GL (Fin d) F} (apart : ¬sameCoset ω' z z') : ((ω'.within ρ).pr fun ω => sameCoset ω z z') ≤ 1 / card F ^ ρ := by
  obtain ⟨rows, columns⟩ := finrank_of_mem_spaces upper mem
  rcases not_and_or.1 apart with row | column
  · let V := LinearMap.eqLocus z.val.vecMulLinear z'.val.vecMulLinear
    refine le_trans (b := (ω'.within ρ).pr (·.1 ≤ V)) (Law.pr_mono _ fun ω same => same.1) ?_
    rw [← Law.pr_map _ Prod.fst (· ≤ V), Spaces.within, Law.prod_map_fst]
    exact pr_between_le row (by omega)
  · let V := LinearMap.eqLocus z⁻¹.val.mulVecLin z'⁻¹.val.mulVecLin
    refine le_trans (b := (ω'.within ρ).pr (·.2 ≤ V)) (Law.pr_mono _ fun ω same => same.2) ?_
    rw [← Law.pr_map _ Prod.snd (· ≤ V), Spaces.within, Law.prod_map_snd]
    exact pr_between_le column (by omega)

/-- **(Maximal correlation).** -/
theorem correlation_spaces (gap : ρ + g ≤ m) (upper : m ≤ d) :
    CorrelationLe (spaces F d ρ) (spaces F d m) (·.within ρ) (10 * (4 / card F ^ g)) :=
  have flags := correlation_flags (F := F) (X := Fin d → F) (U := ⊥) (by simp) gap (by simpa using upper)
  have both := flags.prod flags (bind_between (by simp) (by omega) (by simpa using upper)) (by positivity)
  both

/-- Given that it contains `x`, a uniform flag is a uniform flag above `x`. -/
theorem correlation_flags_cond (pos : 1 ≤ ρ) (gap : ρ + g ≤ m) (upper : m ≤ d) {x : Fin d → F} (ne : x ≠ 0) :
    (between ⊥ ⊤ ρ).cond (x ∈ ·) = between (.span F {x}) ⊤ ρ ∧ (between ⊥ ⊤ m).cond (x ∈ ·) = between (.span F {x}) ⊤ m ∧
      (∀ r, 1 ≤ r → r ≤ d → 0 < (between (F := F) ⊥ ⊤ r).pr (x ∈ ·)) ∧
      ∀ B ∈ (between (.span F {x}) ⊤ m).support,
        0 < (between ⊥ B ρ).pr (x ∈ ·) ∧ (between ⊥ B ρ).cond (x ∈ ·) = between (.span F {x}) B ρ := by
  have one : (1 : ℝ) < card F := by exact_mod_cast Fintype.one_lt_card
  have positive {W : Submodule F (Fin d → F)} {r : ℕ} (mem : x ∈ W) (lower : 1 ≤ r) (upper : r ≤ finrank F W) :
      0 < (between ⊥ W r).pr (x ∈ ·) := by
    rw [pr_mem_between mem ne upper]
    exact div_pos (sub_pos.2 (one_lt_pow₀ one (by omega))) (sub_pos.2 (one_lt_pow₀ one (by omega)))
  have top := finrank_top_eq (F := F) (d := d)
  refine ⟨between_cond trivial ne pos (by omega), between_cond trivial ne (by omega) (by omega),
    fun r lower upper => positive trivial lower (by omega), fun B mem => ?_⟩
  obtain ⟨le, dimension⟩ := finrank_of_mem_support (by rw [finrank_span_singleton ne]; omega) upper mem
  have inside : x ∈ B := le (Submodule.mem_span_singleton_self x)
  exact ⟨positive inside pos (by omega), between_cond inside ne pos (by omega)⟩

theorem correlation_rows (pos : 1 ≤ ρ) (gap : ρ + g ≤ m) (upper : m ≤ d) {x : Fin d → F} (ne : x ≠ 0) :
    CorrelationLe ((spaces F d ρ).cond (x ∈ ·.1)) ((spaces F d m).cond (x ∈ ·.1)) (fun ω' => (ω'.within ρ).cond (x ∈ ·.1))
      (10 * (4 / card F ^ g)) := by
  obtain ⟨coarse, fine, positive, given⟩ := correlation_flags_cond pos gap upper ne
  have line : finrank F (Submodule.span F {x}) ≤ ρ := (finrank_span_singleton ne).trans_le pos
  have top : m ≤ finrank F (Fin d → F) := by simpa using upper
  rw [spaces, spaces, Spaces.within, Spaces.within, prod_cond_fst (positive ρ pos (by omega)),
    prod_cond_fst (positive m (by omega) upper), coarse, fine]
  refine ((correlation_flags line gap top).prod (correlation_flags (U := ⊥) (by simp) gap top)
    (bind_between line (by omega) top) (by positivity)).congr fun ω' mem => ?_
  obtain ⟨pos', eq⟩ := given _ (Law.mem_support_prod.1 mem).1
  rw [Spaces.within, prod_cond_fst pos', eq]

theorem correlation_columns (pos : 1 ≤ ρ) (gap : ρ + g ≤ m) (upper : m ≤ d) {x : Fin d → F} (ne : x ≠ 0) :
    CorrelationLe ((spaces F d ρ).cond (x ∈ ·.2)) ((spaces F d m).cond (x ∈ ·.2)) (fun ω' => (ω'.within ρ).cond (x ∈ ·.2))
      (10 * (4 / card F ^ g)) := by
  obtain ⟨coarse, fine, positive, given⟩ := correlation_flags_cond pos gap upper ne
  have line : finrank F (Submodule.span F {x}) ≤ ρ := (finrank_span_singleton ne).trans_le pos
  have top : m ≤ finrank F (Fin d → F) := by simpa using upper
  rw [spaces, spaces, Spaces.within, Spaces.within, prod_cond_snd (positive ρ pos (by omega)),
    prod_cond_snd (positive m (by omega) upper), coarse, fine]
  refine ((correlation_flags (U := ⊥) (by simp) gap top).prod (correlation_flags line gap top)
    (bind_between (by simp) (by omega) top) (by positivity)).congr fun ω' mem => ?_
  obtain ⟨pos', eq⟩ := given _ (Law.mem_support_prod.1 mem).2
  rw [Spaces.within, prod_cond_snd pos', eq]

/-! ## (Short list) -/

/-- The functionals `x ↦ (x z)ᵢ` on the rows and `y ↦ (z⁻¹ y)ᵢ` on the columns are `2 d` pieces. -/
@[reducible] def piece {ε ε' : ℝ} (pos : 1 ≤ ρ) (gap : ρ + g ≤ m) (upper : m ≤ d) (large : card F ^ 2 / ε ≤ card F ^ ρ)
    (large' : card F ^ 2 / ε' ≤ card F ^ m) (error : 10 * (4 / card F ^ g) ≤ ε') (i : Fin (d + d)) :
    Piece F sameCoset (spaces F d ρ) (spaces F d m) (·.within ρ) ε ε' where
  N := d
  ρ := ρ
  m := m
  l z := i.addCases (fun i => z.valᵀ i) fun i => z⁻¹.val i
  B ω := i.addCases (fun _ => ω.1) fun _ => ω.2
  determines ω z z' same x := by
    induction i using Fin.addCases with
    | left i => simp only [Fin.addCases_left]; exact fun hx => congrFun (same.1 x hx) i
    | right i => simp only [Fin.addCases_right, dotProduct_comm x]; exact fun hx => congrFun (same.2 x hx) i
  dimensions := ⟨by omega, upper⟩
  uniform := by induction i using Fin.addCases <;> simp [Spaces.within, -Fin.natAdd_eq_addNat]
  uniform' := by induction i using Fin.addCases <;> simp [Spaces.within, -Fin.natAdd_eq_addNat]
  large := large
  large' := large'
  nested ω' _ := by induction i using Fin.addCases <;> simp [Spaces.within, -Fin.natAdd_eq_addNat]
  correlation x ne := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using (correlation_rows pos gap upper ne).mono error
    | right i => simpa only [Fin.addCases_right] using (correlation_columns pos gap upper ne).mono error

/-- A nonzero bilinear form rarely vanishes on `B × C`. -/
theorem pr_form_eq_zero_le (upper : ρ ≤ d) {Δ : Matrix (Fin d) (Fin d) F} (ne : Δ ≠ 0) :
    ((spaces F d ρ).pr fun ω => ∀ x ∈ ω.1, ∀ y ∈ ω.2, x ᵥ* Δ ⬝ᵥ y = 0) ≤ 1 / card F ^ ρ + 1 / card F ^ ρ := by
  have top : ρ ≤ finrank F (⊤ : Submodule F (Fin d → F)) := upper.trans finrank_top_eq.ge
  have rows : ¬⊤ ≤ LinearMap.ker Δ.vecMulLinear := fun le => ne <| funext fun i =>
    (single_one_vecMul i Δ).symm.trans (le (Submodule.mem_top (x := Pi.single i 1)))
  rw [spaces, Spaces.within, Law.pr_prod]
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun B moves => ?_).trans
    (add_le_add le_rfl (pr_between_le rows top))
  obtain ⟨x, mem, nonzero⟩ := SetLike.not_le_iff_exists.1 moves
  have columns : ¬⊤ ≤ LinearMap.ker (dotProductBilin F F (x ᵥ* Δ)) := fun le => nonzero <| funext fun i => by
    simpa using le (Submodule.mem_top (x := Pi.single i 1))
  exact le_trans (Law.pr_mono _ fun C zero y hy => zero x mem y hy) (pr_between_le columns top)

/-- The listed tuples come from positions, so the positions form a short list. -/
theorem shortList_spaces {ε ε' θ : ℝ} (pos : 1 ≤ ρ) (gap : ρ + g ≤ m) (upper : m ≤ d) (large : card F ^ 2 / ε ≤ card F ^ ρ)
    (large' : card F ^ 2 / ε' ≤ card F ^ m) (error : 10 * (4 / card F ^ g) ≤ ε') (small : 0 < ε' ∧ ε' ≤ 1) (share : 0 < θ)
    (wide : 64 / θ ^ 2 ≤ card F ^ ρ) :
    ShortList sameCoset (spaces F d m) (·.within ρ) θ (8 / θ) (2 * 10 ^ 4 * (d + d : ℕ) / θ ^ 4 * ε' ^ (1 / 3 : ℝ)) := by
  classical
  intro Φ
  by_cases possible : 1 < θ
  · have := small.1.le
    refine ⟨∅, by simpa using by positivity, le_trans (Law.pr_eq_zero _ ?_).le (by positivity)⟩
    exact fun ω' ⟨u, heavy, _⟩ => possible.not_ge (heavy.trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _))
  let P := piece (F := F) pos gap upper large large' error
  obtain ⟨few, rare⟩ := tuples (r := d + d) (by omega) P (coupled_spaces (by omega) upper)
    ((correlation_spaces gap upper).mono error) share small (fun _ => wide) Φ
  have injective : Function.Injective fun (z : GL (Fin d) F) (i : Fin (d + d)) => (P i).l z := fun z z' eq =>
    Units.ext <| transpose_injective <| funext fun i => by simpa only [P, Fin.addCases_left] using congrFun eq (Fin.castAdd d i)
  let Λ := {z : GL (Fin d) F | (fun i => (P i).l z) ∈ popularTuples P Φ θ}
  refine ⟨(Set.toFinite Λ).toFinset, le_trans ?_ few, le_trans (Law.pr_mono _ ?_) rare⟩
  · rw [← Set.ncard_eq_toFinset_card]
    exact_mod_cast Set.ncard_le_ncard_of_injOn (s := Λ) (t := popularTuples P Φ θ) (fun z i => (P i).l z) (fun _ mem => mem)
      injective.injOn
  rintro ω' ⟨u, heavy, unlisted⟩
  refine ⟨u, heavy, fun t popular agrees => ?_⟩
  let Z : Matrix (Fin d) (Fin d) F := (of fun i => t (Fin.castAdd d i))ᵀ
  let Z' : Matrix (Fin d) (Fin d) F := of fun i => t (Fin.natAdd d i)
  have pieces (ω : Spaces F d) (z : GL (Fin d) F) (same : ∀ i, AgreeOn ((P i).B ω) (t i) ((P i).l z)) :
      (∀ x ∈ ω.1, x ᵥ* Z = x ᵥ* z.val) ∧ ∀ y ∈ ω.2, Z' *ᵥ y = z⁻¹.val *ᵥ y :=
    ⟨fun x hx => funext fun i => by
        have := same (Fin.castAdd d i) x
        simp only [P, Fin.addCases_left] at this
        exact this hx,
      fun y hy => funext fun i => by
        have := same (Fin.natAdd d i) y
        simp only [P, Fin.addCases_right, dotProduct_comm y] at this
        exact this hy⟩
  have inverse : Z * Z' = 1 := by
    by_contra ne
    have vanishes : θ / 2 ≤ (spaces F d ρ).pr fun ω => ∀ x ∈ ω.1, ∀ y ∈ ω.2, x ᵥ* (Z * Z' - 1) ⬝ᵥ y = 0 := by
      refine popular.trans ((Law.ex_mono _ fun ω => ?_).trans_eq (Law.pr_eq _ _).symm)
      split_ifs with zero
      · exact Law.pr_le_one _ _
      refine (Law.pr_eq_zero _ fun _ ⟨z, _, same⟩ => zero fun x hx y hy => ?_).le
      obtain ⟨rows, columns⟩ := pieces ω z same
      rw [vecMul_sub, vecMul_one, sub_dotProduct, ← vecMul_vecMul, ← dotProduct_mulVec, rows x hx, columns y hy,
        dotProduct_mulVec, vecMul_vecMul, Units.mul_inv, vecMul_one, sub_self]
    have bound := vanishes.trans (pr_form_eq_zero_le (by omega) (sub_ne_zero.2 ne))
    have power : (0 : ℝ) < card F ^ ρ := pow_pos (Nat.cast_pos.2 Fintype.card_pos) ρ
    rw [div_le_iff₀ (by positivity)] at wide
    rw [← add_div, le_div_iff₀ power] at bound
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 possible) (mul_pos power share).le]
  let z : GL (Fin d) F := ⟨Z, Z', inverse, mul_eq_one_comm.1 inverse⟩
  have tuple : (fun i => (P i).l z) = t := funext fun i => by
    induction i using Fin.addCases <;> simp only [P, Fin.addCases_left, Fin.addCases_right] <;> rfl
  exact unlisted z ((Set.Finite.mem_toFinset _).2 (show _ ∈ popularTuples P Φ θ from tuple ▸ popular)) (pieces ω' u agrees)

/-- There are at least `2 ^ (2 d)` positions. -/
theorem two_mul_le_logb_card (three : 3 ≤ d) : ((d + d : ℕ) : ℝ) ≤ Real.logb 2 (Nat.card (GL (Fin d) F)) := by
  have two : 2 ≤ card F := Fintype.one_lt_card
  have factor (i : Fin d) : 2 ^ 2 ≤ card F ^ d - card F ^ i.val := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have := Nat.pow_le_pow_right Fintype.card_pos (show i.val ≤ e by omega) (n := card F)
    have := (Nat.pow_le_pow_left two 2).trans (Nat.pow_le_pow_right Fintype.card_pos (show 2 ≤ e by omega))
    have := Nat.mul_le_mul_left (card F ^ e) two
    rw [pow_succ (card F)]
    omega
  have count : 2 ^ (d + d) ≤ Nat.card (GL (Fin d) F) := by
    rw [card_GL_field, ← two_mul, pow_mul]
    simpa using Finset.pow_card_le_prod .univ _ _ fun i _ => factor i
  rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 Nat.card_pos), Real.rpow_natCast]
  exact_mod_cast count

/-! ## (Universality) -/

theorem subspaces_eq_between (k : ℕ) : subspaces F d k = between ⊥ ⊤ (d - k) := by
  rw [subspaces, ← unif_cond_eq_law, between]
  simp

/-- A change of basis keeps a subspace uniform. -/
theorem between_map (e : (Fin d → F) ≃ₗ[F] Fin d → F) :
    (between ⊥ ⊤ ρ).map (Submodule.map e.toLinearMap) = between ⊥ ⊤ ρ := by
  have uniform : (unif (Submodule F (Fin d → F))).map (Submodule.map e.toLinearMap) = unif _ :=
    law_bijective (Submodule.orderIsoMapComap e).bijective
  rw [between]
  conv_rhs => rw [← uniform, Law.cond_map]
  simp only [bot_le, le_top, true_and, LinearEquiv.finrank_map_eq]

/-- The special linear group multiplies a position from the right. -/
scoped instance : MulAction SL(d, F)ᵐᵒᵖ (GL (Fin d) F) := .compHom _ (MonoidHom.op toGL)

theorem smul_eq (z : GL (Fin d) F) (v : SL(d, F)) : z <• v = z * toGL v := rfl

variable (F d) in
/-- The thin subgroups of `SL_d` (Definition 8.1). -/
def thinSubgroups : Set (Subgroup SL(d, F)) := {H | ∃ N : ℕ, (N : ℝ) ≤ card F ^ (4 * d / 5 : ℝ) ∧ IsThin (H.map toGL) N}

theorem bot_mem_thinSubgroups : ⊥ ∈ thinSubgroups F d :=
  ⟨0, by simpa using by positivity, ∅, by simp, fun _ _ frame =>
    (frame.not_isSolvable (by rw [Subgroup.map_bot]; infer_instance)).elim⟩

/-- **(Universality),** from Lemma 8.4. -/
theorem pr_collides_le {k : ℕ} (pos : 1 ≤ k) (wide : 120 * k ≤ d) {H : Subgroup SL(d, F)} (thin : H ∈ thinSubgroups F d)
    (v₀ : SL(d, F)) (z z' : GL (Fin d) F) :
    ((spaces F d (d - k)).pr fun ω => ∃ h ∈ H, sameCoset ω (z <• (h * v₀)) z' ∧ z <• (h * v₀) ≠ z') ≤ 9 / card F ^ k := by
  obtain ⟨N, small, thin⟩ := thin
  have rare := thin.pr_subspaces_meet_le small (toGL v₀ * z'⁻¹ * z) pos wide
  let rows : (Fin d → F) ≃ₗ[F] Fin d → F := .ofLinear z.val.vecMulLinear z⁻¹.val.vecMulLinear
    (LinearMap.ext fun x => by simp) (LinearMap.ext fun x => by simp)
  let columns : (Fin d → F) ≃ₗ[F] Fin d → F := .ofLinear z⁻¹.val.mulVecLin z.val.mulVecLin
    (LinearMap.ext fun x => by simp) (LinearMap.ext fun x => by simp)
  rw [subspaces_eq_between] at rare
  nth_rw 1 [← between_map rows] at rare
  nth_rw 2 [← between_map columns] at rare
  rw [Law.map_prod_map, Law.pr_map] at rare
  refine le_trans (Law.pr_mono _ ?_) rare
  rintro ⟨B, C⟩ ⟨h, mem, ⟨left, right⟩, ne⟩
  rw [smul_eq, map_mul] at left right ne
  refine ⟨toGL h, ⟨h, mem, rfl⟩, fun one => ne ?_, ?_, ?_⟩
  · have := congrArg (z * · * z⁻¹ * z') one
    simpa [mul_assoc] using this
  · rintro _ ⟨x, hx, rfl⟩
    have := congrArg (· ᵥ* (z'⁻¹ * z).val) (left x hx)
    simp only [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left] at this
    change x ᵥ* z.val ᵥ* _ = 0
    rw [vecMul_sub, vecMul_one, vecMul_vecMul, ← Units.val_mul, sub_eq_zero, ← this]
    simp only [mul_assoc]
  · rintro _ ⟨y, hy, rfl⟩
    have := congrArg ((toGL h * toGL v₀).val *ᵥ ·) (right y hy)
    simp only [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev z, mul_inv_cancel_left] at this
    change _ *ᵥ z⁻¹.val *ᵥ y = 0
    rw [sub_mulVec, one_mulVec, mulVec_mulVec, ← Units.val_mul, sub_eq_zero, this]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

/-! ## The tower -/

/-- The codimensions: `k_J = g_J + 1` and `k_(j-1) = k_j + g_j`. -/
def codim (c Q J j : ℕ) : ℕ := gap c Q J + 1 + ∑ i ∈ Finset.Ioc j J, gap c Q i

theorem codim_add_gap_le {c Q J j j' : ℕ} (lt : j < j') (le : j' ≤ J) : codim c Q J j' + gap c Q j' ≤ codim c Q J j := by
  rw [codim, codim, add_assoc, add_comm _ (gap c Q j'), ← Finset.sum_insert (by simp)]
  refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun i mem => ?_) _
  simp only [Finset.mem_insert, Finset.mem_Ioc] at mem ⊢
  omega

theorem codim_le {c Q J j : ℕ} (one : 1 ≤ j) : codim c Q J j ≤ codim c Q J 1 :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_left one)) _

/-- **The descriptors of Section 8.1 form a tower,** if the largest codimension is at most `d / 120`. -/
theorem isTower_twoSided {c J : ℕ} (large : 100 ≤ c) (height : 2 ≤ J) (wide : 120 * codim c (card F) J 1 ≤ d) :
    IsTower (2 * 10 ^ 4) c (thinSubgroups F d) J sameCoset (fun j => spaces F d (d - codim c (card F) J j))
      fun j _ ω' => ω'.within (d - codim c (card F) J j) := by
  have two : 2 ≤ card F := Fintype.one_lt_card
  have top (j : ℕ) : gap c (card F) J + 1 ≤ codim c (card F) J j := Nat.le_add_right _ _
  have first := top 1
  have tiny {j g : ℕ} (le : j ≤ J) (hg : gap c (card F) J ≤ g) {t : ℝ} (ht : t ≤ 64) : t / card F ^ g ≤ errorAt c j :=
    (div_le_div_of_nonneg_right ht (by positivity)).trans ((div_pow_le_errorAt two hg).trans (errorAt_anti le))
  have many {j : ℕ} (one : 1 ≤ j) (le : j ≤ J) : (card F : ℝ) ^ 2 / errorAt c j ≤ card F ^ (d - codim c (card F) J j) := by
    have := codim_le (c := c) (Q := card F) (J := J) one
    exact (div_le_div_of_nonneg_left (by positivity) errorAt_pos (errorAt_anti le)).trans (sq_div_errorAt_le two (by omega))
  have apart {j j' : ℕ} (one : 1 ≤ j) (lt : j < j') (le : j' ≤ J) :
      d - codim c (card F) J j + gap c (card F) j' ≤ d - codim c (card F) J j' := by
    have := codim_le (c := c) (Q := card F) (J := J) one
    have := codim_add_gap_le (c := c) (Q := card F) lt le
    omega
  have error (j : ℕ) : 10 * (4 / (card F : ℝ) ^ gap c (card F) j) ≤ errorAt c j :=
    le_trans (by rw [← mul_div_assoc]; gcongr; norm_num) (div_pow_le_errorAt two le_rfl)
  refine ⟨height, bot_mem_thinSubgroups, fun ω z z' v same => ⟨fun x hx => ?_, fun y hy => ?_⟩,
    fun j j' one lt le => coupled_spaces (Nat.le_of_add_right_le (apart one lt le)) (Nat.sub_le _ _),
    fun i one le H thin v₀ z z' => ?_, fun j j' one lt le ω' mem z z' distinct => ?_,
    fun j j' one lt le => (correlation_spaces (apart one lt le) (Nat.sub_le _ _)).mono (error j'),
    fun j j' one lt le θ share Φ => ?_⟩
  · simp only [smul_eq, Units.val_mul, ← vecMul_vecMul, same.1 x hx]
  · simp only [smul_eq, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, same.2 y hy]
  · have := codim_le (c := c) (Q := card F) (J := J) one
    have := top i
    exact (pr_collides_le (by omega) (by omega) thin v₀ z z').trans (tiny le (by omega) (by norm_num))
  · have := codim_le (c := c) (Q := card F) (J := J) one
    exact (pr_sameCoset_le (Nat.le_of_add_right_le (apart one lt le)) (Nat.sub_le _ _) mem distinct).trans
      (tiny (by omega) (by omega) (by norm_num))
  · have := codim_le (c := c) (Q := card F) (J := J) one
    have pos : 0 < θ := lt_of_lt_of_le (by positivity) share
    have wide' := div_sq_le_of_share large share <| le_trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (Nat.one_le_cast.2 Fintype.card_pos)) errorAt_pos.le) (many one (by omega))
    obtain ⟨Λ, few, rare⟩ := shortList_spaces (by omega) (apart one lt le) (Nat.sub_le _ _) (many one (by omega))
      (many (by omega) le) (error j') ⟨errorAt_pos, errorAt_le_one⟩ pos wide' Φ
    refine ⟨Λ, few.trans (by gcongr; norm_num), rare.trans ?_⟩
    have := errorAt_pos (c := c) (j := j')
    gcongr
    exact two_mul_le_logb_card (by omega)

/-! ## The bounds for hardness

The group `K` is the class of the identity. -/

theorem sameCoset_one_of_rank_one {ω : Spaces F d} {γ : GL (Fin d) F} {u w : Fin d → F} (form : γ.val = 1 + vecMulVec u w)
    (column : u ∈ ω.1.perp) (row : w ∈ ω.2.perp) : sameCoset ω γ 1 := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [form, vecMul_add, vecMul_vecMulVec, Submodule.mem_perp.1 column x hx, zero_smul, add_zero, Units.val_one]
  · have fixes : γ.val *ᵥ y = y := by
      rw [form, add_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_comm, Submodule.mem_perp.1 row y hy]
      simp
    conv_lhs => rw [← fixes, mulVec_mulVec, Units.inv_mul]
    simp

theorem exists_mem_perp {k : ℕ} (pos : 1 ≤ k) (le : k ≤ d) {B : Submodule F (Fin d → F)} (dimension : finrank F B = d - k) :
    ∃ u ∈ B.perp, u ≠ 0 := B.perp.exists_mem_ne_zero_of_ne_bot fun bot => by
  have := B.finrank_add_finrank_perp
  rw [bot, finrank_bot, Fintype.card_fin] at this
  omega

/-- In codimension `k`, the group `K` has at least `Q ^ (k - 1)` members of determinant 1. -/
theorem le_card_special {k : ℕ} (pos : 1 ≤ k) (le : k ≤ d) {ω : Spaces F d} (mem : ω ∈ (spaces F d (d - k)).support) :
    card F ^ (k - 1) ≤ Nat.card {γ : SL(d, F) // sameCoset ω (toGL γ) 1} := by
  obtain ⟨rows, columns⟩ := finrank_of_mem_spaces (Nat.sub_le _ _) mem
  obtain ⟨u, column, ne⟩ := exists_mem_perp pos le rows
  let W := (ω.2 ⊔ Submodule.span F {u}).perp
  have orthogonal (w : W) : w.1 ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans
    (Submodule.mem_perp.1 w.2 u (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)))
  have row (w : W) : w.1 ∈ ω.2.perp := Submodule.mem_perp.2 fun y hy => Submodule.mem_perp.1 w.2 y (Submodule.mem_sup_left hy)
  let transvection (w : W) : {γ : SL(d, F) // sameCoset ω (toGL γ) 1} :=
    ⟨⟨1 + vecMulVec u w.1, by simp [det_one_add_vecMulVec, orthogonal]⟩, sameCoset_one_of_rank_one rfl column (row w)⟩
  calc card F ^ (k - 1) ≤ Nat.card W := by
        have := (ω.2 ⊔ Submodule.span F {u}).finrank_add_finrank_perp
        have := Submodule.finrank_add_le_finrank_add_finrank ω.2 (Submodule.span F {u})
        rw [finrank_span_singleton ne, Fintype.card_fin] at *
        rw [natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
        exact Nat.pow_le_pow_right Fintype.card_pos (by change _ ≤ finrank F (Submodule.perp _); omega)
    _ ≤ _ := Nat.card_le_card_of_injective transvection fun w w' eq => by
        have same : vecMulVec u w.1 = vecMulVec u w'.1 := add_left_cancel (a := 1) (congrArg (·.1.1) eq)
        rw [← sub_eq_zero, ← vecMulVec_sub, vecMulVec_eq_zero, sub_eq_zero] at same
        exact Subtype.ext (same.resolve_left ne)

/-- It has every determinant, so that `K SL_d = GL_d`, except with probability `Q ^ (-k)`. -/
theorem pr_lacks_determinant_le {k : ℕ} (pos : 1 ≤ k) (le : k ≤ d) :
    ((spaces F d (d - k)).pr fun ω => ¬∀ t : F, t ≠ 0 → ∃ γ, sameCoset ω γ 1 ∧ γ.val.det = t) ≤ 1 / card F ^ k := by
  rw [spaces, Spaces.within, Law.pr_prod]
  refine Law.ex_le_const_support _ fun B mem => ?_
  obtain ⟨u, column, ne⟩ := exists_mem_perp pos le (finrank_of_mem_support (by simp) (Nat.sub_le _ _) mem).2
  refine le_trans (b := (between ⊥ ⊤ (d - k)).pr (u ∈ ·)) (Law.pr_mono _ fun C missing => by_contra fun outside => ?_) ?_
  · obtain ⟨w, row, dot⟩ : ∃ w ∈ C.perp, w ⬝ᵥ u ≠ 0 := by
      by_contra! orthogonal
      exact outside (C.perp_perp ▸ Submodule.mem_perp.2 orthogonal)
    refine missing fun t nonzero => ?_
    have det : (1 + vecMulVec u (((t - 1) / w ⬝ᵥ u) • w)).det = t := by
      rw [det_one_add_vecMulVec, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ dot, add_sub_cancel]
    exact ⟨.mkOfDetNeZero _ (det.trans_ne nonzero), sameCoset_one_of_rank_one rfl column (C.perp.smul_mem _ row), det⟩
  · have one : (1 : ℝ) < card F := by exact_mod_cast Fintype.one_lt_card
    rw [pr_mem_between Submodule.mem_top ne (by simp), finrank_top_eq,
      div_le_div_iff₀ (sub_pos.2 (one_lt_pow₀ one (by omega))) (by positivity), sub_mul, ← pow_add, Nat.sub_add_cancel le]
    linarith [one_le_pow₀ (n := k) one.le]

end OneWayActions.Printed
