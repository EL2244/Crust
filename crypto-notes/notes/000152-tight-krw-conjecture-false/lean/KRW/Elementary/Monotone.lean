import KRW.Statements
import KRW.Elementary.Function
import KRW.Elementary.HardTable
import KRW.Elementary.ExpanderCodes
import KRW.Elementary.Strong

/-!
# The monotone example (Theorem B.1)

With a fixed table, one trial has depth `log k`, the function has depth `2 log k`, and its composition with itself has depth only
`3 log k`, all up to constants.
-/

noncomputable section

namespace KRW.Elementary

open Complexity

variable {K ι : Type} [Fintype K] {q r ℓ d : ℕ} (S : Design K q r) (T : K → K → F2)

/-- The selecting bits, and two wires for each bit of the codeword. -/
abbrev Wire (K : Type) : Type := K ⊕ K × F2

open Classical in
/-- The function `g_T⁺`. -/
def monotoneFn : BoolFn (Wire K) := fun x => S.Differs T (fun i => x (.inl i)) fun j b => x (.inr (j, b))

/-- Its trial at a coordinate. -/
def monotoneTrial (x : Wire K → Bool) : K → Prop := S.DiffersAt T (fun i => x (.inl i)) fun j b => x (.inr (j, b))

theorem monotoneFn_asks (i : K) {w : K → F2} (hw : S.IsCodeword w) : ∃ x, ∀ T, monotoneFn S T x = true ↔ w ≠ T i := by
  classical
  refine ⟨Sum.elim (· = i) fun v => w v.1 = v.2, fun T => ?_⟩
  simp only [monotoneFn, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, Design.differs_word, hw, true_and, exists_eq_left]

theorem HasFormula.monotone {f : BoolFn ι} (h : HasFormula true d (f · = true)) : Monotone f := by
  obtain ⟨F, mF, -, hF⟩ := h
  refine fun x y le => Bool.le_iff_imp.2 fun hx => (hF y).1 ?_
  replace hx := (hF x).2 hx
  replace mF := mF rfl
  have le (i : ι) := Bool.le_iff_imp.1 (le i)
  clear hF
  induction F <;> grind [DeMorganFormula.eval, DeMorganFormula.IsMonotone]

variable {S T} (hK : Fintype.card K ≤ 2 ^ ℓ) (rows : ∀ i, S.IsCodeword (T i))

include rows in
theorem oneSided_monotoneFn (x : Wire K → Bool) : OneSided q (monotoneFn S T x = true) (monotoneTrial S T x) := by
  simp only [monotoneFn, decide_eq_true_eq]
  exact S.oneSided_differs rows

include hK

theorem hasFormula_monotoneTrial (e : Wire K → ι) (j : K) :
    HasFormula true (ℓ + overhead q r) fun x => monotoneTrial S T (fun v => x (e v)) j :=
  (S.hasFormula_differsAt (T := fun _ => T) hK (fun _ _ _ => .const _) (fun _ => .var _) (fun _ _ => .var _) j).mono (by omega)

include rows

theorem hasFormula_monotoneFn (e : Wire K → ι) :
    HasFormula true (ℓ + overhead q r + ℓ) fun x => monotoneFn S T (fun v => x (e v)) = true :=
  (HasFormula.any hK (hasFormula_monotoneTrial hK e)).congr fun _ => (oneSided_monotoneFn rows _).exists_iff

/-- Behind the selecting bits, only trials of the inner function are computed. Behind the codeword it is computed in full. -/
theorem hasFormula_monotoneFn_comp (e : Wire K → Wire K → ι) :
    HasFormula true (3 * ℓ + 2 * overhead q r) fun x => (monotoneFn S T fun u => monotoneFn S T fun v => x (e u v)) = true := by
  have shared := S.hasFormula_shared (T := fun _ => T) hK (fun _ _ _ => (HasFormula.const _).mono (Nat.zero_le _))
    (fun i => hasFormula_monotoneTrial (S := S) (T := T) hK (e (.inl i)))
    fun j b => hasFormula_monotoneFn hK rows (e (.inr (j, b)))
  refine (shared.mono (by omega)).congr fun x => ?_
  classical
  exact (S.shared_iff rows fun i => oneSided_monotoneFn rows _).trans decide_eq_true_iff.symm

end KRW.Elementary

namespace KRW

open Complexity Communication Filter Elementary

theorem elementary_example : ElementaryExample := by
  obtain ⟨q, r, S, -⟩ := exists_designs
  have hq : 0 < q := two_pos.trans_le (S 0).two_le
  obtain ⟨c, hc, hard⟩ := exists_hard_table hq
  refine ⟨c, hc, 3 + 2 * overhead q r, ?_⟩
  filter_upwards [hard, eventually_ge_atTop (6 * q)] with n hard large
  have fits := card_coordinate_le q n
  obtain ⟨e⟩ : Nonempty (Wire (Coordinate q n) ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_prod _ F2, ZMod.card, Fintype.card_fin]
    omega)
  obtain ⟨T, rows, lower⟩ := hard (S n) (fun T (x : Fin n → Bool) => monotoneFn (S n) T fun v => x (e v))
    (le_card_coordinate hq large) (by simp) fun i w hw => by
      obtain ⟨x, hx⟩ := monotoneFn_asks (S n) i hw
      exact ⟨Function.extend e x default, by simpa only [e.injective.extend_apply] using hx⟩
  have hK : Fintype.card (Coordinate q n) ≤ 2 ^ ⌈lg n⌉₊ := le_two_pow_ceil (lg_mono (by omega))
  obtain ⟨F, monotone, depth, hF⟩ := hasFormula_monotoneFn_comp hK rows fun u v => (e u, e v)
  let g : BoolFn (Fin n) := fun x => monotoneFn (S n) T fun v => x (e v)
  have hg : Monotone g := (hasFormula_monotoneFn hK rows e).monotone
  have computes : F.eval = g ⋄ g := funext fun x => Bool.eq_iff_iff.2 (hF x)
  have shallow : (F.depth : ℝ) ≤ 3 * lg n + (3 + 2 * overhead q r) := by
    have : (F.depth : ℝ) ≤ 3 * ⌈lg n⌉₊ + 2 * overhead q r := by exact_mod_cast depth
    linarith only [this, Nat.ceil_lt_add_one (lg_nonneg n)]
  have : NeZero n := ⟨by omega⟩
  obtain ⟨π, solves, cost⟩ := exists_strong_protocol hg (monotone rfl) computes
  exact ⟨g, hg, lower, ⟨F, monotone rfl, computes, shallow⟩, π, solves, (Nat.cast_le.2 cost).trans shallow⟩

/-- So a loss of `c log(mn) + O(1)` with `c < 1/2` is not enough for formulas with XOR gates, for monotone formulas or for the strong
composition. In each of them, `g` costs at least the logarithm of the size of some formula `B` over the full binary basis. -/
theorem elementary_example_refutes {c : ℝ} (hc : c < 1 / 2) (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ g : BoolFn (Fin n), Monotone g ∧
    ∃ (F : DeMorganFormula (Fin n × Fin n)) (π : Protocol _ _ _), F.IsMonotone ∧ F.eval = g ⋄ g ∧
      π.Solves (StrongComposition g g) ∧ ∀ B : BinaryFormula (Fin n), B.eval = g →
        max F.depth π.cost < lg B.size + lg B.size - (c * lg (n * n) + C) := by
  obtain ⟨a, ha, A, h⟩ := elementary_example
  obtain ⟨δ, hδ, gap⟩ : ∃ δ > (0 : ℝ), 3 * δ = 1 - 2 * c := ⟨(1 - 2 * c) / 3, by linarith, by ring⟩
  filter_upwards [h, eventually_lg_le_rpow hδ ha 1, eventually_le_lg ((A + C + 1) / δ), eventually_ge_atTop 2]
    with n ⟨g, hg, lower, ⟨F, monotone, eval, depth⟩, π, solves, cost⟩ small large hn
  refine ⟨g, hg, F, π, monotone, eval, solves, fun B hB => ?_⟩
  have n0 : (0 : ℝ) < n := by positivity
  have size : (n : ℝ) ^ (2 - δ) ≤ B.size := by
    refine le_trans ?_ (lower B hB)
    rw [Real.rpow_sub n0, Real.rpow_two, div_le_div_iff₀ (by positivity) (by linarith [one_le_lg hn])]
    nlinarith [sq_nonneg (n : ℝ)]
  have log : (2 - δ) * lg n ≤ lg B.size :=
    (Real.logb_rpow_eq_mul_logb_of_pos n0).ge.trans (Real.logb_le_logb_of_le one_lt_two (by positivity) size)
  rw [div_le_iff₀ hδ] at large
  rw [lg_mul (by omega) (by omega), Nat.cast_max, max_lt_iff]
  constructor <;> nlinarith [congrArg (· * lg n) gap]

end KRW
