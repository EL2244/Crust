import EKEX.Inverter.Coin
import EKEX.Inverter.BadPairs
import EkexMemory.Fingerprint.Codes

/-! # Looking for the image of one coordinate

For each candidate the distinguisher gives a coin, which almost never shows `true` for the right candidate. We search for that coin,
check what we have found, and try a few times. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Geometry Masks
open Equiv (Perm)
set_option exponentiation.threshold 3000
variable {G : GateSet} {p N c : ℕ} [Modulus p] {I : Type} [Coordinates I] {T y : ℝ}

theorem exp_le_seventh (A : ℕ) : Real.exp (-2 * A) ≤ 1 / 7 ^ A := by
  have seven : 7 ≤ Real.exp 2 := by
    rw [← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, inv_eq_one_div]
  gcongr

/-- In `r` tries the right candidate is missed with probability about `0.4 ^ r`, and a wrong one is named with probability `3 / 7 ^ A`. -/
theorem exists_locate {α : Type} [Bits α] {coin : LongHash → α × Fin c → Law Bool} {a : ℝ} {A : ℕ} (runs : Quantum G coin T)
    (large : 2 ^ 135 ≤ T) (small : T ≤ 2 ^ 400) (audible : 1 / 2 ^ 400 ≤ a) (a1 : a ≤ 1) (many : 256 ≤ c) (short : c ≤ 2 ^ 14) (A1 : 1 ≤ A)
    (A100 : A ≤ 100) (length : len α ≤ 2 ^ 40) (r : ℕ) :
    ∃ K : LongHash → α → Law (Option (Fin c)), Quantum G K (r * ((2.2 * √c + 14.01 + 1.01 * A) * (T / a)) + 2 ^ 112) ∧
      ∀ H x l, (coin H (x, l)).mass true ≤ (a / 2 ^ 30) ^ 2 → (∀ j ≠ l, a ^ 2 ≤ (coin H (x, j)).mass true) → ∀ F : Option (Fin c) → Prop,
        ¬F (some l) → (K H x).pr F ≤ 0.40001 ^ r * (Law.pure none).pr F + (1 - 0.40001 ^ r) * (3 / 7 ^ A) := by
  classical
  obtain ⟨seek, seeks, finds⟩ := runs.seek (by linarith) small audible a1 many short
  obtain ⟨check, checks, tells⟩ := runs.filter (A := A) (by linarith) small audible a1 (mod_cast A1) (mod_cast A100)
  induction r with
  | zero =>
    exact ⟨fun _ _ => .pure none, (Samples.quantum (s := 2 ^ 100) (by circuit) (by circuit)).mono (by norm_num), by simp⟩
  | succ r ih =>
    obtain ⟨K, quantum, right⟩ := ih
    have rest := quantum.call (s := 2 ^ 100) (before := fun z : (α × Fin c) × Bool => z.1.1)
      (after := fun z => if z.1.2 = true then some z.1.1.2 else z.2) (by circuit) (by circuit) (by circuit)
    refine ⟨_, (seeks.bind (checks.bind rest)).mono ?_, fun H x l quiet loud F hF => ?_⟩
    · have : T ≤ T / a := le_div_self (by linarith) (lt_of_lt_of_le (by positivity) audible) a1
      push_cast
      linear_combination 8.01 * this + 0.01 * large
    have right := right H x l quiet loud F hF
    have found := finds H x l quiet loud
    have m0 := (K H x).pr_nonneg F
    have w0 : (0 : ℝ) ≤ 1 / 7 ^ A := by positivity
    rw [Law.pr_bind]
    refine (Law.ex_mono _ (ψ := fun j => if j = l then (K H x).pr F / 2 ^ 40 else 4 * (1 / 7 ^ A) + (K H x).pr F) fun j => ?_).trans ?_
    · have split (μ : Law Bool) (φ : Bool → ℝ) : μ.ex φ = μ.mass true * φ true + (1 - μ.mass true) * φ false :=
        (μ.ex_congr fun b => by cases b <;> rfl).trans (μ.ex_ite (· = true) (φ true) (φ false))
      rw [Law.pr_bind, split]
      simp only [ite_true, Bool.false_eq_true, ite_false, Law.map_id, Law.map_const]
      split_ifs with e
      · subst e
        rw [Law.pr_pure, ite_eq_right hF]
        linarith [mul_le_mul_of_nonneg_right ((tells H _).1 quiet) m0]
      · linarith [(tells H _).2 (loud j e), exp_le_seventh A, mul_nonneg ((check H (x, j)).mass_nonneg true) m0,
          mul_le_of_le_one_right ((check H (x, j)).mass_nonneg true) ((Law.pure (some j)).pr_le_one F)]
    · rw [Law.ex_ite, ← Law.mass_def, pow_succ _ r]
      rw [← mul_one_div 3] at right ⊢
      linarith [mul_le_mul_of_nonneg_right found m0, mul_le_mul_of_nonneg_right found w0]

/-! ## The coin -/

/-- A numbering of the coordinates in which the `c` unmarked ones come first. -/
structure Numbering (A : Finset I) (N c : ℕ) : Type where
  equiv : I ≃ Fin N
  le : c ≤ N
  marked : ∀ i, i ∈ A ↔ ¬equiv i < c

namespace Numbering
variable {A : Finset I} (e : Numbering A N c) {f : Pointed p I → Pointed p I → ℝ}

theorem nonempty (size : Fintype.card I = N) (count : A.card + c = N) : Nonempty (Numbering A N c) := by
  have e := Fintype.equivFinOfCardEq size
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_map_finset_eq (Aᶜ.map e.toEmbedding)
    (Finset.univ.map (Fin.castLEEmb (by omega : c ≤ N))) (by simp [Finset.card_compl]; omega)
  refine ⟨e.trans σ, by omega, fun i => iff_not_comm.1 ?_⟩
  rw [← Finset.mem_compl, ← Finset.mem_map' e.toEmbedding, ← Finset.mem_map' σ.toEmbedding, h, Finset.mem_map]
  exact ⟨fun lt => ⟨⟨_, lt⟩, by simp, rfl⟩, fun ⟨k, _, h⟩ => lt_of_eq_of_lt (congrArg Fin.val h.symm) k.2⟩

/-- The unmarked coordinate with the number `o`. -/
def point (o : Fin c) : I := e.equiv.symm (o.castLE e.le)

theorem point_free (o : Fin c) : e.point o ∉ A := by simp [point, e.marked]

theorem point_injective : e.point.Injective := e.equiv.symm.injective.comp (Fin.castLE_injective e.le)

/-- A permutation of the numbers, as one of the coordinates. -/
def perm (π : Perm (Fin N)) : Perm I := (e.equiv.trans π).trans e.equiv.symm

theorem restrict_perm (Y : Code p (Fin N)) (π : Perm (Fin N)) : (Y.restrict π).restrict e.equiv = (Y.restrict e.equiv).restrict (e.perm π) := by
  rw [restrict_twice, restrict_twice]; exact congrArg _ (funext fun i => by simp [perm])

theorem perm_point (g : Perm (Fin c)) (o : Fin c) : e.perm (widen e.le g) (e.point o) = e.point (g o) := by simp [perm, point, widen_low]

theorem perm_marked (g : Perm (Fin c)) : ∀ i ∈ A, e.perm (widen e.le g) i = i :=
  fun i h => e.equiv.symm_apply_eq.2 (widen_high _ _ ((e.marked i).1 h))

/-- How well the distinguisher tells the coordinates `o` and `o'` of `Y` apart, in the mean over the isometries of the marked coordinates. -/
def contrast (f : Pointed p I → Pointed p I → ℝ) (Y : Code p (Fin N)) (o o' : Fin c) : ℝ :=
  averageOn A (fun U => gap f (e.point o) (e.point o') U ^ 2) (Y.restrict e.equiv)

theorem contrast_restrict {O : Observers} (d : O.Distinguisher T A f) {π : Perm (Fin N)} {g : Perm (Fin c)}
    (h : ∀ i, π (i.castLE e.le) = (g i).castLE e.le) (Y : Code p (Fin N)) (o o' : Fin c) :
    e.contrast f (Y.restrict π) o o' = e.contrast f Y (g o) (g o') := by
  have fixes : Fixes (space p A).dual (.ofPerm (e.perm ((widen e.le g)⁻¹ * π))) := dual_space (p := p) A ▸ fixes_ofPerm fun i out =>
    have low : e.equiv i < c := not_not.1 (mt (e.marked i).2 (Finset.mem_compl.1 out))
    e.equiv.symm_apply_eq.2 ((widen e.le g).symm_apply_eq.2 ((h ⟨_, low⟩).trans (widen_low _ _ _).symm))
  rw [← mul_inv_cancel_left (widen e.le g) π, ← Masks.restrict_mul, contrast, restrict_perm]
  refine (invariant_average _ _ _ fixes _).trans ?_
  rw [restrict_perm]
  refine (averageOn_restrict (e.perm_marked g) _ _).trans ?_
  simp only [d.gap_restrict (e.perm_marked g) (e.point_free o) (e.point_free o'), perm_point, contrast]

/-- Both codes, turned by the same isometry, with the coordinate and the candidate for its image. -/
def turned (x : ((Code p (Fin N) × Code p (Fin N)) × Fin c) × Fin c) (γ : Isom p I) : Pointed p I × Pointed p I :=
  (⟨γ • x.1.1.1.restrict e.equiv, e.point x.1.2⟩, ⟨γ • x.1.1.2.restrict e.equiv, e.point x.2⟩)

theorem difference_turned {O : Observers} (d : O.Distinguisher T A f) {γ : Isom p I} (within : Fixes (space p A).dual γ) (Y : Code p (Fin N))
    (g : Perm (Fin c)) (o j : Fin c) : letI z := e.turned (((Y, Y.restrict ⇑(widen e.le g)⁻¹), o), g j) γ
    f z.1 z.1 - f z.1 z.2 = gap f (e.point o) (e.point j) (γ • Y.restrict e.equiv) := by
  simp only [turned, ← map_inv, restrict_perm, Inverter.smul_restrict within (e.perm_marked g⁻¹), gap]
  rw [← d.right _ _ ⟨γ • Y.restrict e.equiv, e.point j⟩ (e.perm_marked g⁻¹) (e.point_free j), Pointed.permute,
    show (e.perm (widen e.le g⁻¹))⁻¹ (e.point j) = e.point (g j) from
      (Equiv.symm_apply_eq _).2 (by rw [perm_point]; exact congrArg _ (g.symm_apply_apply j).symm)]

/-- The coin is quiet for the true image, and loud for every other candidate with a contrast of at least `y²`. -/
theorem exists_coin (d : (observers G).Distinguisher T A f) (short : N ≤ 2 ^ 14) (large : 2 ^ 135 ≤ T) (audible : T / 2 ^ 398 ≤ y) :
    ∃ coin : LongHash → ((Code p (Fin N) × Code p (Fin N)) × Fin c) × Fin c → Law Bool, Quantum G coin (2.002 * T) ∧ Mostly fun H =>
      ∀ Y g o j, letI heads := (coin H (((Y, Y.restrict ⇑(widen e.le g)⁻¹), o), g j)).mass true
        (j = o → heads ≤ (0.4999 * y / 2 ^ 30) ^ 2) ∧ (y ^ 2 ≤ e.contrast f Y o j → (0.4999 * y) ^ 2 ≤ heads) := by
  have size : Fintype.card I ≤ 2 ^ 14 := by simpa [Fintype.card_congr e.equiv] using short
  have few := e.le.trans short
  obtain ⟨K, runs, close⟩ := EKEX.exists_coin (Inverter.bias_difference d.bias size) (by unfold overhead; linarith)
  have turning : Quantum G (fun _ x => (isometryOn p A).map (e.turned x)) _ := Samples.quantum (s := 2 ^ 100) (by circuit [turned]) (by circuit)
  refine ⟨_, (turning.andThen runs).mono (by unfold overhead; push_cast; linarith), close.mono fun H close Y g o j => ?_⟩
  have error : (T + overhead) / 2 ^ 430 ≤ 0.4999 * y / 2 ^ 30 := by unfold overhead; linarith
  have near γ (mem : γ ∈ (isometryOn p A).support) := abs_le.1 <| (e.difference_turned d (mem_support_fixing.1 mem) Y g o j ▸
    close (e.turned (((Y, Y.restrict ⇑(widen e.le g)⁻¹), o), g j) γ)).trans error
  rw [Law.mass_bind, Law.ex_map]
  refine ⟨fun same => Law.ex_le_const_support _ fun γ mem => (Real.sqrt_le_iff.1 ?_).2, fun clear => ?_⟩
  · simpa [same, gap] using (near γ mem).2
  have square {m Δ δ : ℝ} (m0 : 0 ≤ m) (h : -δ ≤ √m - |Δ / 2|) : Δ ^ 2 ≤ 4.0004 * m + 40004 * δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (Δ / 2)) (by linarith : _ ≤ √m + δ) 2
    rw [sq_abs] at this
    linarith [sq_nonneg (√m - 10000 * δ), Real.sq_sqrt m0]
  have := clear.trans (Law.ex_mono_support _ fun γ mem => square (Law.mass_nonneg _ _) (near γ mem).1)
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul] at this
  linarith [sq_nonneg y]

end Numbering
end EkexMemory
