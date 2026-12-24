import Vrf.Lattice.Statement.Binding
import Vrf.Lattice.Spec.Params
import Vrf.Math.Ring
/-! # Witnesses and controls for Lemma 2, in degree 1 -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Digest Binding

/-- J serves the bound 8 on c and not the bound 9, since 17 does not divide it. No smaller number serves 8. -/
def Divides : Prop := (∀ c : ℤ, Odd c → |c| < 2 * 8 → c ∣ J) ∧ ¬ (∀ c : ℤ, Odd c → |c| < 2 * 9 → c ∣ J) ∧ ¬ 17 ∣ J ∧
  ∀ j : ℕ, (∀ c : ℤ, Odd c → |c| < 2 * 8 → c ∣ j) → J ∣ j
/-- Two bodies, with the pairs (a, 1) and (b, 0). -/
def two (a b : ℤ) : Decoder 1 1 1 Bool := fun y _ => if y then (a, 1) else (b, 0)
/-- All premises of `Pinned` but the one on J hold with a difference that fits, and the conclusion holds exactly if a - b divides j.
So it holds at a - b = 15 for J, and fails at 17 = 9 + 8 for J and at 3 for j = 1. -/
def NeedsJ : Prop := ∀ (a b : ℤ) (j q : ℕ), Odd (a - b) → let x : ℤ × (Fin 1 → Poly 1 ℤ) := (a - b, 1)
  ¬ Loose (rows := 1) (two a b) q 1 0 ∧ Difference (two a b) x ∧ Fits (rows := 1) q 1 0 0 x ∧
  ((j : ℤ) • x.2 = x.1 • ratio (rows := 1) (two a b) j q 1 0 0 ↔ a - b ∣ j)
/-- One body with the pair (0, 0), and one with (1, z) for each listed vector of bits. -/
def bitsOf {B : Type} (z : B → Fin 11 → Fin 2) : Decoder (2 ^ 0) 11 1 (Option B) :=
  fun y _ => y.elim 0 fun y => (1, fun l => ((z y l).val : ℕ))
/-- At an exception the conclusion of `Pinned` fails. The zero matrix is one, so the matrix must not be chosen. -/
def NeedsTight : Prop := let D := bitsOf ![0, 1]
  Loose (rows := 1) D 1024 1 0 ∧ ∀ j : ℕ, j ≠ 0 →
    ∃ x, Difference D x ∧ Fits (rows := 1) 1024 1 0 0 x ∧ (j : ℤ) • x.2 ≠ x.1 • ratio (rows := 1) D j 1024 1 0 0
/-- `ByLength` for decoders that may read the matrix if `late` holds, with the factor `f` for the number of bodies. -/
def Variant (late : Prop) (f : ℕ → ℝ) : Prop := ∀ (k n rows T q Δ C p : ℕ) [NeZero q] (Body : Type) [Fintype Body]
  (D : (Fin rows → Fin n → Poly (2 ^ k) ℤ) → Decoder (2 ^ k) n T Body) (b : ℝ), (late ∨ ∀ A A', D A = D A') →
  0 ≤ b → 2 * 2 ^ k * Real.exp (-6 * b ^ 2 / 2 ^ k) ≤ 1 / 2 → 1 ≤ C →
  (∀ A y j, |(D A y j).1| ≤ C ∧ ∀ l u, 0 ≤ (D A y j).2 l u ∧ (D A y j).2 l u ≤ p) →
  Core.mass (matrix (2 ^ k) rows n q) {A | Loose (D A) q Δ A} ≤
    T ^ 2 * f (Fintype.card Body) * (2 * (((4 * C - 2) * (2 * Δ + 2 * b * p)) / q) ^ 2 ^ k) ^ rows
/-- **The lemma needs its order and its count.** It fails for three bodies if the decoder reads the matrix, and for a fixed decoder with
2,049 bodies if the factor is dropped. In both cases every matrix is an exception. -/
def NeedsOrder : Prop := (Variant False (· ^ 4) ↔ ByLength) ∧ ¬ Variant True (· ^ 4) ∧ ¬ Variant False fun _ => 1
/-- The premise on b holds at d = 256 and b = 17.5, and fails at b = 17. -/
def Width : Prop := 2 * 2 ^ 8 * Real.exp (-6 * 17.5 ^ 2 / 2 ^ 8) ≤ 1 / 2 ∧ ¬ 2 * 2 ^ 8 * Real.exp (-6 * 17 ^ 2 / 2 ^ 8) ≤ 1 / 2
def BindingClaim : Prop := Divides ∧ NeedsJ ∧ NeedsTight ∧ NeedsOrder ∧ Width

theorem divides : Divides := by
  refine ⟨fun c o l => ?_, fun h => absurd (h 17 (by decide) (by decide)) (by decide), by decide, fun j h => ?_⟩
  · obtain ⟨l, u⟩ := abs_lt.1 l
    interval_cases c <;> first | decide | exact absurd o (by decide)
  · have k (c : ℕ) (o : Odd (c : ℤ)) (l : |(c : ℤ)| < 2 * 8) : c ∣ j := Int.natCast_dvd_natCast.1 (h c o l)
    have := k 5 (by decide) (by decide); have := k 7 (by decide) (by decide); have := k 9 (by decide) (by decide)
    have := k 11 (by decide) (by decide); have := k 13 (by decide) (by decide)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3465) (n := 13) (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 315) (n := 11)
      (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 35) (n := 9) (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 5) (n := 7) (by norm_num) ‹_› ‹_›) ‹_›) ‹_›) ‹_›
theorem fits_zero {d n rows q : ℕ} [NeZero d] (x) : Fits (d := d) (n := n) (rows := rows) q 1 0 0 x :=
  fun _ _ => ⟨0, by simp, by simp⟩
theorem needsJ : NeedsJ := by
  intro a b j q o x
  have both (y) (h : Difference (two a b) y) : y = x ∨ y = -x := by
    obtain ⟨o, u, v, _, rfl⟩ := h
    cases u <;> cases v <;> simp [two, x] at o ⊢
  have dx : Difference (two a b) x := ⟨o, true, false, 0, by simp [two, x]⟩
  have ne : a - b ≠ 0 := fun e => by simp [e] at o
  refine ⟨?_, dx, fits_zero _, ?_⟩
  · rintro ⟨t, y, z, hy, hz, -, -, n⟩
    rcases both y hy with rfl | rfl <;> rcases both z hz with rfl | rfl <;> simp at n
  · have h : ∃ y, Difference (two a b) y ∧ Fits (rows := 1) q 1 0 0 y := ⟨x, dx, fits_zero _⟩
    have one (u v : ℤ) : u • (1 : Fin 1 → Poly 1 ℤ) = v • 1 ↔ u = v :=
      ⟨fun e => by simpa [Vrf.Math.Ring.intCast_apply] using congrArg (· 0 0) e, congrArg (· • _)⟩
    rw [ratio, dif_pos h]
    rcases both _ h.choose_spec.1 with e | e <;> rw [e] <;>
      simp only [x, Prod.fst_neg, Prod.snd_neg, Int.ediv_neg, neg_smul, smul_neg, neg_neg, smul_smul, one] <;>
      exact ⟨fun e => ⟨_, e⟩, fun e => (Int.mul_ediv_cancel' e).symm⟩
theorem diff_bits {B : Type} (z : B → Fin 11 → Fin 2) (y : B) : Difference (bitsOf z) (bitsOf z (some y) 0) :=
  ⟨odd_one, some y, none, 0, (sub_zero _).symm⟩
theorem bits_ne {B : Type} {z : B → Fin 11 → Fin 2} {y y' : B} (h : z y ≠ z y') : (bitsOf z (some y) 0).2 ≠ (bitsOf z (some y') 0).2 :=
  fun e => h (funext fun l => Fin.ext (by simpa [bitsOf, Vrf.Math.Ring.natCast_apply] using congrArg (· l 0) e))
theorem needsTight : NeedsTight := by
  have n := bits_ne (z := ![0, 1]) (y := 0) (y' := 1) (by decide)
  refine ⟨⟨0, _, _, diff_bits _ 0, diff_bits _ 1, fits_zero _, fits_zero _, fun e => n (by simpa [bitsOf] using e.symm)⟩, fun j hj => ?_⟩
  by_contra h
  have k (y : Fin 2) := not_not.1 fun m => h ⟨_, diff_bits ![0, 1] y, fits_zero _, m⟩
  have e := congrArg (· 0 0) ((k 0).trans (k 1).symm)
  simp only [zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Vrf.Math.Ring.intCast_mul_apply] at e
  simp [bitsOf, hj] at e
  exact absurd e (by decide)
def sumRow (A : Fin 1 → Fin 11 → Poly (2 ^ 0) ℤ) (z : Fin 11 → Fin 2) : Poly (2 ^ 0) ℤ := ∑ l, A 0 l * Nat.cast (z l).val
/-- Pigeonhole: two vectors of 11 bits have one product modulo 1024. -/
theorem twins (A : Fin 1 → Fin 11 → Poly (2 ^ 0) ℤ) : ∃ z : Fin 2 → Fin 11 → Fin 2, z 0 ≠ z 1 ∧
    sumRow A (z 0) 0 ≡ sumRow A (z 1) 0 [ZMOD 1024] := by
  obtain ⟨u, v, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z : Fin 11 → Fin 2 => ((sumRow A (z) 0 : ℤ) : ZMod 1024)) (by simp)
  exact ⟨![u, v], n, (ZMod.intCast_eq_intCast_iff _ _ 1024).1 e⟩
theorem loose_bits {B : Type} {z : B → Fin 11 → Fin 2} {y y' : B} {A : Fin 1 → Fin 11 → Poly (2 ^ 0) ℤ} (n : z y ≠ z y')
    (e : sumRow A (z y) 0 ≡ sumRow A (z y') 0 [ZMOD 1024]) :
    Loose (bitsOf z) 1024 1 A := by
  refine ⟨fun _ => -sumRow A (z y), _, _, diff_bits z y, diff_bits z y', fun i k => ⟨0, by simp, ?_⟩,
    fun i k => ⟨0, by simp, ?_⟩, fun e => bits_ne n (by simpa [bitsOf] using e.symm)⟩
  all_goals obtain rfl : i = 0 := Subsingleton.elim _ _
  all_goals obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
  · simp [bitsOf, sumRow]
  · simpa [bitsOf, sumRow, Int.modEq_iff_dvd, sub_eq_add_neg, add_comm] using e.symm
theorem bits_small {B : Type} (z : B → Fin 11 → Fin 2) (y j) :
    |(bitsOf z y j).1| ≤ (1 : ℕ) ∧ ∀ l u, 0 ≤ (bitsOf z y j).2 l u ∧ (bitsOf z y j).2 l u ≤ (1 : ℕ) := by
  cases y with
  | none => simp [bitsOf]
  | some y =>
    refine ⟨by simp [bitsOf], fun l u => ?_⟩
    have := (z y l).2
    simp only [bitsOf, Option.elim, Vrf.Math.Ring.natCast_apply]
    split <;> simp
    omega
theorem half : 2 * 2 ^ 0 * Real.exp (-6 * (1 / 2) ^ 2 / 2 ^ 0) ≤ 1 / 2 := by
  have : 4 ≤ Real.exp (3 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := 3 / 2) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  rw [show (-6 * (1 / 2) ^ 2 / 2 ^ 0 : ℝ) = -(3 / 2) by norm_num, Real.exp_neg]
  have := inv_anti₀ (by norm_num) this
  norm_num at this ⊢; linarith
theorem mass_all {α : Type} (p : PMF α) {T : Set α} (h : ∀ a, a ∈ T) : Core.mass p T = 1 := by
  rw [Core.mass, (p.toOuterMeasure_apply_eq_one_iff T).2 fun a _ => h a, ENNReal.toReal_one]
theorem needsOrder : NeedsOrder := by
  refine ⟨⟨fun h k n rows T q Δ C p _ B _ D b b0 hb hC hD => h k n rows T q Δ C p B (fun _ => D) b (.inr fun _ _ => rfl) b0 hb hC fun _ => hD,
    fun h k n rows T q Δ C p _ B _ D b same b0 hb hC hD => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have e : D = fun _ => D 0 := funext fun A => same.resolve_left id A 0
    rw [e]; exact h k n rows T q Δ C p B (D 0) b b0 hb hC (hD 0)
  · have := h 0 11 1 1 1024 1 1 1 (Option (Fin 2)) (fun A => bitsOf (twins A).choose) (1 / 2) (.inl trivial) (by norm_num) half le_rfl
      fun _ => bits_small _
    replace this := (mass_all _ fun A => by exact loose_bits (twins A).choose_spec.1 (twins A).choose_spec.2).ge.trans this
    norm_num at this
  · have := h 0 11 1 1 1024 1 1 1 (Option (Fin 11 → Fin 2)) (fun _ => bitsOf id) (1 / 2) (.inr fun _ _ => rfl) (by norm_num) half le_rfl
      fun _ => bits_small _
    replace this := (mass_all _ fun A => by exact loose_bits (z := id) (twins A).choose_spec.1 (twins A).choose_spec.2).ge.trans this
    norm_num at this
theorem width : Width := by
  have l := Real.log_two_lt_d9; have g := Real.log_two_gt_d9
  have e : Real.exp (-(10 * Real.log 2)) = 1 / 1024 := by
    rw [Real.exp_neg, show 10 * Real.log 2 = Real.log (2 ^ 10) by simp, Real.exp_log (by norm_num)]; norm_num
  constructor
  · have := Real.exp_le_exp.2 (show (-6 * 17.5 ^ 2 / 2 ^ 8 : ℝ) ≤ -(10 * Real.log 2) by norm_num at l ⊢; linarith)
    rw [e] at this; linarith
  · have := Real.exp_lt_exp.2 (show -(10 * Real.log 2) < (-6 * 17 ^ 2 / 2 ^ 8 : ℝ) by norm_num at g ⊢; linarith)
    rw [e] at this; linarith
theorem bindingClaim : BindingClaim := ⟨divides, needsJ, needsTight, needsOrder, width⟩
end Vrf.Lattice.Witness
