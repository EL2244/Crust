import WorstCaseLpn.Background.Lengths
import WorstCaseLpn.Counting
import WorstCaseLpn.Generator
import WorstCaseLpn.Statements.Steps
import WorstCaseLpn.ThreeXors

/-! # Circular security (Sections 5.3 and 10.3)

The labels of Proposition 8.1 are short. They are long enough to be the seeds of the generator of Lemma 10.3, and Three XORs turns
these two objects into the hardness of its hint problem. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

private theorem pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h

theorem HardPlanted.mono {n l T T' S S' : ℕ} (larger : T ≤ T') (smaller : S' ≤ S) : HardPlanted n l T S → HardPlanted n l T' S' :=
  fun ⟨r, short, φ, draw, small, hard⟩ => ⟨r, short.trans larger, φ, draw, small.mono larger, hard.mono smaller le_rfl⟩

theorem key_computes_its_labels : KeyComputesItsLabels := fun P cases => by
  obtain ⟨c, labels⟩ := gives_labels cases 1
  obtain ⟨F, labels⟩ := labels.at_length c
  refine ⟨F + 1, labels.mono fun v ⟨z, below, above, labels⟩ K l short hard => ?_⟩
  simp only [add_one_mul] at hard ⊢
  have size : (2 ^ z) ^ c ≤ 2 ^ v := pow_mul' 2 c z ▸ pow_le (by linarith [c.zero_le])
  obtain ⟨n, few, planted⟩ := labels K (fun u lo hi => (hard u (by omega) hi).mono (pow_le (by omega))) l <|
    (Nat.pow_le_pow_iff_left F.succ_ne_zero).1 (short.trans (by rw [pow_one, ← pow_mul', Nat.succ_mul]; exact pow_le (by omega)))
  exact ⟨n, few.trans size, planted.mono (size.trans (pow_le (by omega))) le_rfl⟩

/-- If `L ≤ 2 ^ (y / F)` and `z ≥ 2 y / F`, then a constant times `L + y` is below the scale `2 ^ z`. -/
private theorem level_le_scale {c F L y z : ℕ} (pos : F ≠ 0) (large : (c * (y + 1)) ^ F ≤ 2 ^ y) (low : L ^ F ≤ 2 ^ y)
    (scale : 2 * y ≤ F * z) : c * (L + y) ≤ 2 ^ z := by
  have factors : L + y ≤ (y + 1) * max L 1 := by nlinarith [le_max_left L 1, le_max_right L 1]
  have level : max L 1 ^ F ≤ 2 ^ y := by rcases le_total L 1 with le | le <;> simp [le, low, Nat.one_le_two_pow]
  refine (Nat.pow_le_pow_iff_left pos).1 ?_
  calc (c * (L + y)) ^ F ≤ (c * (y + 1) * max L 1) ^ F := by rw [mul_assoc]; gcongr
    _ ≤ 2 ^ y * 2 ^ y := (mul_pow ..).trans_le (Nat.mul_le_mul large level)
    _ ≤ (2 ^ z) ^ F := by rw [← pow_add, ← pow_mul']; exact pow_le (by omega)

theorem circular_security : CircularSecurity := fun P cases => by
  obtain ⟨stretch, β, bias⟩ := stretch_and_bias cases
  obtain ⟨a, generator⟩ := gives_generator bias stretch
  obtain ⟨b, labels⟩ := gives_labels cases a
  obtain ⟨c, hint⟩ := hint_of_planted
  obtain ⟨F₀, both⟩ := (generator.and labels).at_length (c * (a + b + 1))
  obtain ⟨F, hF⟩ : ∃ F, F = 2 * F₀ + ((a + 1) * c + 1) := ⟨_, rfl⟩
  refine ⟨F, ?_⟩
  filter_upwards [both, show ∀ᶠ y : ℕ in atTop, (c * (y + 1)) ^ F ≤ 2 ^ y by growth]
    with y ⟨z, below, above, both⟩ large L low hard
  -- The generator and the labels both have to withstand the size `2 ^ (c (L + y))`.
  have level : c * (L + y) ≤ 2 ^ z := level_le_scale (by omega) large low (by rw [hF, add_mul, mul_assoc]; omega)
  have room : (a + 1) * (c * (L + y)) + y ≤ F * (L + y) := by
    rw [hF, add_mul (2 * F₀), add_one_mul _ (L + y), mul_assoc _ c]
    omega
  obtain ⟨generator, labels⟩ := both _ fun u lo hi =>
    (hard u (lo.trans (Nat.mul_le_mul_right u (by omega))) hi).mono (pow_le room)
  obtain ⟨l, pos, short, generator⟩ := generator _ level (pow_le (Nat.mul_le_mul_right _ a.le_succ))
  obtain ⟨n, few, planted⟩ := labels _ short
  have size {i : ℕ} (h : i ≤ a + b + 1 := by omega) : (2 ^ z) ^ i ≤ 2 ^ ((a + b + 1) * z) :=
    pow_mul' 2 i z ▸ pow_le (Nat.mul_le_mul_right z h)
  exact hint n l ((a + b + 1) * z) y L pos (few.trans size) (le_trans (by omega) (short.trans size))
    (level.trans (by simpa using size (i := 1))) (by linarith [Nat.zero_le (c * (a + b))])
    (planted.mono size (pow_le (Nat.le_mul_of_pos_left _ a.succ_pos))) (generator.mono size le_rfl le_rfl)

theorem hint_problem_is_hard : HintProblemIsHard := fun P cases => by
  obtain ⟨F, hint⟩ := circular_security P cases
  have all_long {Q : ℕ → Prop} (h : ∀ᶠ u in atTop, Q u) : ∀ᶠ y in atTop, ∀ u, y ≤ F * u → Q u :=
    let ⟨start, h⟩ := eventually_atTop.1 h
    (eventually_gt_atTop (F * start)).mono fun y large u long => h u (Nat.lt_of_mul_lt_mul_left (large.trans_le long)).le
  refine ⟨fun hard q => ?_, fun hard => ?_⟩
  · filter_upwards [hint, all_long (hard (F * (q + 1) * F)), show ∀ᶠ y : ℕ in atTop, (q * y) ^ F ≤ 2 ^ y by growth]
      with y hint hard low
    exact hint _ low fun u long _ => (hard u long).mono (pow_le (by linarith [Nat.mul_le_mul_left (F * (q + 1)) long]))
  · obtain ⟨s, pos, hard⟩ := hard.with_room
    refine ⟨(F + 1) * s, by positivity, ?_⟩
    filter_upwards [hint, all_long (hard (F * (F + 1)))] with y hint hard
    rw [← Nat.div_div_eq_div_mul]
    refine hint _ ?_ fun u long _ => (hard u long).mono (pow_le ?_)
    · rw [← pow_mul]
      exact pow_le ((Nat.mul_le_mul (Nat.div_le_self _ s) F.le_succ).trans (Nat.div_mul_le_self y _))
    · have : 2 ^ (y / (F + 1) / s) ≤ 2 ^ (u / s) :=
        pow_le (Nat.div_le_div_right (Nat.div_le_of_le_mul (long.trans (Nat.mul_le_mul_right u F.le_succ))))
      rw [mul_assoc]
      exact Nat.mul_le_mul_left F (by rw [add_one_mul, mul_add]; omega)

end WorstCaseLpn
