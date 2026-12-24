import ShannonKEM.DecryptionFailures.OneBlock.Moments.CommonSlots
import ShannonKEM.DecryptionFailures.OneBlock.Moments.PackedSteps
/-! This file proves that the tables computed by `first` and `second` are upper bounds, after
scaling by powers of two, on the first-moment and second-moment sums over the components of one
inner block. The main results are `first_ok` and `second_ok`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon NoiseLaw NoiseLaw.Packed ShannonKEM.Tables ShannonKEM.Tables.Metrics
variable {α : Type} {B G b H l z j a c n e d y ε : ℕ} {ψ : ℕ → ℚ} {X Y : Src} {o : Hint} {v : Win}
/-- For one inner message, `K` is a sum over the noise `x` in the components where it agrees with 0.
Given `x`, the noise weight and the distance are independent. -/
theorem Kn1 (χ : ℕ → Prop) : (K l ψ 0 z n 0 n 0 0 fun i j _ => ind (χ i) * ind (j < y)) = I l ψ z fun x => (I l ψ n fun i => ind (χ (x + i))) * sh (be l n) x y := by
  simp only [K, I, I_mul, I_mul', be_sh, Nat.zero_add, Nat.add_zero]
/-- For two inner messages, `K` is a sum over the shared terms, of a product of three independent
factors. -/
theorem Kn2 {t p q y' : ℕ} : (K l ψ j e c a t p q fun i j k => ind (i = d) * (ind (j < y) * ind (k < y'))) =
    I l ψ j fun v => I l ψ e fun x => I l (bin l) c fun u => I l ψ a fun s => sh (pt l ψ t) (v + x + s) d * (sh (be l p) (x + u + s) y * sh (be l q) (v + x + u) y') := by
  simp only [K, I_mul, I_mul', be_sh, pt_sh]
/-- The term of one pattern, without the `j` components in which only the second inner message
selects slot 0. -/
def Q (l : ℕ) (ψ : ℕ → ℚ) (G j ε d y c a : ℕ) : ℚ :=
  I l (bin l) c fun x => sh (be l (G - j - c)) x (d + ε) * sh (fun y => I l ψ a fun s => sh (pt l ψ (G - j - a)) s d * sh (be l (G - a - c)) s y) x y
/-- These components shift the noise weight and the second distance alike, so they enter by one
convolution. -/
theorem T_eq : T l ψ G d y (d + ε) j 0 c a = I l ψ j fun v => sh (Q l ψ G j ε · y c a) v d := by
  rw [T, Kn2]
  refine congrArg _ (funext fun v => ?_)
  simp only [I, Nat.zero_add, Nat.add_zero, Nat.sub_zero, sh_add]
  by_cases q : d < v
  · simp only [fun P => show sh P v d = 0 from ite_eq_left q, Rat.zero_mul, I_zero]
  · simp only [fun P => show sh P v d = P (d - v) from ite_eq_right q, fun P => show sh P v (d + ε) = P (d - v + ε) from (ite_eq_right (by omega)).trans (congrArg P (by omega))]
    refine congrArg _ (funext fun x => ?_)
    by_cases q : y < x
    · simp only [fun P => show sh P x y = 0 from ite_eq_left q, Rat.zero_mul, Rat.mul_zero, I_zero]
    · simp only [fun P => show sh P x y = P (y - x) from ite_eq_right q, ← Rat.mul_assoc, I_mul']; exact Rat.mul_comm ..
/-- The four patterns with a given `j`, weighted by their numbers of pairs. -/
def mix (G : ℕ) (n : ℕ → ℕ → ℕ) (j : ℕ) (t : ℕ → ℕ → ℚ) : ℚ := n j 0 * t 0 0 + (G - j : ℕ) * (n j 1 * t 1 0) + (G - j : ℕ) * (n 1 j * t 0 1 + (G - j - 1 : ℕ) * (n 1 (j + 1) * t 1 1))
theorem I_add : ∀ n (f g : ℕ → ℚ), (I l ψ n fun s => f s + g s) = I l ψ n f + I l ψ n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [I, I_add n, M, mul_add, Finset.sum_add_distrib]
theorem sh_plus (f g : ℕ → ℚ) (a i : ℕ) : sh (fun j => f j + g j) a i = sh f a i + sh g a i := by unfold sh; split; exact (Rat.add_zero _).symm; rfl
/-- The convolution may be taken after the four patterns are added. -/
theorem T4_eq (n) : T4 l ψ G d y (d + ε) n j = I l ψ j fun v => sh (fun d => mix G n j (Q l ψ G j ε d y)) v d := by simp only [T4, mix, T_eq, sh_plus, sh_mul, I_add, I_mul]
/-- A bound on the number of pairs of inner messages with `a` and `c` prescribed slots, of which the
first is nonzero. -/
def np (b H a c : ℕ) : ℕ := (2 ^ (H - b * a) - 1) * 2 ^ (H - b * c)
variable (hX : Good X G l ψ) (hY : Good Y G l (bin l))
include hX
theorem pt_nn (n y) : 0 ≤ pt l ψ n y := I_nn hX.nn fun _ => ind_nonneg _
theorem Q_nn : 0 ≤ Q l ψ G j ε d y c a :=
  I_nn (fun _ => div_nn ..) fun _ => Rat.mul_nonneg (sh_nn be_nn ..) (sh_nn (fun _ => I_nn hX.nn fun _ => Rat.mul_nonneg (sh_nn (pt_nn hX _) ..) (sh_nn be_nn ..)) ..)
include hY
/-- `first` bounds the term of the first moment for `z` agreements, at every clipped noise weight. -/
theorem first_ok (hz : z ≤ G) (q : v.d0 < v.d1 ∧ v.d1 < 1024 ∧ o.r + o.r + o.r1 ≤ v.S) : ∃ (f : ℕ → ℕ) (A : ℕ → NoiseLaw.V), (∀ d, v.d0 ≤ d → d ≤ v.d1 → 2 ^ o.r * (I l ψ (G - z) fun s => ind (v.cl s = d)) ≤ f d ∧
    Up v.B (A d) (v.d1 + 1) fun y => (Nat.choose G z : ℕ) * ((2 ^ (H - b * z) - 1 : ℕ) * K l ψ 0 z (G - z) 0 (G - z) 0 0 fun i j _ => ind (v.cl i = d) * ind (j < y)) * 2 ^ v.S) ∧
    ∀ k : _ → _ → α, first G b H X Y o v z k = k f A := by
  have hn := Nat.sub_le G z
  have hm := Nat.mul_le_mul_right l hn
  have hl := hX.len hz
  obtain ⟨g, pg, e1⟩ := tb_ok (α := α) hX hn 0 v.d1 o.r
  obtain ⟨lo, pl, e2⟩ := tb_ok (α := α) hX hn v.d0 (v.d0 + 1) o.r
  obtain ⟨hi, ph, e3⟩ := tb_ok (α := α) hX hn (G * l) (G * l + v.d1 + 1) o.r
  obtain ⟨μ, pm, e4⟩ := tb_ok (α := α) hX hz 0 (z * l + 1) o.r
  obtain ⟨R, pr, e5⟩ := had_ok (α := α) (B := v.B) (r := o.r) (N := v.d1) hX hz (by omega) (fun j => Rat.mul_nonneg (two0 o.r) (pt_nn hX _ j)) fun j w => pg j w _ (by omega)
  obtain ⟨β, pb, e6⟩ := below_ok (α := α) (B := v.B) (r := o.r1) (N := v.d1 + 1) hn hY (by omega) (ways G b H z * 2 ^ (v.S - (o.r + o.r + o.r1)))
  refine ⟨_, _, fun d d0 d1 => ⟨?_, ?_⟩, fun k => by rw [first, NoiseLaw.force_eq, NoiseLaw.force_eq, hX.2.1, e1, e2, e3, e4, e5, e6]⟩
  · simp only [Bool.cond_eq_ite, Nat.beq_eq, Win.cl]
    split; exact pl _ (by omega) _ (by omega)
    split; exact ph _ (by omega) _ (by omega)
    exact pg _ (by omega) _ (by omega)
  refine (cut_ok (γ := fun x => 2 ^ o.r * (2 ^ o.r * I l ψ (G - z) fun s => ind (v.cl (x + s) = d))) hX.nn (fun _ => Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (two0 _) (be_nn _))) ?_ pb).mono fun y _ => le_of_eq ?_
  · have w {t : ℕ → ℕ} (h : ∀ x, 2 ^ o.r * (I l ψ (G - z) fun s => ind (v.cl (x + s) = d)) ≤ t x) := vec_ok (B := v.B) (n := z * l + 1) (g := fun x => μ x * t x)
      (x := fun x => pt l ψ z x * (2 ^ o.r * (2 ^ o.r * I l ψ (G - z) fun s => ind (v.cl (x + s) = d)))) (by omega) fun x w => by
        rw [← Rat.mul_assoc, Rat.mul_comm (pt ..), Rat.natCast_mul]
        exact mul_le_mul (pm x w _ (by omega)) (h x) (Rat.mul_nonneg (two0 _) (I_nn hX.nn fun _ => ind_nonneg _)) Rat.natCast_nonneg
    simp only [Bool.cond_eq_ite, Nat.beq_eq]
    split; exact w fun x => pl _ (by omega) _ (by unfold Win.cl; omega)
    split; exact w fun x => ph _ (by omega) _ (by unfold Win.cl; omega)
    refine (pr d (by omega)).mono fun x _ => le_of_eq ?_
    rw [sh_mul, ← pt_sh, funext fun s => ind_congr (show v.cl (x + s) = d ↔ x + s = d by unfold Win.cl; omega)]
  · obtain ⟨r, w⟩ := Nat.le.dest q.2.2
    rw [Kn1 (v.cl · = d), ← I_mul, ← I_mul, ← I_mul', ← w, Nat.add_sub_cancel_left]
    refine congrArg _ (funext fun x => ?_)
    simp only [sh_mul, ways, chF_eq, Rat.natCast_mul, cast2, pow_add]; grind
variable (t : 0 < o.t1 ∧ o.t1 < 1024) (hG : 1 ≤ G)
include t hG
attribute [local irreducible] I cut in
/-- `shape` bounds `n` times the term of its pattern, after scaling. -/
theorem shape_ok (j n : ℕ) (ha : a ≤ 1 ∧ c ≤ 1) : ∃ P : ℕ → ℕ → NoiseLaw.V, (∀ ε d, ε ≤ 1 → d < o.t1 → Up B (P ε d) (o.t1 + 1) fun y => n * 2 ^ (o.r + o.r + o.r1 + o.r2 + o.r3) * Q l ψ G j ε d y c a) ∧
    ∀ k : _ → α, shape G X Y B o j a c n k = k P := by
  have z (r n y) := Rat.mul_nonneg (two0 r) (be_nn (l := l) (n := n) y)
  obtain ⟨g, pg, e1⟩ := tb_ok (α := α) hX (show G - j - a ≤ G by omega) 0 o.t1 o.r
  obtain ⟨R, pr, e2⟩ := had_ok (α := α) (B := B) (r := o.r) (N := o.t1) hX (show a ≤ G by omega) (by omega) (fun j => Rat.mul_nonneg (two0 o.r) (pt_nn hX _ j)) fun j w => pg j w _ (by omega)
  obtain ⟨g', pg', e3⟩ := tb_ok (α := α) hY (show G - j - c ≤ G by omega) (o.t1 + 1) (o.t1 + 1) o.r2
  obtain ⟨S, ps, e4⟩ := had_ok (α := α) (B := B) (r := o.r3) (N := o.t1 + 1) (g := fun y => g' (y - 1)) hY (show c ≤ G by omega) (by omega) (z o.r2 _) fun j w => pg' _ (by omega) _ (by omega)
  obtain ⟨β, pb, e5⟩ := below_ok (α := α) (B := B) (r := o.r1) (N := o.t1 + 1) (show G - a - c ≤ G by omega) hY (by omega) n
  refine ⟨_, fun ε d p q => ?_, fun k => by rw [shape, e1, e2, e3, e4, e5, hX.2.1]⟩
  have z' (y) := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (z o.r1 (G - a - c) y)
  have w := cut_ok hY.nn (fun y => I_nn hX.nn fun s => Rat.mul_nonneg (Rat.mul_nonneg (two0 o.r) (sh_nn (fun i => Rat.mul_nonneg (two0 o.r) (pt_nn hX (G - j - a) i)) s d)) (sh_nn z' s y))
    (ps (d + ε) (by omega)) (cut_ok hX.nn z' (pr d q) pb)
  simp only [NoiseLaw.force_eq]
  refine w.mono fun y _ => le_of_eq ?_
  rw [Q, ← I_mul]
  refine congrArg _ (funext fun x => ?_)
  simp only [sh_mul, show ∀ a b c d e f : ℚ, a * (b * c) * (d * (e * f)) = a * b * d * e * (c * f) from fun _ _ _ _ _ _ => by grind, I_mul, pow_add]; grind
/-- `four` bounds the weighted sum of the four patterns. -/
theorem four_ok (j e n : ℕ) : ∃ P : ℕ → ℕ → NoiseLaw.V, (∀ ε d, ε ≤ 1 → d < o.t1 → Up B (P ε d) (o.t1 + 1) fun y => n * 2 ^ e * 2 ^ (o.r + o.r + o.r1 + o.r2 + o.r3) * mix G (np b H) j (Q l ψ G j ε d y)) ∧
    ∀ k : _ → α, four G b H X Y B o j e n k = k P := by
  obtain ⟨_, p1, e1⟩ := shape_ok (α := α) (B := B) (a := 0) (c := 0) hX hY t hG j (n * pairs b H j 0 e) (by decide)
  obtain ⟨_, p2, e2⟩ := shape_ok (α := α) (B := B) (a := 0) (c := 1) hX hY t hG j (n * (G - j) * pairs b H j 1 e) (by decide)
  obtain ⟨_, p3, e3⟩ := shape_ok (α := α) (B := B) (a := 1) (c := 0) hX hY t hG j (n * (G - j) * pairs b H 1 j e) (by decide)
  obtain ⟨_, p4, e4⟩ := shape_ok (α := α) (B := B) (a := 1) (c := 1) hX hY t hG j (n * (G - j) * (G - j - 1) * pairs b H 1 (j + 1) e) (by decide)
  refine ⟨_, fun ε d p q => (((p1 ε d p q).add (p2 ε d p q)).add ((p3 ε d p q).add (p4 ε d p q))).mono fun y _ => le_of_eq ?_, fun k => by rw [four, e1, e2, e3, e4]⟩
  simp only [mix, show ∀ a c, pairs b H a c e = np b H a c * 2 ^ e from fun _ _ => rfl, Rat.natCast_mul, cast2]; grind
/-- `second` bounds the whole sum for the second moment, with the second distance below `d` and
below `d + 1`. -/
theorem second_ok (e : ℕ) (q : l ≤ o.t0 ∧ o.t0 < o.t1) : ∃ P : ℕ → ℕ → NoiseLaw.V, (∀ ε d, ε ≤ 1 → o.t0 ≤ d → d < o.t1 → Up B (P ε d) (o.t1 + 1) fun y => (T4 l ψ G d y (d + ε) (np b H) 0 +
    G * T4 l ψ G d y (d + ε) (np b H) 1 + G * (np b H 1 1 * T l ψ G d y (d + ε) 0 1 0 0)) * 2 ^ (3 * o.r + o.r1 + o.r2 + o.r3 + e)) ∧ ∀ k : _ → _ → α, second G b H X Y B o e k = k (P 0) (P 1) := by
  have hl := hX.len hG
  have z (r n y) := Rat.mul_nonneg (two0 r) (be_nn (l := l) (n := n) y)
  obtain ⟨P0, p0, e1⟩ := four_ok (α := α) (B := B) (b := b) (H := H) hX hY t hG 0 (e + o.r) 1
  obtain ⟨P1, p1, e2⟩ := four_ok (α := α) (B := B) (b := b) (H := H) hX hY t hG 1 e G
  obtain ⟨μ, pm, e3⟩ := tb_ok (α := α) hX hG 0 (1 * l + 1) o.r
  obtain ⟨g, pg, e4⟩ := tb_ok (α := α) hX (Nat.sub_le G 1) 0 o.t1 o.r
  obtain ⟨g', pg', e5⟩ := tb_ok (α := α) hY (Nat.sub_le G 1) (o.t1 + 1) (o.t1 + 1) o.r2
  obtain ⟨β, pb, e6⟩ := below_ok (α := α) (B := B) (r := o.r1) (N := o.t1 + 1) (Nat.sub_le G 1) hY (by omega) (G * pairs b H 1 1 (e + o.r + o.r3))
  have u (ε : ℕ) (p : ε ≤ 1) := cross_ok (α := α) (e := 0) (n := 1 * l + 1) (lo := o.t0 - l) (g := μ) (by omega) fun j _ => p1 ε j p
  have w (ε : ℕ) (p : ε ≤ 1) := had_ok (α := α) (B := B) (r := o.r) (N := o.t1) (g := fun j => g j * g' (j + ε - 1)) hX hG (by omega) (fun j => Rat.mul_nonneg (Rat.mul_nonneg (two0 o.r) (pt_nn hX (G - 1) j)) (z o.r2 (G - 1) (j + ε)))
    fun j w => Rat.natCast_mul .. ▸ mul_le_mul (pg j w _ (by omega)) (pg' _ (by omega) _ (by omega)) (z ..) Rat.natCast_nonneg
  refine ⟨fun ε d => if p : ε ≤ 1 then ((P0 ε d).add ((u ε p).choose d)).add (cut B (1 * l + 1) (o.t1 + 1) ((w ε p).choose d) β) else β, fun ε d p d0 d1 => ?_, fun k => by
    rw [second, e1, e2, hX.2.1, e3, e4, e5, e6]
    dsimp only
    rw [(u 0 (by decide)).choose_spec.2, (w 0 (by decide)).choose_spec.2, (u 1 (by decide)).choose_spec.2, (w 1 (by decide)).choose_spec.2]; rfl⟩
  dsimp only; rw [dite_eq_left p]
  refine (((p0 ε d p d1).add ((u ε p).choose_spec.1 d d1 (by omega))).add (cut_ok hX.nn (fun _ => Rat.mul_nonneg Rat.natCast_nonneg (z ..)) ((w ε p).choose_spec.1 d d1) pb)).mono fun y _ => ?_
  rw [Rat.add_mul, Rat.add_mul, T4_eq, T4_eq, show 3 * o.r = o.r + o.r + o.r by omega]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) (le_of_eq ?_)
  · show mix G _ 0 (Q l ψ G 0 ε d y) * _ = 1 * _ * _ * _
    simp only [pow_add]; grind
  · rw [← I_mul, ← I_mul']
    have c {a : ℕ} {x : ℚ} := Rat.mul_nonneg (b := x) (Rat.natCast_nonneg (a := a))
    refine Rat.le_trans (I_pt hX.nn _) (sum_range_le _ fun j a => Rat.le_trans (le_of_eq ?_) (mul_le_mul (pm j a (· = j) (by omega)) Rat.le_refl (sh_nn (fun _ => sh_nn (fun _ =>
      Rat.mul_nonneg (Rat.mul_nonneg (c (two0 _)) (two0 _)) (Rat.add_nonneg (Rat.add_nonneg (c (Q_nn hX)) (c (c (Q_nn hX)))) (c (Rat.add_nonneg (c (Q_nn hX)) (c (c (Q_nn hX))))))) ..) ..) Rat.natCast_nonneg))
    simp only [Nat.zero_mul, show ∀ P, sh P 0 y = P y from fun _ => rfl, sh_mul, pt, pow_add]; grind
  · rw [T, Kn2, I, ← I_mul, ← I_mul, ← I_mul']
    refine congrArg _ (funext fun x => ?_)
    simp only [I, Nat.zero_add, Nat.add_zero, Nat.sub_zero, sh_mul, show ∀ e, pairs b H 1 1 e = np b H 1 1 * 2 ^ e from fun _ => rfl, Rat.natCast_mul, cast2, pow_add]
    by_cases q : d < x
    · simp only [fun P => show sh P x d = 0 from ite_eq_left q]; grind
    · simp only [fun P => show sh P x d = P (d - x) from ite_eq_right q, fun P => show sh P x (d + ε) = P (d - x + ε) from (ite_eq_right (by omega)).trans (congrArg P (by omega))]; grind
end ShannonKEM.Slots
