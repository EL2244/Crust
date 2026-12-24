import ShannonKEM.DecryptionFailures.OneBlock.Moments.ComputationIsSound
import ShannonKEM.DecryptionFailures.OneBlock.Moments.LinkedPairs
import ShannonKEM.DecryptionFailures.OneBlock.Moments.LinkedPairsComputation
/-! This file proves that the program `linesE`, which computes moment bounds for one inner block
including the contribution of linked pairs, is sound. The main result, `feedsE`, says that if the
program returns `true`, then its continuation accepts tables that are valid upper bounds (`Lines`
and `Tris`) for every noise weight `w` that satisfies `WeightBounds` and every MDS inner code
`σ`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon NoiseLaw NoiseLaw.Packed ShannonKEM.Tables ShannonKEM.Tables.Metrics
variable {α : Type} {B G b H h l d y : ℕ} {ψ : ℕ → ℚ} {X Y : Src} {o : Hint} {v : Win}
section
variable (hX : Good X G l ψ) (hY : Good Y G l (bin l)) (t : 0 < o.t1 ∧ o.t1 < 1024) (hG : 1 ≤ G)
include hX hY t hG
/-- `three` bounds the weighted sum of the three linked patterns. -/
theorem three_ok (j e n : ℕ) : ∃ P : ℕ → ℕ → NoiseLaw.V, (∀ ε d, ε ≤ 1 → d < o.t1 → Up B (P ε d) (o.t1 + 1) fun y => n * 2 ^ e * 2 ^ (o.r + o.r + o.r1 + o.r2 + o.r3) * mix G (nq b H j) j (Q l ψ G j ε d y)) ∧
    ∀ k : _ → α, three G b H X Y B o j e n k = k P := by
  obtain ⟨_, p2, e2⟩ := shape_ok (α := α) (B := B) (a := 0) (c := 1) hX hY t hG j (n * (G - j) * pairs b H j 1 e) (by decide)
  obtain ⟨_, p3, e3⟩ := shape_ok (α := α) (B := B) (a := 1) (c := 0) hX hY t hG j (n * (G - j) * pairs b H 1 j e) (by decide)
  obtain ⟨_, p4, e4⟩ := shape_ok (α := α) (B := B) (a := 1) (c := 1) hX hY t hG j (n * (G - j) * (G - j - 1) * pairs b H 1 (j + 1) e) (by decide)
  refine ⟨_, fun ε d p q => ((p2 ε d p q).add ((p3 ε d p q).add (p4 ε d p q))).mono fun y _ => le_of_eq ?_, fun k => by rw [three, e2, e3, e4]⟩
  rw [mix, nq, nq, nq, nq, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show ((0 : ℕ) : ℚ) = 0 from rfl]
  simp only [show ∀ a c, pairs b H a c e = np b H a c * 2 ^ e from fun _ _ => rfl, Rat.natCast_mul, cast2]; grind
/-- `linked` bounds the whole sum for the linked pairs, with the second distance below `d` and below
`d + 1`. -/
theorem linked_ok (e : ℕ) (q : l ≤ o.t0 ∧ o.t0 < o.t1) : ∃ P : ℕ → ℕ → NoiseLaw.V, (∀ ε d, ε ≤ 1 → o.t0 ≤ d → d < o.t1 → Up B (P ε d) (o.t1 + 1) fun y => (T4 l ψ G d y (d + ε) (nq b H 0) 0 +
    G * T4 l ψ G d y (d + ε) (nq b H 1) 1 + G * (np b H 1 1 * T l ψ G d y (d + ε) 0 1 0 0)) * 2 ^ (3 * o.r + o.r1 + o.r2 + o.r3 + e)) ∧ ∀ k : _ → _ → α, linked G b H X Y B o e k = k (P 0) (P 1) := by
  have hl := hX.len hG
  have z (r n y) := Rat.mul_nonneg (two0 r) (be_nn (l := l) (n := n) y)
  obtain ⟨P0, p0, e1⟩ := three_ok (α := α) (B := B) (b := b) (H := H) hX hY t hG 0 (e + o.r) 1
  obtain ⟨P1, p1, e2⟩ := three_ok (α := α) (B := B) (b := b) (H := H) hX hY t hG 1 e G
  obtain ⟨μ, pm, e3⟩ := tb_ok (α := α) hX hG 0 (1 * l + 1) o.r
  obtain ⟨g, pg, e4⟩ := tb_ok (α := α) hX (Nat.sub_le G 1) 0 o.t1 o.r
  obtain ⟨g', pg', e5⟩ := tb_ok (α := α) hY (Nat.sub_le G 1) (o.t1 + 1) (o.t1 + 1) o.r2
  obtain ⟨β, pb, e6⟩ := below_ok (α := α) (B := B) (r := o.r1) (N := o.t1 + 1) (Nat.sub_le G 1) hY (by omega) (G * pairs b H 1 1 (e + o.r + o.r3))
  have u (ε : ℕ) (p : ε ≤ 1) := cross_ok (α := α) (e := 0) (n := 1 * l + 1) (lo := o.t0 - l) (g := μ) (by omega) fun j _ => p1 ε j p
  have w (ε : ℕ) (p : ε ≤ 1) := had_ok (α := α) (B := B) (r := o.r) (N := o.t1) (g := fun j => g j * g' (j + ε - 1)) hX hG (by omega) (fun j => Rat.mul_nonneg (Rat.mul_nonneg (two0 o.r) (pt_nn hX (G - 1) j)) (z o.r2 (G - 1) (j + ε)))
    fun j w => Rat.natCast_mul .. ▸ mul_le_mul (pg j w _ (by omega)) (pg' _ (by omega) _ (by omega)) (z ..) Rat.natCast_nonneg
  refine ⟨fun ε d => if p : ε ≤ 1 then ((P0 ε d).add ((u ε p).choose d)).add (cut B (1 * l + 1) (o.t1 + 1) ((w ε p).choose d) β) else β, fun ε d p d0 d1 => ?_, fun k => by
    rw [linked, e1, e2, hX.2.1, e3, e4, e5, e6]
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
end
attribute [local irreducible] avg K
variable {Ω : Type} (l) (w : Ω → ℕ) (σ : Fin G → Num h 0 → Symbol b)
/-- The expected number of near inner messages that select slot 0 somewhere, on the event that the
clipped noise weight is `d`. -/
def mF (v : Win) (d y : ℕ) : ℚ := avg fun ξ : Cols Ω G b l => ind (v.cl (wt l w ξ) = d) * (cn fun r => ¬ Free σ r ∧ Near l w σ ξ y r : ℕ)
/-- The triple bounds the three quantities that Stein's method needs, for the noise weight `d` and
distances below `y`. -/
def Tri.Ok (v : Win) (d y : ℕ) (t : Tri) : Prop := (2 ^ h : ℕ) * be l G y * 2 ^ v.S ≤ t.n ∧ mF l w σ v d y * 2 ^ v.S ≤ t.a ∧ mL l w σ d y y * 2 ^ v.S ≤ t.q
/-- For every weight `i` from `d` on with `t0 ≤ i < t1`, the two triples of numbers in `e i` are
valid in the sense of `Tri.Ok`. -/
def Tris (v : Win) (t0 t1 d : ℕ) (e : ℕ → Tri × Tri) : Prop := ∀ i, d ≤ i → t0 ≤ i → i < t1 → (e i).1.Ok l w σ v i i ∧ (e i).2.Ok l w σ v i (i + 1)
variable {l w σ} {β a a' p : NoiseLaw.V}
theorem Up.dig {n i x} (u : Up B p n x) (c : p.c < 2 ^ B) (q : i < n) : x i ≤ dig B p.x i := let ⟨_, h, a⟩ := u; (h c i).1 ▸ a i q
/-- From valid tables, `tri` passes on a valid triple and a bound on the whole second moment. -/
theorem tri_ok {k} (r : tri o v β a a' p y k = true) : ∃ s P, k s P = true ∧ ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {w : Ω → ℕ} {σ : Fin G → Num h 0 → Symbol b}, o.r1 ≤ v.S ∧ y ≤ o.t1 ∧ o.t1 ≤ v.d1 ∧ a'.c ≤ a.c ∧ a.c + P.c < 2 ^ v.B →
    Up v.B β (o.t1 + 1) (fun y => (2 ^ h : ℕ) * (2 ^ o.r1 * be l G y)) → Up v.B a (v.d1 + 1) (m1 l w σ d · * 2 ^ v.S) → Up v.B a' (v.d1 + 1) (mF l w σ v d · * 2 ^ v.S) →
    Up v.B p (o.t1 + 1) (mL l w σ d · y * 2 ^ v.S) → s.Ok l w σ v d y ∧ Up v.B P (o.t1 + 1) (m2 l w σ d · y * 2 ^ v.S) := by
  simp only [tri, fv_eq, NoiseLaw.force_eq] at r
  refine ⟨_, _, r, fun {Ω _ _ w σ} ⟨c1, c2, c3, c4, (c : a.c + (p.c + (_ + 1) * β.c) < _)⟩ b0 a0 a1 p0 => ⟨⟨?_, a1.dig (by omega) (by omega), p0.dig (by omega) (by omega)⟩, ?_⟩⟩
  · rw [Nat.succ_mul] at c
    refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (b0.dig (by omega) (Nat.lt_succ_of_le c2)) Rat.natCast_nonneg) (le_of_eq (Rat.natCast_mul ..).symm))
    rw [cast2 (_ - _), show (2 : ℚ) ^ v.S = 2 ^ o.r1 * 2 ^ (v.S - o.r1) by rw [← pow_add, Nat.add_sub_cancel' c1]]; grind
  · have k : m1 l w σ d y * 2 ^ v.S ≤ ((dig v.B a.x y / 2 ^ o.r1 + 1) * 2 ^ o.r1 : ℕ) := Rat.le_trans (a0.dig (by omega) (by omega))
      (Rat.natCast_le_natCast.2 (Nat.mul_comm .. ▸ Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _))))
    obtain ⟨A, x, z⟩ := b0
    refine (p0.add (y := fun i => (2 ^ h : ℕ) * be l G i * m1 l w σ d y * 2 ^ v.S) ⟨_, x.mul _, fun i q => ?_⟩).mono fun i _ => Rat.add_mul .. ▸ Rat.mul_le_mul_of_nonneg_right split2 (two0 _)
    refine Rat.le_trans ?_ (Rat.le_trans (mul_le_mul_of_nonneg_left (z i q) Rat.natCast_nonneg) (le_of_eq (Rat.natCast_mul ..).symm))
    rw [Rat.natCast_mul, cast2] at k
    exact Rat.le_trans (le_of_eq (Rat.mul_assoc ..)) (Rat.le_trans (mul_le_mul_of_nonneg_left k (Rat.mul_nonneg Rat.natCast_nonneg (be_nn _))) (le_of_eq (by grind)))
attribute [local irreducible] tri
/-- If the given tables are upper bounds, `eachE` passes valid lines and triples on. -/
theorem eachE_ok {f : ℕ → ℕ} {a a' p q : ℕ → NoiseLaw.V} (c0 : o.r1 ≤ v.S ∧ v.d0 < o.t0 ∧ o.t1 ≤ v.d1) (b0 : Up v.B β (o.t1 + 1) fun y => (2 ^ h : ℕ) * (2 ^ o.r1 * be l G y)) :
    ∀ n d k, v.d1 + 1 = d + n → eachE o v β f a a' p q n d k = true → ∃ X e, k X e = true ∧ ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num h 0 → Symbol b),
      (∀ i, d ≤ i → i ≤ v.d1 → Line.Ok l w σ v i ⟨f i, 0, (a i).add (a' i), ⟨0, 0⟩, false⟩ ∧ Up v.B (a' i) (v.d1 + 1) (mF l w σ v i · * 2 ^ v.S) ∧ (o.t0 ≤ i → i < o.t1 →
        Up v.B (p i) (o.t1 + 1) (mL l w σ i · i * 2 ^ v.S) ∧ Up v.B (q i) (o.t1 + 1) (mL l w σ i · (i + 1) * 2 ^ v.S))) → Lines l w σ v d X ∧ Tris l w σ v o.t0 o.t1 d e
  | 0, d, k, e, r => ⟨[], _, r, fun _ _ _ => ⟨Nat.le_of_eq e, fun _ _ _ _ => by omega⟩⟩
  | n + 1, d, k, e, r => by
    replace r : force (d + 1) (fun d' => force (f d) fun f' => fv (a' d) fun a1 => fv ((a d).add a1) fun a0 => cond (o.t0.ble d && d.blt o.t1)
      (tri o v β a0 a1 (p d) d fun s p' => tri o v β a0 a1 (q d) d' fun t q' => (a0.c + p'.c + q'.c).blt (2 ^ v.B) && force (dig v.B p'.x d + dig v.B q'.x d') fun x => fv (p'.add q') fun p' =>
        eachE o v β f a a' p q n d' fun L e => k (⟨f', x, a0, p', true⟩ :: L) fun i => cond (i.beq d) (s, t) (e i)) (eachE o v β f a a' p q n d' fun L => k (⟨f', 0, a0, ⟨0, 0⟩, false⟩ :: L))) = true := r
    simp only [NoiseLaw.force_eq, fv_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at r
    split at r
    · next t =>
      obtain ⟨s, P, r, u⟩ := tri_ok (G := G) (b := b) (h := h) (l := l) (d := d) r
      obtain ⟨s', R, r, u'⟩ := tri_ok (G := G) (b := b) (h := h) (l := l) (d := d) r
      rw [Bool.and_eq_true, Nat.blt_eq] at r
      obtain ⟨X, g, x, y⟩ := eachE_ok c0 b0 n (d + 1) _ (by omega) r.2
      refine ⟨_, _, x, fun w σ c => ?_⟩
      obtain ⟨y1, y2⟩ := y w σ fun i j => c i (by omega)
      obtain ⟨⟨c1, A, -, c2, -, c3, -⟩, c5, c4⟩ := c d (Nat.le_refl _) (by omega)
      have a0 : Up v.B ((a d).add (a' d)) (v.d1 + 1) (m1 l w σ d · * 2 ^ v.S) := ⟨A, c2, fun i j => by
        simpa only [m1, fun x => show v.cl x = d ↔ x = d by unfold Win.cl; omega] using c3 i (by omega)⟩
      obtain ⟨s1, P', p1, p2⟩ := u ⟨c0.1, by omega, c0.2.2, Nat.le_add_left .., by omega⟩ b0 a0 c5 (c4 t.1 t.2).1
      obtain ⟨s2, R', r1, r2⟩ := u' ⟨c0.1, by omega, c0.2.2, Nat.le_add_left .., by omega⟩ b0 a0 c5 (c4 t.1 t.2).2
      refine ⟨⟨⟨c1, A, _, c2, p1.add r1, c3, fun _ _ _ => ⟨?_, fun y j => ?_⟩⟩, y1⟩, fun i j => ?_⟩
      · rw [Rat.add_mul, Rat.natCast_add, (p1 (by omega) _).1, (r1 (by omega) _).1]; exact add_le_add (p2 _ (by omega)) (r2 _ (by omega))
      · rw [Rat.add_mul, Rat.natCast_add]; exact add_le_add (p2 _ (by omega)) (r2 _ (by omega))
      · dsimp only; split
        · subst i; exact fun _ _ => ⟨s1, s2⟩
        · exact y2 i (by omega)
    · obtain ⟨X, g, x, y⟩ := eachE_ok c0 b0 n (d + 1) _ (by omega) r
      exact ⟨_, _, x, fun w σ c => have y := y w σ fun i j => c i (by omega); ⟨⟨(c d (Nat.le_refl _) (by omega)).1, y.1⟩, fun i _ j k => y.2 i (by omega) j k⟩⟩
/-- **The table for the second polynomial is sound:** `linesE` passes on valid lines and triples,
for all noise that obeys the bounds `z`. -/
theorem feedsE {s z k} (r : linesE G b h l s z v o k = true) : ∃ X e, k X e = true ∧ ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num h 0 → Symbol b),
    WeightBounds w l s (pts 0 z) → Mds σ → Lines l w σ v v.d0 X ∧ Tris l w σ v o.t0 o.t1 v.d0 e := by
  rw [linesE, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨c, q, t⟩, r⟩ := r
  obtain ⟨c, hX, hY⟩ := fits_ok c
  obtain ⟨f, A0, p0, e0⟩ := first_ok (α := Bool) (b := b) (H := h) hX hY (Nat.zero_le G) q
  obtain ⟨_, A1, p1, e1⟩ := first_ok (α := Bool) (b := b) (H := h) hX hY (show 1 ≤ G by omega) q
  obtain ⟨β, pb, e2⟩ := below_ok (α := Bool) (B := v.B) (r := o.r1) (N := o.t1 + 1) (Nat.le_refl G) hY (by omega) (2 ^ h)
  obtain ⟨P, p, e⟩ := linked_ok (α := Bool) (B := v.B) (b := b) (H := h) hX hY ⟨by omega, by omega⟩ (by omega) (v.S - (3 * o.r + o.r1 + o.r2 + o.r3)) ⟨t.2.2.1, t.2.2.2.2.1⟩
  rw [Nat.add_sub_cancel' t.2.1] at p
  rw [e0, e1, e2, e] at r
  refine (eachE_ok (b := b) (by omega) pb _ _ _ (by omega) r).imp fun X x => x.imp fun _ x => ⟨x.1, fun Ω _ _ w σ S m => x.2 w σ fun i d0 d1 => ⟨⟨?_, ?_⟩,
    (p1 i d0 d1).2.mono fun y _ => Rat.mul_le_mul_of_nonneg_right (meets m (point S c.1) t.1 c.2.1 (v.cl · = i)) (two0 _), fun d0 d1 => ?_⟩⟩
  · have t := alone (point S c.1) (fun _ : Fin G => (0 : Symbol b)) (χ := fun d _ => ind (v.cl d = i)) (fun _ _ => ind_nonneg _) ((cn_congr fun _ => eq_self_iff_true _).trans cn_true)
    simp only [Nat.sub_self, K, I, Nat.zero_add, Nat.add_zero] at t
    rw [Rat.natCast_mul, cast2, show (2 : ℚ) ^ v.S = 2 ^ o.r * 2 ^ (v.S - o.r) by rw [← pow_add, Nat.add_sub_cancel' (by omega)], ← Rat.mul_assoc, Rat.mul_comm (Pr _)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (mul_le_mul_of_nonneg_left t (two0 _)) (p0 i d0 d1).1) (two0 _)
  · refine ((p0 i d0 d1).2.add (p1 i d0 d1).2).imp fun A j => ⟨_, j.1, Has.nil, fun y u => Rat.le_trans ?_ (j.2 y (by omega)), nofun⟩
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Rat.zero_add, Rat.add_mul, Nat.add_zero] using Rat.mul_le_mul_of_nonneg_right (first_le m (point S c.1) t.1 (by omega) (v.cl · = i) fun _ => y) (two0 v.S)
  · have j (y y') := Rat.mul_le_mul_of_nonneg_right (linked_le (d := i) (y := y) (y' := y') m (point S c.1) t.1 c.2.1) (two0 v.S)
    exact ⟨(p 0 i (by decide) d0 d1).mono fun y _ => j y i, (p 1 i (by decide) d0 d1).mono fun y _ => j y _⟩
end ShannonKEM.Slots
