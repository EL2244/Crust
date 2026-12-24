import ShannonKEM.DecryptionFailures.OneBlock.SumsOverDistances
import ShannonKEM.DecryptionFailures.NotNearest.UnionOverPolynomials
/-! This file uses a numerical certificate to bound the probability that the correct polynomial is
not the nearest one. The theorem `stroll_ok` obtains the bound `δ` for `n` independent inner blocks
from a bound, in a single block, on the distribution of the difference between the metrics of a
wrong symbol and the correct one. The main result, `four`, derives `Beat` from the hypothesis `Diag`
and a successful check `cert4`, when `u = 0` and the upper clipping bound `P.clip` is the full
length `G * l` of a block. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon NoiseLaw ShannonKEM.Tables.Metrics
variable {G b h u l lo clip n e s y B S : ℕ} {P : Level} {v : Hint} {δ : ℚ} {z : V} {As : List (ℕ × ℕ × ℕ)}
attribute [local irreducible] avg
/-- If the table `z` bounds the distribution function of the difference of metrics in one block, and
the check `stroll` passes, then 0 fails to be the nearest with probability at most `δ`. -/
theorem stroll_ok {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {s : Ξ → Symbol P.h → ℕ} {w : (Fin P.k → Symbol P.h) → Fin n → Symbol P.h} (lin : Lin e w) (top : P.lo ≤ P.clip → ∀ ξ, s ξ 0 ≤ P.clip)
    (c : stroll (v.box B P.clip) P n e S v δ z = true) (cd : ∀ a, a ≠ 0 → Ov B z (fun i => (Pr fun ξ => P.clip - s ξ 0 + s ξ a ≤ i) * (2 ^ S : ℕ)) (· < v.n2 + P.clip)) :
    (Pr fun ξ : Fin n → Ξ => ¬ Nearest w (fun i => s (ξ i)) fun _ => 0) ≤ δ := by
  simp only [stroll, Bool.and_eq_true, decide_eq_true_eq, force_eq] at c
  obtain ⟨⟨⟨o1, o5, o6, o7⟩, h4⟩, h5⟩ := c
  let k := v.box B P.clip
  have b0 : 0 < k.b := Nat.zero_lt_of_lt o5
  have one := NoiseLaw.Has.one b0
  have lt {i} (q : i < v.n2 + P.clip) : i < k.m * (k.l + 1) := by show _ < 1 * (v.n2 + P.clip + 1); omega
  obtain ⟨y, a, q⟩ := walk_le (k := k) o5 (by show _ ≤ 1 * (v.n2 + P.clip + 1); omega) o6 (NoiseLaw.Has.cut b0 _ _) _ _ _ _ _ (((one.mul (2 ^ v.c)).shl v.L0).take v.n2)
    (by show 2 ^ v.c * 1 < _; rw [Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_of_succ_lt o5)) (fun i q => by
      simp only [pk, sh, ite_eq_left q]; split
      · rw [Rat.zero_mul]; exact Rat.le_refl
      · rw [un, ite_eq_left (lt (by omega)), Nat.mul_one, cast2, Rat.one_mul]; exact Rat.le_refl) (by simp) h5
  have a := Rat.le_of_mul_le_mul_right (Rat.le_trans a (of_decide_eq_true q)) (pow_pos (by decide) _)
  simp only [chF_eq, Nat.zero_add] at a
  refine Rat.le_trans (Up.words lin s (top o1) fun t ne i q => ?_) a
  obtain ⟨x, hx, r⟩ := cd t ne
  obtain ⟨x, hx, r⟩ := Ov.pick (k := k) (n := k.l) ⟨x, hx, fun i z => r i z.1⟩ (.flat b0 fun i z => ⟨lt z, mul_le_of_le_one_left Rat.natCast_nonneg (Checks.pr1 _)⟩)
  have j := NoiseLaw.Has.le b0 ((hx.take (v.n2 + P.clip)).mul _) ((((NoiseLaw.Has.cut b0 _ _).conv one v.nd).take (v.n2 + P.clip)).mul _) h4 i
  try dsimp only at j
  rw [ite_eq_left q, ite_eq_left q] at j
  have j := Rat.le_trans (mul_le_mul_of_nonneg_left (r i q) Rat.natCast_nonneg) (Rat.natCast_mul .. ▸ Rat.natCast_le_natCast.2 j)
  try dsimp only at j
  rw [Rat.mul_comm, Rat.mul_assoc, ← Rat.natCast_mul, ← Nat.pow_add, ← Nat.add_sub_cancel' o7, Nat.pow_add, Nat.add_sub_cancel' o7, Rat.natCast_mul, Rat.natCast_mul, ← Rat.mul_assoc, Rat.mul_comm, cast2 v.c] at j
  simp only [sh_ind]
  exact Rat.le_trans (Rat.le_of_mul_le_mul_left j (Rat.natCast_pos.2 (Nat.two_pow_pos _))) (cv_le i)
variable {Ω : Type} {w : Ω → ℕ} {σ : Fin G → Num h u → Symbol b} {f : Symbol 32 → Symbol h → Symbol h}
/-- This bounds the mean of the probability of `E g` over the value `g` that determines the
multiplier. -/
theorem spread (t : Mult f) {a : Symbol h} (ne : a ≠ 0) (ζ : Cols Ω G b l) {E : Symbol 32 → Symbol h → Prop} (e : ∀ g p, E g p → ∃ r, f g a = r.1 ∧ Near l w σ ζ y r) :
    (avg fun g => Pr (E g)) * (2 ^ 32 : ℕ) ≤ (2 ^ 32 / (2 ^ h - 1) + 1 : ℕ) * (cn (Near l w σ ζ y) : ℕ) := by
  rw [avg_def, Rat.mul_assoc, ← Up.card_sy, Rat.inv_mul_cancel _ (Rat.ne_of_gt cast_card_pos), Rat.mul_one, cn_eq, Finset.mul_sum]
  have nn (p q : Prop) := Rat.mul_nonneg (ind_nonneg p) (ind_nonneg q)
  refine Rat.le_trans (Finset.sum_le_sum (g := fun g => ∑ r, ind (f g a = r.1) * ind (Near l w σ ζ y r)) fun g _ => avg_le_const fun p => ?_) (Rat.le_trans (le_of_eq (Finset.sum_comm)) (Finset.sum_le_sum fun r _ => ?_))
  · by_cases q : E g p
    · obtain ⟨r, x, z⟩ := e g p q
      exact Rat.le_trans (le_of_eq (by rw [ind_pos q, ind_pos x, ind_pos z, Rat.mul_one])) (Finset.single_le_sum (fun _ _ => nn _ _) (Finset.mem_univ r))
    · rw [ind_neg q]; exact Finset.sum_nonneg fun _ _ => nn _ _
  · rw [← Finset.sum_mul, ← cn_eq]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (t.even a _ ne)) (ind_nonneg _)
/-- The sum that `acc` forms does not depend on the check that is applied to it. -/
theorem acc_end (φ) : ∀ X d z, ∃ z', ∀ fin, acc φ fin X d z = fin z'
  | [], _, z => ⟨z, fun _ => rfl⟩
  | x :: X, d, z => (acc_end φ X (d + 1) (z.add (φ d x))).imp fun _ q fin => Eq.trans (by simp only [acc, force_eq]) (q fin)
theorem tot_top {x : Fin G → ℕ} (q : ∀ c, x c ≤ l) : ∑ i, x i ≤ G * l := by
  simpa using Finset.sum_le_card_nsmul .univ x l fun c _ => q c
/-- **The second polynomial is the nearest**, except with probability `δ`, if the certificate
passes. -/
theorem four {run} (fd : Diag G b P.h 0 l s As B S (v.n2 + P.clip) run) (o : P.clip = G * l) (c : run (cert4 P n e B S v δ) = true) : Beat P G b l 0 s As n e δ := fun Ω _ _ w σ f sp m t _ lin => by
  obtain ⟨x, A, c, hA, a⟩ := fd _ c
  simp only [cert4, Bool.and_eq_true, Nat.beq_eq] at c
  refine stroll_ok lin (fun _ _ => by unfold sc; omega) c.2 fun r ne => ⟨_, (hA.shr 1).mul _, fun i q => Rat.le_trans ?_ (scale Rat.le_refl (a Ω w σ sp m _ (by omega)))⟩
  have k := lift (E := fun ξ => P.clip - sc P.lo P.clip w σ f ξ 0 + sc P.lo P.clip w σ f ξ r ≤ i) (fun _ => True) _ fun ζ _ => spread (w := w) (σ := σ) (y := wt l w ζ + (1 + i) - G * l) t ne ζ fun g p z => by
    obtain ⟨e, -, j⟩ := best (lo := P.lo) (clip := P.clip) (w := w) (σ := σ) t (ζ.1, ζ.2, p, g)
    have : _ ≤ max P.lo (min P.clip (wt l w ζ)) := self m t (ζ.1, ζ.2, p, g)
    refine ⟨_, (j r).1.symm, if y : _ then (j r).2 _ y ⟨ne, by omega⟩ else ⟨(j r).1 ▸ mt (t.inj _ _) ne, Nat.lt_of_le_of_lt (tot_top fun c => ?_) (o ▸ Nat.not_le.1 y)⟩⟩
    split; exact sp.1 _; exact cn_le _
  simp only [true_and, ind_pos trivial, Rat.one_mul, avg_mul] at k
  (try dsimp only)
  rw [Nat.pow_add, Rat.natCast_mul, ← Rat.mul_assoc, ← Rat.mul_assoc, cast2 S]
  exact Rat.mul_le_mul_of_nonneg_right k (two0 _)
end ShannonKEM.Slots.InnerBlock
