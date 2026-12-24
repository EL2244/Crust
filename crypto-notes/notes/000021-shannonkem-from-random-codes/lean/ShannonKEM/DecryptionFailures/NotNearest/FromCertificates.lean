import ShannonKEM.DecryptionFailures.NotNearest.NoNearCodeword
import ShannonKEM.DecryptionFailures.Steps.Ranges
/-! This file uses numerical certificates to bound the probability that another polynomial is at
least as close to the received strings as the correct one. The metric of a symbol is a clipped
minimum over pairs of symbols, and the union bound over these pairs is sharpened by a factor that
accounts for the other pairs with a given first symbol. The main result, `threeE`, derives
`NotNearestBound` when two checks succeed: `certZ`, for this factor, and `cert3E`, run on tables
that satisfy `Feeds`. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon NoiseLaw ShannonKEM.Tables.Metrics
variable {Ω : Type} {G b h u l lo clip z t0 n e s y d B t : ℕ} {ks : List ℕ} {σ : Fin G → Num h u → Symbol b} {w : Ω → ℕ} {f : Symbol 32 → Symbol h → Symbol h} {κ A : ℕ → ℕ} {p : V} {v : Win}
attribute [local irreducible] avg
/-- If the event needs an inner message of the symbol `a` with the property `N`, its probability
over the multiplier is at most the paper's q times the number of all such messages. -/
theorem spread' (t : Mult f) {a : Symbol h} (ne : a ≠ 0) (N : Num h u → Prop) {E : Symbol 32 → Symbol h → Prop} (e : ∀ g p, E g p → ∃ r, f g a = r.1 ∧ N r) :
    (avg fun g => Pr (E g)) * (2 ^ 32 : ℕ) ≤ (2 ^ 32 / (2 ^ h - 1) + 1 : ℕ) * (cn N : ℕ) := by
  rw [avg_def, Rat.mul_assoc, ← Up.card_sy, Rat.inv_mul_cancel _ (Rat.ne_of_gt cast_card_pos), Rat.mul_one, cn_eq, Finset.mul_sum]
  have nn (p q : Prop) := Rat.mul_nonneg (ind_nonneg p) (ind_nonneg q)
  refine Rat.le_trans (Finset.sum_le_sum (g := fun g => ∑ r, ind (f g a = r.1) * ind (N r)) fun g _ => avg_le_const fun p => ?_) (Rat.le_trans (le_of_eq (Finset.sum_comm)) (Finset.sum_le_sum fun r _ => ?_))
  · by_cases q : E g p
    · obtain ⟨r, x, z⟩ := e g p q
      exact Rat.le_trans (le_of_eq (by rw [ind_pos q, ind_pos x, ind_pos z, Rat.mul_one])) (Finset.single_le_sum (fun _ _ => nn _ _) (Finset.mem_univ r))
    · rw [ind_neg q]; exact Finset.sum_nonneg fun _ _ => nn _ _
  · rw [← Finset.sum_mul, ← cn_eq]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (t.even a _ ne)) (ind_nonneg _)
/-- A sum of packed tables represents the sum of their entries. -/
theorem vs_ok {f : ℕ → V} {x : ℕ → ℕ → ℕ} (q : ∀ i, NoiseLaw.Has B (f i) (x i)) : ∀ n, NoiseLaw.Has B (vs f n) fun y => ns (x · y) n
  | 0 => .nil
  | n + 1 => (vs_ok q n).add (q n)
/-- `own` computes the weighted sum of the entries `A (min y (t + i))`. -/
theorem own_ok (b0 : 0 < B) (q : NoiseLaw.Has B p A) : Ov B (own B t n κ p) (fun y => ∑ i ∈ Finset.range n, κ i * (A (min y (t + i)) : ℕ)) (· ≤ t + n) := by
  simp only [own, fv, force_eq]
  refine ⟨_, ((q.take t).mul _).add ((vs_ok (fun i => (((q.shr t).take i).add ((((q.shr t).shr i).conv (NoiseLaw.Has.one (k := ⟨B, 1, n, 0, 0⟩) b0) 1).shl i)).mul (κ i)) n).shl t), fun y o => le_of_eq ?_⟩
  dsimp only
  split
  · rw [Nat.add_zero, Rat.natCast_mul, ns_eq, Rat.mul_comm, Finset.mul_sum]
    exact sum_range_congr _ fun i _ => by rw [Nat.min_eq_left (by omega), Rat.mul_comm]
  · rw [Nat.mul_zero, Nat.zero_add, ns_eq]
    refine sum_range_congr _ fun i _ => (Rat.natCast_mul ..).symm.trans (congrArg (fun x => ((κ i * x : ℕ) : ℚ)) ?_)
    split
    · exact congrArg A (by omega)
    · show _ = 0 + (0 + A (t + i) * un _ (y - t - i))
      rw [un, ite_eq_left (by omega), Nat.min_eq_right (by omega)]; omega
variable [Fintype Ω] [Nonempty Ω] (m : Mds σ) (m' : Mds fun c (r : Num u 0) => σ c (0, r.1)) (c : certZ G b l u lo clip z t0 ks = true)
include m m' c
/-- The sharper union bound. The event needs an inner message of `a` at a distance D below `y`, and
no message of the symbol `fam` below D + ι. The second condition is independent of D, and
contributes the factor that `ks` encodes. -/
theorem core (t : Mult f) {a : Symbol h} (ne : a ≠ 0) {E : BlockInput Ω G b l h → Prop} (ι : ℕ) (fam : Symbol h → Symbol h) (e : ∀ ξ, v.cl (wt l w (ξ.1, ξ.2.1)) = d → E ξ → ∃ r, f ξ.2.2.2 a = r.1 ∧
      (fun D => D < y ∧ D + ι ≤ clip ∧ (lo < D + ι → ∀ e, D + ι ≤ dis (fun c => w (ξ.1 c)) σ ξ.2.1 (fam r.1, e))) (dis (fun c => w (ξ.1 c)) σ ξ.2.1 r))
    (o : ∀ i, (avg fun ξ : Cols Ω G b l => ind (v.cl (wt l w ξ) = d) * (cn (Near l w σ ξ (min y (t0 + 1 + i - ι))) : ℕ)) * 2 ^ v.S ≤ A i) :
    (2 ^ (32 + z) : ℕ) * (At w v d E * 2 ^ v.S) ≤ ∑ i ∈ Finset.range ks.length, ((2 ^ 32 / (2 ^ h - 1) + 1) * ks.getD i 0 : ℕ) * (A i : ℚ) := by
  let N (r : Num h u) (D : ℕ) (X : _ → _ → Fin l → Bit) := (r.1 ≠ 0 ∧ D < y ∧ D + ι ≤ clip) ∧ (lo < D + ι → Clear σ (fam r.1) (σ · r) (D + ι) X)
  have k := lift (E := E) (fun ζ => v.cl (wt l w ζ) = d) _ fun ζ x => spread' t ne (fun r => N r (dis (fun c => w (ζ.1 c)) σ ζ.2 r) ζ.2) fun g p q =>
    let ⟨r, j⟩ := e (ζ.1, ζ.2, p, g) x q; ⟨r, j.1, ⟨j.1 ▸ mt (t.inj _ _) ne, j.2.1, j.2.2.1⟩, fun x e s => Nat.le_trans (j.2.2.2 x e) (Nat.le_of_eq (Finset.sum_congr rfl fun c _ => by rw [ite_eq_right (s c).1, ite_eq_right (s c).1]))⟩
  have key (r) : (avg fun ζ : Cols Ω G b l => ind (v.cl (wt l w ζ) = d) * ind (N r (dis (fun c => w (ζ.1 c)) σ ζ.2 r) ζ.2)) * (2 ^ z : ℕ) ≤
      ∑ i ∈ Finset.range ks.length, (ks.getD i 0 : ℕ) * avg fun ζ : Cols Ω G b l => ind (v.cl (wt l w ζ) = d) * ind (Near l w σ ζ (min y (t0 + 1 + i - ι)) r) := by
    simp only [← avg_mul, ← avg_sum]
    rw [avg_prod, avg_prod, ← avg_mul']
    refine avg_le fun ω => ?_
    simp only [wt, Near]
    rw [apart' (fun c s => s = σ c r) (dis (fun c => w (ω c)) σ · r) (fun D X => ind (v.cl (∑ c, w (ω c)) = d) * ind (N r D X)) (fun X X' q => Finset.sum_congr rfl fun c _ => by rw [q c _ rfl]) fun D X X' q =>
      congrArg (_ * ·) (ind_congr (and_congr_right fun _ => imp_congr_right fun _ => forall_congr' fun e => imp_congr_right fun s => by
        rw [show dis _ σ X _ = dis _ σ X' _ from Finset.sum_congr rfl fun c _ => by rw [q c _ (s c).2]])), ← avg_mul']
    refine avg_le fun X => ?_
    generalize dis _ σ X r = D
    simp only [N, ind_and (r.1 ≠ 0 ∧ D < y ∧ D + ι ≤ clip), avg_mul, Rat.mul_assoc, show ∀ a c : ℚ, a * (ind (v.cl (∑ c, w (ω c)) = d) * c) = ind (v.cl (∑ c, w (ω c)) = d) * (a * c) from fun _ _ => by keep; lin, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    by_cases q : r.1 ≠ 0 ∧ D < y ∧ D + ι ≤ clip
    · rw [ind_pos q, Rat.one_mul]
      exact Rat.le_trans (spare m m' _ _ c q.2.2) (sum_range_le _ fun i _ => mul_le_mul_of_nonneg_left (ind_le fun x => ⟨q.1, by omega⟩) Rat.natCast_nonneg)
    · rw [ind_neg q, Rat.zero_mul]; exact Finset.sum_nonneg fun _ _ => Rat.mul_nonneg Rat.natCast_nonneg (ind_nonneg _)
  have j := Finset.sum_le_sum (s := .univ) fun i _ => key i
  rw [Finset.sum_comm] at j
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← avg_sum, ← cn_eq] at j
  have j := Rat.le_trans (mul_le_mul_of_nonneg_left j (two0 v.S)) (Rat.le_trans (le_of_eq (Finset.mul_sum ..)) (sum_range_le (g := fun i => (ks.getD i 0 : ℕ) * (A i : ℕ)) _ fun i _ => by
    rw [Rat.mul_comm, Rat.mul_assoc]; exact mul_le_mul_of_nonneg_left (o i) Rat.natCast_nonneg))
  generalize 2 ^ 32 / (2 ^ h - 1) + 1 = θ at k ⊢
  simp only [← Rat.mul_assoc, Rat.mul_comm (ind _) θ] at k
  simp only [Rat.mul_assoc, avg_mul] at k
  simp only [Nat.pow_add, Rat.natCast_mul, Rat.mul_assoc, ← Finset.mul_sum]
  have j := mul_le_mul_of_nonneg_left j (Rat.natCast_nonneg (a := θ))
  have k := mul_le_mul_of_nonneg_left k (Rat.mul_nonneg (two0 v.S) (Rat.natCast_nonneg (a := 2 ^ z)))
  rw [At]
  generalize Pr _ = x1 at k ⊢; generalize avg _ = x2 at k j; generalize Finset.sum (M := ℚ) (Finset.range _) _ = x3 at j ⊢; generalize (2 : ℚ) ^ v.S = x4 at *; generalize ((2 ^ z : ℕ) : ℚ) = x5 at *; generalize ((2 ^ 32 : ℕ) : ℚ) = x6 at *
  keep j k; lin
/-- For one noise weight `d`, the table `sideE` bounds the distribution function of the metric of
`a` minus that of 0, shifted by `clip`. -/
theorem sideE_ok (t : Mult f) {a : Symbol h} (ne : a ≠ 0) {k : NoiseLaw.Packed} {x : Line} {R : ℕ → Prop} (hb : k.b = v.B) (b0 : 0 < k.b) (o1 : lo ≤ v.d0 ∧ v.d1 = clip ∧ v.d0 ≤ v.d1 ∧ clip ≤ t0 + ks.length) (o : x.Ok l w σ v d) (r : ∀ i, R i → i < k.m * (k.l + 1)) :
    Ov k.b (sideE k clip (2 ^ (32 + z)) (t0 + 1) ks.length (fun i => (2 ^ 32 / (2 ^ h - 1) + 1) * ks.getD i 0) d x)
      (fun i => (2 ^ (32 + z) : ℕ) * (At (l := l) w v d (fun ξ => clip - sc lo clip w σ f ξ 0 + sc lo clip w σ f ξ a ≤ i) * 2 ^ v.S)) R := by
  obtain ⟨A, _, hA, -, q, -⟩ := o.2
  rw [← hb] at hA
  have z0 (g) : f g 0 = 0 := (t.add g 0 0).trans (ReedSolomon.add_self _)
  have pt (ξ : BlockInput Ω G b l h) (x : v.cl (wt l w (ξ.1, ξ.2.1)) = d) : (sc lo clip w σ f ξ 0 ≤ d ∧ d ≤ clip) ∧ ∃ e, (∀ e', dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 a, e) ≤ dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 a, e') ∧
      sc lo clip w σ f ξ 0 ≤ max lo (dis (fun c => w (ξ.1 c)) σ ξ.2.1 (0, e'))) ∧ min clip (dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 a, e)) ≤ sc lo clip w σ f ξ a := by
    have j (a e) := ciInf_le' (fun e => dis (fun c => w (ξ.1 c)) σ ξ.2.1 (a, e)) e
    obtain ⟨e, i⟩ := ciInf_mem fun e => dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 a, e)
    have := self (lo := lo) (clip := clip) (w := w) m t ξ
    exact ⟨by unfold Win.cl at x; omega, e, fun e' => ⟨Nat.le_trans (Nat.le_of_eq i) (j _ e'), by have := j 0 e'; rw [sc, z0]; omega⟩, by rw [sc, ← i]; exact Nat.le_max_right ..⟩
  let F (y : ℕ) : ℚ := (2 ^ (32 + z) : ℕ) * (At (l := l) w v d (fun ξ => clip - sc lo clip w σ f ξ 0 + sc lo clip w σ f ξ a ≤ y + clip - (d + 1)) * 2 ^ v.S)
  have a1 : Ov k.b _ F fun y => 1 ≤ y ∧ y ≤ clip := (own_ok (t := t0 + 1) (n := ks.length) (κ := fun i => (2 ^ 32 / (2 ^ h - 1) + 1) * ks.getD i 0) b0 hA).imp fun _ s => ⟨s.1, fun y i => Rat.le_trans
    (core (y := y) m m' c t ne 0 id (fun ξ x s => let ⟨_, e, j, _⟩ := pt ξ x; ⟨(_, e), rfl, by omega, by omega, fun _ e' => (j e').1⟩) fun _ => q _ (by omega)) (s.2 y (by omega))⟩
  have a2 : Ov k.b (zero k.b (t0 + 1) ks.length (fun i => (2 ^ 32 / (2 ^ h - 1) + 1) * ks.getD i 0) d x.a) F fun y => (1 ≤ y ∧ y ≤ clip) ∧ y < d + 2 := ⟨_, vs_ok (fun i => (hA.shl _).mul _) _, fun y i => by
    simp only [ns_eq, Rat.natCast_mul (_ * _)]
    refine core (y := y) m m' c t ne (d + 1 - y) (fun _ => 0) (fun ξ x s => let ⟨_, e, j, _⟩ := pt ξ x; ⟨(_, e), rfl, by omega, by omega, fun _ e' => by have := (j e').2; omega⟩) fun j => ?_
    split
    · rw [avg_congr (g := fun _ => 0) fun ζ => by rw [cn_eq, Fintype.sum_eq_zero _ fun r => ind_neg fun z => by have := z.2; omega, Rat.mul_zero], avg_const, Rat.zero_mul]; exact Rat.le_refl
    · rw [show min y _ = y - (d + 1 - (t0 + 1 + j)) by omega]; exact q _ (by omega)⟩
  obtain ⟨A, hA, q⟩ : Ov k.b (cond ((t0 + 1).ble d) (pick k (d + 2) _ _) _) F _ := by cases (t0 + 1).ble d; exact a1; exact a2.pick a1
  simp only [sideE, fv, force_eq]
  refine .pick ⟨_, (((hA.take _).shl clip).shr _).mul 1, fun i s => ?_⟩ (.flat b0 fun i z => ⟨r i z, mass o _⟩)
  by_cases j : clip < d + 1 + i
  · have := q (d + 1 + i - clip) (by omega)
    dsimp only [F] at this ⊢
    rwa [ite_eq_right (by omega), ite_eq_left (by omega), Nat.one_mul, ← show d + 1 + i - clip + clip - (d + 1) = i by omega, show d + 1 + (d + 1 + i - clip + clip - (d + 1)) - clip = d + 1 + i - clip by omega]
  · exact Rat.le_trans (never fun ξ x s => by have := (pt ξ x).1; omega) Rat.natCast_nonneg
omit m m' c in
/-- **The first polynomial is the nearest**, except with probability `δ`, if the certificate passes. -/
theorem threeE {P : Level} {o : Hint} {As δ run} (cz : certZ G b l u P.lo P.clip z t0 ks = true) (fd : Feeds G b P.h u l s As v run) (c : run (cert3E P n e v o z t0 ks δ) = true) :
    NotNearestBound P G b l u s As n e δ := fun Ω _ _ w σ f sp m m' t _ lin => by
  obtain ⟨X, c, a⟩ := fd _ c
  simp only [cert3E, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨o1, o2, o3, b0, o4⟩, c⟩ := c
  obtain ⟨x, q⟩ := acc_end (sideE (o.box v.B P.clip) P.clip (2 ^ (32 + z)) (t0 + 1) ks.length fun i => (2 ^ 32 / (2 ^ P.h - 1) + 1) * ks.getD i 0) X v.d0 ⟨0, 0⟩
  refine stroll_ok lin (fun _ _ => by unfold sc; omega) ((q _).symm.trans c) fun r ne => ?_
  obtain ⟨z', e, ov⟩ := acc_ok (fin := fun y => decide (y = x)) (R := (· < o.n2 + P.clip)) o3
    (fun d x k => sideE_ok (k := o.box v.B P.clip) m m' cz t ne rfl b0 ⟨o1, o2, o3, o4⟩ k fun i z => by show _ < 1 * (o.n2 + P.clip + 1); omega) (a Ω w σ sp m) ((q _).trans (decide_eq_true rfl))
  rw [Nat.pow_add, ← _root_.of_decide_eq_true e]; exact ov
end ShannonKEM.Slots.InnerBlock
