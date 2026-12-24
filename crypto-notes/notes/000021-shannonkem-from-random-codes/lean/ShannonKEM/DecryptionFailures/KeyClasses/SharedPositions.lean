import ShannonKEM.DecryptionFailures.KeyClasses.OnesInASet
/-! This file bounds the probability that `l` independent uniform vectors of weight `t` fail either
of the overlap test's two conditions on shared ones. The theorem `shared` treats the event that some
vector has more than `o` ones in positions of multiplicity at least two, and `paired` the event that
some two of the vectors have more than `o` ones in common. Both bounds are multiples of a binomial
tail `tl`. -/
noncomputable section
namespace ShannonKEM.Overlaps
open Classical Counting Basic
variable {κ ι Ω : Type} {t o l : ℕ} {y c : ℚ}
attribute [local irreducible] avg
/-- This is the probability of at least `T` successes in `m` independent trials, each of which
succeeds with probability `x / (x + y)`. -/
def tl (m x y T : ℕ) : ℚ := 1 - (1 - x / (x + y : ℕ)) ^ m * Evaluation.ws m x y T fun _ c _ => c
/-- Elementary facts on the probability `x / (x + y)`. -/
theorem frac {x y : ℕ} (hy : 0 < y) : (0 : ℚ) ≤ x / (x + y : ℕ) ∧ (0 : ℚ) ≤ 1 - x / (x + y : ℕ) ∧ (x : ℚ) / (x + y : ℕ) * (x + y : ℕ) = x ∧ (x : ℚ) / y * (1 - x / (x + y : ℕ)) = x / (x + y : ℕ) := by
  have y0 : (0 : ℚ) < y := mod_cast hy
  have rest : 1 - (x : ℚ) / (x + y) = y / (x + y) := by field_simp; ring
  rw [Nat.cast_add, rest]
  exact ⟨by positivity, by positivity, by field_simp, by field_simp⟩
/-- The formula `tl`, which the kernel evaluates, is the upper tail of the binomial distribution. -/
theorem tl_eq (m x T : ℕ) {y : ℕ} (hy : 0 < y) : (Bn (x / (x + y : ℕ)) (1 - x / (x + y : ℕ)) m fun j => ind (T ≤ j)) = tl m x y T := by
  obtain ⟨c0, c1, -, e⟩ := frac (x := x) hy
  have L := law_Bn c0 ((Rat.le_iff_sub_nonneg _ _).2 c1) m
  rw [Bn_congr m (g := fun j => 1 - if j < T then 1 else 0) fun j _ => by
    by_cases q : T ≤ j
    · rw [ind_pos q, ite_eq_right (by omega)]; decide +kernel
    · rw [ind_neg q, ite_eq_left (by omega)]; decide +kernel, L.sub, L.const, Bn_head fun _ => 1, tl, Evaluation.ws_eq hy, Finset.mul_sum]
  simp only [Rat.one_mul, Evaluation.pm_eq e]
/-- If the set `S` has at most `x` positions, then a uniform vector of weight `t` has more than `o`
ones in `S` with probability at most `tl t x y (o + 1)`, where `x + y + t` is the length of the
vector and `y` is positive. -/
theorem meets [Fintype κ] (S : κ → Prop) {x y : ℕ} (hy : 0 < y) (hn : x + y + t = Nat.card κ) (hS : cn S ≤ x) : (Pr fun f : OfWeight κ t => ¬ (cn fun z => f.1 z = 1 ∧ S z) ≤ o) ≤ tl t x y (o + 1) := by
  obtain ⟨c0, c1, e, -⟩ := frac (x := x) hy
  rw [← tl_eq t x (o + 1) hy]
  refine Rat.le_trans (avg_le fun f => ind_le Nat.lt_of_not_le) (hits S c0 c1 ?_ (by omega) t (Nat.le_refl t) (fun j => ind (o + 1 ≤ j)) fun _ => ind_le Nat.le_succ_of_le)
  rw [← Nat.cast_sub (by omega), show Nat.card κ - t = x + y by omega, e]; exact Rat.natCast_le_natCast.2 hS
/-- A position in which only vector `i` can have a one has multiplicity at most 1. -/
theorem mu_le [Fintype ι] (a : ι → κ → Bit) {x : κ} {i : ι} (h : ∀ k, a k x = 1 → k = i) : mu a x ≤ 1 :=
  Finite.card_le_one_iff_subsingleton.2 ⟨fun u v => Subtype.ext ((h _ u.2).trans (h _ v.2).symm)⟩
/-- Condition (ii) of the overlap test rarely fails. Once the other vectors are fixed, they occupy
at most `(l - 1) t` positions, and a vector rarely has more than `o` ones there. -/
theorem shared [Fintype κ] {y : ℕ} (hy : 0 < y) (hn : (l - 1) * t + y + t = Nat.card κ) :
    (Pr fun e : Fin l → OfWeight κ t => ¬ ∀ i, Nat.card {x // (e i).1 x = 1 ∧ 2 ≤ Scheme.onesAt (fun i => (e i).1) x} ≤ o) ≤ tl t ((l - 1) * t) y (o + 1) * l := by
  have := word_ne (κ := κ) (t := t) (by omega)
  refine (union (fun i (e : Fin l → OfWeight κ t) => ¬ Nat.card {x // (e i).1 x = 1 ∧ 2 ≤ Scheme.onesAt (fun i => (e i).1) x} ≤ o) (fun _ => Classical.not_forall.1)
    (c := tl t ((l - 1) * t) y (o + 1)) fun i => ?_).trans_eq (by rw [Nat.card_fin])
  rw [Pr, avg_set i]
  refine avg_le_const fun e => Rat.le_trans ?_ (meets (fun x => ∃ k : {k // k ≠ i}, (e k.1).1 x = 1) hy hn ?_)
  · refine avg_le fun f => ind_le fun q r => q (Nat.le_trans (cn_mono fun x ⟨u, v⟩ => ?_) r)
    refine ⟨by simpa only [Function.update_apply, ite_true] using u, byContradiction fun z => ?_⟩
    have := mu_le (fun k => (Function.update e i f k).1) (x := x) (i := i) fun k w => byContradiction fun ne => z ⟨⟨k, ne⟩, by simpa only [Function.update_apply, ite_eq_right ne] using w⟩
    exact absurd ((v.trans_eq (Scheme.onesAt_eq _ x)).trans this) (by decide)
  · have := held_le (fun k : {k // k ≠ i} => (e k.1).1) fun k => (e k.1).2
    rwa [show Nat.card {k // k ≠ i} = l - 1 by simp] at this
/-- Condition (iii) of the overlap test rarely fails, by a union bound over the ordered pairs of
vectors. -/
theorem paired [Fintype κ] {y : ℕ} (hy : 0 < y) (hn : t + y + t = Nat.card κ) :
    (Pr fun e : Fin l → OfWeight κ t => ¬ ∀ i j, i ≠ j → Nat.card {x // (e i).1 x = 1 ∧ (e j).1 x = 1} ≤ o) ≤ tl t t y (o + 1) * (l - 1) * l := by
  have := word_ne (κ := κ) (t := t) (by omega)
  refine Rat.le_trans (union (fun i (e : Fin l → OfWeight κ t) => ∃ j : {j // j ≠ i}, ¬ Nat.card {x // (e i).1 x = 1 ∧ (e j.1).1 x = 1} ≤ o) (c := tl t t y (o + 1) * (l - 1))
    (fun e q => byContradiction fun z => q fun i j ne => byContradiction fun w => z ⟨i, ⟨j, ne.symm⟩, w⟩) fun i => ?_) (le_of_eq (by rw [Nat.card_fin]))
  rw [show (l - 1 : ℚ) = Nat.card {j // j ≠ i} by simp [Nat.cast_sub i.pos]]
  refine union (fun (j : {j // j ≠ i}) (e : Fin l → OfWeight κ t) => ¬ Nat.card {x // (e i).1 x = 1 ∧ (e j.1).1 x = 1} ≤ o) (fun _ => id) fun j => ?_
  rw [Pr, avg_set i]
  refine avg_le_const fun e => Rat.le_trans ?_ (meets (fun x => (e j.1).1 x = 1) hy hn (Nat.le_of_eq (e j.1).2))
  refine avg_le fun f => ind_le fun q r => q (Nat.le_trans (cn_mono fun x u => ?_) r)
  simpa only [Function.update_apply, ite_true, ite_eq_right j.2] using u
end ShannonKEM.Overlaps
