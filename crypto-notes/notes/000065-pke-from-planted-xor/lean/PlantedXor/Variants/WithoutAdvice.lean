import PlantedXor.Variants.TableSize
import PlantedXor.Variants.ZeroSum
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.Blocks
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-!
# The assumption of Christ and Gunn

The maps of Lemma 9.3(a) and (b) can be computed in polynomial time, so they also serve for attackers without advice.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Matrix

namespace Variants
variable {L t : ℕ → ℕ}

theorem psample_disguise {β : Type} {e : β → Tree} {L M : β → ℕ} {ρ : ∀ b, Law (Str (M b))}
    {H : ∀ b, Matrix (Fin (L b)) (Fin (M b)) F2} (hL : PTime e L) (hM : PTime e M) (hρ : PSample e ρ) (hH : PTime e H) :
    PSample e fun b => (ρ b).bind fun r => disguise r (H b) := by
  unfold disguise
  polytime

theorem ppt_disguise {A : ∀ M, Instance (L M) M → Law F2} (hA : PPT A) {ρ : ∀ M, Law (Str M)} (hρ : PSample enc ρ) :
    PPT fun M (H : Matrix (Fin (L M)) (Fin M) F2) => ((ρ M).bind fun r => disguise r H).bind (A M) := by
  have strings : PTime (ext enc fun M => Matrix (Fin (L M)) (Fin M) F2) fun p => p.1 := PTime.self.weaken
  have length : PTime (ext enc fun M => Matrix (Fin (L M)) (Fin M) F2) fun p => L p.1 :=
    .of_listed_fin (PTime.rows (PTime.var (e := enc) (ι := fun M => Matrix (Fin (L M)) (Fin M) F2))).listed
  have disguised : PSample (ext enc fun M => Matrix (Fin (L M)) (Fin M) F2) fun p =>
      (ρ p.1).bind fun r => disguise r p.2 := psample_disguise length strings (hρ.pull _ ptree_ext) .var
  have tested := disguised.bind (f := fun p : Σ M, Matrix (Fin (L M)) (Fin M) F2 => A p.1) (hA.call strings.weaken .var)
  exact ppt_iff.2 tested

/-- Lemma 9.3(b) for attackers without advice. -/
theorem uniformly_planted_of_zeroSum
    (h : UniformlyIndistinguishable (fun M => zeroSum (L M) M (t M)) fun _ => unif _)
    (weight : ∀ᶠ M in atTop, 0 < t M ∧ t M ≤ M) :
    UniformlyIndistinguishable (fun M => planted (L M) M (t M)) fun _ => unif _ := by
  intro A hA
  have random := h _ (ppt_disguise hA (ρ := fun M => unif (Str M)) (by ptime))
  have empty := h _ (ppt_disguise hA (ρ := fun M => .pure 0) (by ptime))
  refine ((random.add random).add empty).of_le (weight.mono fun M weight => ?_)
  have gap (ρ : Law (Str M)) :
      advantage (fun H => (ρ.bind fun r => disguise r H).bind (A M)) (zeroSum (L M) M (t M)) (unif _) =
        |ρ.ex fun r => (((zeroSum (L M) M (t M)).bind (disguise r)).ex fun x => (A M x).pr (· = 1)) -
          ((unif _).bind (disguise r)).ex fun x => (A M x).pr (· = 1)| := by
    simp only [advantage, Law.pr_bind, Law.ex_bind, Law.ex_sub, Law.ex_comm ρ]
  dsimp only
  rw [gap, gap, ← two_mul, advantage, abs_abs]
  exact advantage_le_of_zeroSum weight.1 weight.2 fun x => (A M x).pr (· = 1)

/-- Cuts an instance down to the given dimensions, or fills it up with zeros. -/
def resize (L' M' : ℕ) {L M : ℕ} (x : Instance L M) : Instance L' M' :=
  (of fun i j => if hi : i.val < L then if hj : j.val < M then x.1 ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0,
    fun i => if hi : i.val < L then x.2 ⟨i, hi⟩ else 0)

theorem resize_eq_shorten {L L' M : ℕ} (le : L' ≤ L) (x : Instance L M) : resize L' M x = shorten le x :=
  Prod.ext (Matrix.ext fun i j => (dite_eq_left (i.2.trans_le le)).trans (dite_eq_left j.2))
    (funext fun i => dite_eq_left (i.2.trans_le le))

/-- Hardness for all `M` gives hardness along a sequence `M w`, with shorter strings, if `w` can be recovered from `M w`. -/
theorem uniformly_along (h : UniformlyIndistinguishable (fun M => planted (L M) M (t M)) fun _ => unif _) {M back : ℕ → ℕ}
    (inverse : ∀ w, back (M w) = w) (grows : Tendsto M atTop atTop) (long : ∀ w, 2 ^ w ≤ L (M w))
    (hback : PTime enc back) (hL : PTime enc fun n => 2 ^ back n) (hM : PTime enc fun n => M (back n))
    {A : ∀ w, Instance (2 ^ w) (M w) → Law F2} (hA : PPT A) (j : ℕ) :
    ∀ᶠ w in atTop, advantage (A w) (planted (2 ^ w) (M w) (t (M w))) (unif _) ≤ 1 / (M w : ℝ) ^ j := by
  have resized {L' M' : ℕ → ℕ} (hL' : PTime enc L') (hM' : PTime enc M') :
      PTime (ext enc fun n => Instance (L n) n) fun p => resize (L' p.1) (M' p.1) p.2 := by
    clear hA h
    have length : PTime (ext enc fun n => Instance (L n) n) fun p => L p.1 :=
      .of_listed_fin (PTime.snd (PTime.var (e := enc) (ι := fun n => Instance (L n) n))).listed
    unfold resize
    polytime
  have small := h (fun n x => A (back n) (resize _ _ x)) (ppt_iff.2 (hA.call hback.weaken (resized hL hM)))
  filter_upwards [grows.eventually (small.abs_le_inv_pow j)] with w small
  refine le_of_eq_of_le ?_ (le_of_abs_le small)
  have same (w' : ℕ) (eq : w' = w) : (fun x : Instance (L (M w)) (M w) => A w' (resize _ _ x)) =
      fun x => A w (shorten (long w) x) := by
    subst eq
    exact funext fun x => congrArg _ (resize_eq_shorten _ x)
  rw [same _ (inverse w), ← planted_map_shorten (long w), ← unif_map_shorten (long w)]
  rfl

end Variants

open Variants in
/-- **The remark after Corollary 9.4.** For a rational `δ`, the assumption of Christ and Gunn implies that of
Corollary 10.5. -/
theorem uniformAssumption_of_zeroSum {δ δ' α : ℝ} {x y : ℕ} (ratio : δ = x / y) (hδ : 0 < δ) (lt : δ < 1) (le : δ ≤ δ')
    (hα : 0 < α)
    (h : UniformlyIndistinguishable (fun M => zeroSum ⌊2 * (M : ℝ) ^ δ'⌋₊ M (Nat.clog 2 M)) fun _ => unif _) :
    UniformAssumption δ α := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp [ratio] at hδ)
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp [ratio] at hδ)
  have less : x < y := by rwa [ratio, div_lt_one (by positivity), Nat.cast_lt] at lt
  -- The exponent of the table size, in the arithmetic of natural numbers.
  have exponent_le (w n : ℕ) : ⌈w / δ⌉₊ ≤ n ↔ w * y ≤ n * x := by
    rw [Nat.ceil_le, ratio, div_div_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 hx)]
    norm_cast
  have exponent (w : ℕ) : ⌈w / δ⌉₊ = (w * y + (x - 1)) / x := eq_of_forall_ge_iff fun n => by
    rw [exponent_le, Nat.div_le_iff_le_mul_add_pred hx, Nat.mul_comm n, Nat.add_le_add_iff_right]
  have inverse (w : ℕ) : Nat.log 2 (tableSize δ w) * x / y = w := by
    rw [tableSize, Nat.log_pow one_lt_two]
    refine Nat.div_eq_of_lt_le ((exponent_le w _).1 le_rfl) ?_
    have := Nat.div_mul_le_self (w * y + (x - 1)) x
    rw [exponent, Nat.add_one_mul]
    omega
  have power {k : ℕ → ℕ} (hk : PTime enc k) (small : ∀ n, k n ≤ Nat.log 2 n) : PTime enc fun n => 2 ^ k n :=
    .powNat (.const 2) hk (PTime.self.succ.pbound.of_le fun n =>
      (Nat.pow_le_pow_right two_pos (small n)).trans (Nat.pow_log_le_add_one 2 n))
  have back : PTime enc fun n : ℕ => Nat.log 2 n * x / y := by ptime
  have grows := tendsto_tableSize hδ
  have few : ∀ᶠ M : ℕ in atTop, Nat.clog 2 M ≤ (M : ℝ) ^ α := by growth
  have planted := uniformly_planted_of_zeroSum h (by growth)
  refine ⟨fun w => Nat.clog 2 (tableSize δ w), PolyTime.polyTimeIn (PTime.polyTime ?_) _, grows.eventually few,
    fun A hA => ?_⟩
  · simp only [tableSize, Nat.clog_pow _ _ one_lt_two, exponent]
    ptime
  · refine uniformly_along planted (back := fun n => Nat.log 2 n * x / y) inverse grows
      (fun w => (Nat.le_floor (two_pow_le_rpow hδ w)).trans (floor_rpow_le le Nat.one_le_two_pow)) back
      (power back fun n => Nat.div_le_of_le_mul (by rw [mul_comm]; gcongr))
      (power (k := fun n => ⌈(Nat.log 2 n * x / y : ℕ) / δ⌉₊) ?_ fun n => (exponent_le _ _).2 (Nat.div_mul_le_self _ _)) hA
    simp only [exponent]
    ptime

end PlantedXor
