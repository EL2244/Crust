import EKEX.Definitions.Run
import EKEX.Run.Uniform
import Shared.Probability.Computing.Sums

/-!
# The noise in a sample

A uniform noise vector has uniform signs. So its dot product with any sign vector is a sum of `ℓ₁` independent terms ±1
and `ℓ₂` independent terms ±2.
-/

noncomputable section
namespace EKEX.Threshold
open EKEX.Run Finset

variable {p : ℕ} [Modulus p] {n ℓ₁ ℓ₂ : ℕ}

/-- The law of I + 2I', for independent I and I' that count the heads among `ℓ₁` and `ℓ₂` fair coins. -/
def weightedHeads (ℓ₁ ℓ₂ : ℕ) : Law ℕ :=
  ((law fun b : Bool => b.toNat).sumIid ℓ₁).addIndep ((law fun b : Bool => 2 * b.toNat).sumIid ℓ₂)

/-- The law of a sum of `ℓ₁` terms ±1 and `ℓ₂` terms ±2. -/
def signedSum (p ℓ₁ ℓ₂ : ℕ) : Law (ZMod p) := (weightedHeads ℓ₁ ℓ₂).map fun k : ℕ => 2 * k - (ℓ₁ + 2 * ℓ₂)

theorem eq_lee_or_eq_neg_lee (x : ZMod p) : x = lee x ∨ x = -lee x := by
  rw [lee, ZMod.natCast_natAbs_valMinAbs]
  split_ifs <;> simp

theorem lee_sign_mul (b : Bool) (x : ZMod p) : lee (sign b * x) = lee x := by
  cases b <;> simp [sign, lee, ZMod.natAbs_valMinAbs_neg]

/-- One more term, of size 0, 1 or 2. -/
theorem ex_signedSum_step {c : ℕ} (small : c ≤ 2) (φ : ZMod p → ℝ) :
    ((signedSum p ℓ₁ ℓ₂).ex fun x => (φ (c + x) + φ (-c + x)) / 2) =
      (signedSum p (ℓ₁ + if c = 1 then 1 else 0) (ℓ₂ + if c = 2 then 1 else 0)).ex φ := by
  interval_cases c
  · simp
  all_goals
    simp only [signedSum, weightedHeads, Law.sumIid_succ, Law.addIndep, Law.ex_map, Law.ex_prod, ex_law, ex_unif_bool,
      ← Law.ex_add, ← Law.ex_div_const, ite_true, ite_false, add_zero, Nat.reduceEqDiff, Bool.toNat_true, Bool.toNat_false]
    refine Law.ex_congr _ fun i => Law.ex_congr _ fun j => ?_
    rw [add_comm (φ _)]
    congr 3 <;> push_cast <;> ring

/-- The sum of the entries of a fixed vector, with uniform signs. -/
theorem ex_sum_signs {e : Fin n → ZMod p} (small : ∀ i, lee (e i) ≤ 2) (S : Finset (Fin n)) (φ : ZMod p → ℝ) :
    ((unif (Fin n → Bool)).ex fun s => φ (∑ i ∈ S, sign (s i) * e i)) =
      (signedSum p #{i ∈ S | lee (e i) = 1} #{i ∈ S | lee (e i) = 2}).ex φ := by
  induction S using Finset.induction_on generalizing φ with
  | empty => simp [signedSum, weightedHeads, Law.addIndep, Law.ex_prod]
  | insert j S new ih =>
    have count (c : ℕ) : #{i ∈ insert j S | lee (e i) = c} = #{i ∈ S | lee (e i) = c} + if lee (e j) = c then 1 else 0 := by
      simp only [card_filter, sum_insert new, add_comm]
    rw [count, count, ← ex_signedSum_step (small j), ← ih, unif_pi, Law.ex_pi_update _ j]
    refine Law.ex_congr _ fun s => ?_
    have old (b : Bool) : ∑ i ∈ S, sign (Function.update s j b i) * e i = ∑ i ∈ S, sign (s i) * e i :=
      sum_congr rfl fun i hi => by rw [Function.update_of_ne fun h : i = j => new (h ▸ hi)]
    simp only [ex_unif_bool, sum_insert new, old, Function.update_self]
    generalize ∑ i ∈ S, sign (s i) * e i = x
    have either := eq_lee_or_eq_neg_lee (e j)
    generalize (lee (e j) : ZMod p) = c at either
    rcases either with h | h <;> simp [sign, h, add_comm]

/-- There are noise vectors. -/
theorem exists_noise (room : ℓ₁ + ℓ₂ ≤ n) :
    ∃ e : Fin n → ZMod p, (∀ i, lee (e i) ≤ 2) ∧ #{i | lee (e i) = 1} = ℓ₁ ∧ #{i | lee (e i) = 2} = ℓ₂ := by
  let size (i : ℕ) : ℕ := if i < ℓ₁ then 1 else if i < ℓ₁ + ℓ₂ then 2 else 0
  have small (i) : size i ≤ 2 := by grind
  have weight (i) : lee (size i : ZMod p) = size i := by
    have := Modulus.large (p := p)
    have := small i
    rw [lee_eq_min, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have count (m : ℕ) : (∑ i ∈ range m, if size i = 1 then 1 else 0) = min m ℓ₁ ∧
      (∑ i ∈ range m, if size i = 2 then 1 else 0) = min (m - ℓ₁) ℓ₂ := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; clear ih weight; grind
  refine ⟨fun i => size i, fun i => (weight i).trans_le (small i), ?_⟩
  have := count n
  simp only [sum_range] at this
  simp only [weight, card_filter]
  omega

/-- A change of signs keeps a noise vector uniform. -/
theorem noise_map_signs (room : ℓ₁ + ℓ₂ ≤ n) (s : Fin n → Bool) :
    ((noise p n ℓ₁ ℓ₂).map fun e i => sign (s i) * e i) = noise p n ℓ₁ ℓ₂ := by
  have twice : Function.Involutive fun (e : Fin n → ZMod p) i => sign (s i) * e i := fun e =>
    funext fun i => by dsimp only; cases s i <;> simp [sign]
  refine uniformOn_map (exists_noise room) (fun e => ⟨fun h => ⟨_, ?_, twice e⟩, ?_⟩) fun _ _ _ _ h => twice.injective h
  · simpa only [lee_sign_mul] using h
  · rintro ⟨e, h, rfl⟩
    simpa only [lee_sign_mul] using h

/-- The law of ⟨e, w⟩, for a uniform noise vector e and any sign vector w. -/
theorem noise_map_dotProduct (room : ℓ₁ + ℓ₂ ≤ n) (w : Fin n → Bool) :
    ((noise p n ℓ₁ ℓ₂).map fun e => e ⬝ᵥ fun i => sign (w i)) = signedSum p ℓ₁ ℓ₂ := by
  ext φ
  have same (s : Fin n → Bool) : ((noise p n ℓ₁ ℓ₂).ex fun e => φ (∑ i, sign (s i) * e i)) =
      (noise p n ℓ₁ ℓ₂).ex fun e => φ (∑ i, e i) := by
    conv_rhs => rw [← noise_map_signs room s, Law.ex_map]
  calc _ = (unif (Fin n → Bool)).ex fun s => (noise p n ℓ₁ ℓ₂).ex fun e => φ (∑ i, sign (s i) * e i) := by
        simp only [Law.ex_map, dotProduct, mul_comm _ (sign _ : ZMod p), same, Law.ex_const]
    _ = (noise p n ℓ₁ ℓ₂).ex fun _ => (signedSum p ℓ₁ ℓ₂).ex φ := by
        rw [Law.ex_comm]
        refine Law.ex_congr_support _ fun e he => ?_
        obtain ⟨small, ones, twos⟩ := (mem_support_uniformOn (exists_noise room)).mp he
        rw [ex_sum_signs small, ones, twos]
    _ = _ := Law.ex_const _ _

end EKEX.Threshold
