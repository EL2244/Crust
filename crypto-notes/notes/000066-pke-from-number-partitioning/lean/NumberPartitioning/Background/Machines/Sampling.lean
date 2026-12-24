import NumberPartitioning.Background.Machines.Reals
import Shared.Cryptography.Approximate
import Shared.Cryptography.Noise.Sampling
import Shared.Probability.Sampling
import Shared.LinearAlgebra.Estimates

/-!
# Rejection sampling in polynomial time

The library's judgement `PApprox e μ` says that `μ a` can be drawn from fair coins to within `2 ^ (-t)`, in time polynomial
in `t` and the length of the code `e a`. By rejection sampling this holds for a uniform element of any dense set that can be
recognized, and for any law on a small set whose probabilities can be computed.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

universe u
variable {α : Type u} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {μ ν : ∀ a, Law (X a)} {k n q : α → ℕ}

attribute [ptime] Noise.btime_num

@[ptime] theorem ptime_binaryDigits (hk : PTime e k) (hn : BTime e n) : PTime e fun a => bin (k a) (n a) :=
  .lam (.fin hk) (.ite (.eq (BTime.testBit hn.weaken (by ptime)) (.const true)) (.const 1) (.const 0))

/-- A law can be drawn to any precision if better and better approximations to it can. -/
theorem papprox_of_limit {ρ : ∀ a, ℕ → Law (X a)} (h : PApprox (ext e fun _ => ℕ) fun p => ρ p.1 p.2)
    (close : ∀ a t, Close (1 / 2 ^ t) (ρ a t) (μ a)) : PApprox e μ := by
  have next : PTime (ext e fun _ => ℕ) fun p => p.2 + 1 := by ptime
  obtain ⟨σ, hσ, near⟩ := (h.pull (fun p : Σ _ : α, ℕ => ⟨p.1, p.2 + 1⟩) (ptree_ext.node next)).exists_sample next
  refine ⟨σ, hσ, fun p => ((near p).trans (close p.1 (p.2 + 1))).mono ?_⟩
  rw [pow_succ, ← div_div, add_halves]

/-! ## Rejection -/

/-- Draw until the sample passes a test, which it does with probability at least `1 / n`. -/
theorem papprox_cond {E : ∀ a, X a → Prop} (h : PApprox e μ) (hE : PDec (ext e X) fun p => E p.1 p.2) (hn : PTime e n)
    (likely : ∀ a, 1 ≤ n a * (μ a).pr (E a)) : PApprox e fun a => (μ a).cond (E a) := by
  classical
  refine papprox_of_limit (ρ := fun a t => (μ a).bind fun fallback =>
    ((μ a).iid (Fin (n a * t))).map fun x => ((List.ofFn x).find? (E a ·)).getD fallback) (by ptime) fun a t => ?_
  have half : (1 - (μ a).pr (E a)) ^ n a ≤ 1 / 2 := (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans
    ((Real.exp_le_exp.2 (neg_le_neg (likely a))).trans Real.exp_neg_one_lt_half.le)
  have rare : (1 - (μ a).pr (E a)) ^ (n a * t) ≤ 1 / 2 ^ t := by
    rw [pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (Law.pr_le_one _ _)) _) half t
  simpa only [Law.bind_const] using Close.bind (μ a) fun fallback =>
    ((μ a).close_iid_find? (E a) (n a * t) fallback).mono rare

/-- **Rejection sampling** with a randomized test. A sample passes with probability `z ≥ 1 / n`, and then has the law `ν`. -/
theorem papprox_of_rejection {test : ∀ a, X a → Law Bool} (z : α → ℝ) (h : PApprox e μ)
    (htest : PApprox (ext e X) fun p => test p.1 p.2) (hn : PTime e n) (likely : ∀ a, 1 ≤ n a * z a)
    (passes : ∀ a φ, ((μ a).ex fun x => (test a x).mass true * φ x) = z a * (ν a).ex φ) : PApprox e ν := by
  let trial (a : α) : Law (X a × Bool) := (μ a).bind fun x => (test a x).map fun b => (x, b)
  have htrial : PApprox e trial :=
    h.bind (f := fun a x => (test a x).map fun b => (x, b))
      (htest.map (f := fun p b => (p.2, b)) (PTime.var.weaken.pair .var))
  have accepted (a) (φ : X a → ℝ) : ((trial a).ex fun v => if v.2 = true then φ v.1 else 0) = z a * (ν a).ex φ :=
    ((μ a).ex_congr fun x => ((test a x).ex_ite (· = true) (φ x) 0).trans (by rw [mul_zero, add_zero]; rfl)).trans
      (passes a φ)
  have rate (a) : ((trial a).pr fun v => v.2 = true) = z a := by
    rw [Law.pr_eq, accepted a fun _ => 1, Law.ex_const, mul_one]
  refine ((papprox_cond (E := fun _ v => v.2 = true) htrial (by ptime) hn fun a => (rate a).symm ▸ likely a).map
    (f := fun _ v => v.1) (by ptime)).congr fun a => Law.ext' fun φ => ?_
  have pos : 0 < z a := pos_of_mul_pos_right (one_pos.trans_le (likely a)) (Nat.cast_nonneg _)
  rw [Law.ex_map, Law.ex_cond (pos.trans_eq (rate a).symm), accepted, rate, mul_div_cancel_left₀ _ pos.ne']

/-! ## Uniform elements -/

/-- A uniform element of a set of strings, if membership can be tested and at least one string in `n` is a member. -/
theorem papprox_of_dense {Ω : α → Type} [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] {write : ∀ a, Ω a → Str (k a)}
    {member : ∀ a, Str (k a) → Bool} (hk : PTime e k) (hn : PTime e n) (injective : ∀ a, (write a).Injective)
    (test : PApprox (ext e fun a => Str (k a)) fun p => Law.pure (member p.1 p.2))
    (range : ∀ a x, member a x = true ↔ ∃ ω, write a ω = x) (dense : ∀ a, 2 ^ k a ≤ n a * Nat.card (Ω a)) :
    PApprox e fun a => law (write a) := by
  refine papprox_of_rejection (test := fun a x => Law.pure (member a x)) (fun a => Nat.card (Ω a) / 2 ^ k a)
    (PApprox.unif (.str hk)) test hn (fun a => ?_) fun a φ => ?_
  · rw [← mul_div_assoc, one_le_div (by positivity)]
    exact_mod_cast dense a
  · have := Fintype.ofFinite (Ω a)
    have members : ∑ x, (Law.pure (member a x)).mass true * φ x = ∑ ω, φ (write a ω) := by
      simp only [Law.mass_pure, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, ← Finset.sum_image (f := φ) fun _ _ _ _ eq => injective a eq]
      exact Finset.sum_congr (Finset.ext fun x => by simp [range]) fun _ _ => rfl
    have strings : (Fintype.card (Str (k a)) : ℝ) = 2 ^ k a := by simp
    have pos : (Fintype.card (Ω a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [ex_law, ex_unif, ex_unif, members, strings, Nat.card_eq_fintype_card]
    field_simp

/-- A uniform residue, in binary. -/
theorem papprox_residue [∀ a, NeZero (q a)] (hq : BTime e q) : PApprox e fun a => law (Binary.mk : ZMod (q a) → _) := by
  have hk : PTime e fun a => (q a).log2 + 1 := hq.log2.addNat (.const 1)
  have read (a) (x : ZMod (q a)) : num (bin ((q a).log2 + 1) x.val) = x.val := num_bin (x.val_lt.trans Nat.lt_log2_self)
  have value : BTime (ext e fun a => Str ((q a).log2 + 1)) fun p => num p.2 := Noise.btime_num hk.weaken .var
  have written : PApprox e fun a => law fun x : ZMod (q a) => bin ((q a).log2 + 1) x.val := by
    refine papprox_of_dense (member := fun a x => num x < q a) hk (.const 2)
      (fun a x y eq => ZMod.val_injective _ (by rw [← read a x, ← read a y]; exact congrArg num eq))
      (.pure (.decide (.ltBinary value hq.weaken))) (fun a x => ?_) fun a => ?_
    · rw [decide_eq_true_eq]
      exact ⟨fun lt => ⟨num x, by rw [ZMod.val_natCast_of_lt lt, bin_num]⟩,
        fun ⟨y, eq⟩ => by rw [← eq, read]; exact y.val_lt⟩
    · rw [Nat.card_eq_fintype_card, ZMod.card, pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (NeZero.ne _))
  refine (written.map (f := fun a x => Binary.mk (num x : ZMod (q a))) (BTime.natCastZMod hq.weaken value)).congr fun a => ?_
  simp [law_map, read]

/-- A uniform residue, in unary. -/
@[ptime] theorem puniform_zmod [∀ a, NeZero (q a)] (hq : PTime e q) : PUniform e fun a => ZMod (q a) := by
  have binary : BTime (ext e fun a => Binary (ZMod (q a))) fun p => p.2.val := .val .var
  have unary : PTime (ext e fun a => Binary (ZMod (q a))) fun p => p.2.val := binary.ptimeZMod hq.weaken.pbound
  exact ⟨inferInstance, inferInstance, ((papprox_residue hq.btime).map (Y := fun a => ZMod (q a))
    (f := fun a (x : Binary (ZMod (q a))) => x.val) unary).congr fun _ => rfl⟩

@[ptime] theorem puniform_fin [∀ a, NeZero (n a)] (hn : PTime e n) : PUniform e fun a => Fin (n a) := by
  refine ⟨inferInstance, inferInstance, (PApprox.law (f := fun a (x : ZMod (n a)) => (⟨x.val, x.val_lt⟩ : Fin (n a)))
    (puniform_zmod hn) PTree.self.snd).congr fun a => (law_bijective ⟨?_, ?_⟩).symm⟩
  · exact fun _ _ eq => ZMod.val_injective _ (congrArg Fin.val eq)
  · exact fun i => ⟨i.val, Fin.ext (ZMod.val_natCast_of_lt i.2)⟩

/-! ## Laws with computed probabilities -/

/-- A coin whose bias can be computed. -/
theorem papprox_coin {w : α → ℝ} (hw : PReal e w) (nonneg : ∀ a, 0 ≤ w a) (le_one : ∀ a, w a ≤ 1) :
    PApprox e fun a => coin (w a) := by
  obtain ⟨n, hn, close⟩ := (hw.pull _ (ptree_ext (e := e) (ι := fun _ => ℕ))).exists_nat .var
  have dyadic := psample_dyadic (hn.minNat ((BTime.const 2).powNat .var)) PTime.var
  have bit : PApprox e fun a => bernoulliBit (w a) := by
    refine papprox_of_limit (ρ := fun a t => bernoulliBit ((min (n ⟨a, t⟩) (2 ^ t) : ℕ) / 2 ^ t)) dyadic.approx fun a t => ?_
    have pos : (0 : ℝ) < 2 ^ t := by positivity
    have near : |n ⟨a, t⟩ / 2 ^ t - w a| ≤ 1 / 2 ^ t := close ⟨a, t⟩ (nonneg a)
    have clamp : ((min (n ⟨a, t⟩) (2 ^ t) : ℕ) / 2 ^ t : ℝ) = min (n ⟨a, t⟩ / 2 ^ t : ℝ) 1 := by
      push_cast
      rw [← min_div_div_right pos.le, div_self pos.ne']
    refine Close.map (statDist_le_iff.1 ?_) _
    rw [clamp, statDist_coin (le_min (by positivity) zero_le_one) (min_le_right _ _) (nonneg a) (le_one a)]
    rcases le_total (n ⟨a, t⟩ / 2 ^ t : ℝ) 1 with le | le
    · rwa [min_eq_left le]
    · rw [min_eq_right le, abs_of_nonneg (sub_nonneg.2 (le_one a))]
      linarith [(abs_le.1 near).2]
  refine (bit.map (f := fun _ b => decide (b = 1)) (.decide (.eq .var (.const 1)))).congr fun a => Law.ext' fun φ => ?_
  exact (coin (w a)).ex_congr fun b => congrArg φ (by cases b <;> rfl)

/-- A law on a small set, if its probabilities can be computed: draw a uniform element, and keep it with its probability. -/
theorem papprox_of_mass [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] (uniform : PUniform e X)
    (card : PTime e fun a => Fintype.card (X a)) (mass : PReal (ext e X) fun p => (ν p.1).mass p.2) : PApprox e ν := by
  refine papprox_of_rejection (test := fun a x => coin ((ν a).mass x)) (fun a => 1 / Fintype.card (X a))
    (PApprox.unif uniform) (papprox_coin mass (fun _ => Law.mass_nonneg _ _) fun _ => Law.mass_le_one _ _) card
    (fun a => (mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).ge) fun a φ => ?_
  simp only [mass_coin (Law.mass_nonneg _ _) (Law.mass_le_one _ _), ↓reduceIte]
  rw [ex_unif, Law.ex_eq_sum_mass, one_div_mul_eq_div]

end NumberPartitioning
