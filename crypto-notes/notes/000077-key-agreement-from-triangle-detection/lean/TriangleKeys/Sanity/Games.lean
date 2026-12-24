import TriangleKeys.Triangles.Limits

/-!
# The games reject broken protocols

Neither half of a security exponent follows from the other. If Bob sends his bit, the parties agree and Eve reads it. If he
keeps it, Eve learns nothing and neither does Alice. And the map of Section 6 is not one-way beyond the cost of a product.
-/

noncomputable section
namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 2048

variable {m : Model} {sizes : Sizes} {σ ν : ℝ}

private theorem eventually_half {ξ : ℝ} (pos : 0 < ξ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ξ) ≤ 1 / 2 := by growth

/-- Bob tosses a coin and sends it. -/
def sendsKey : Protocol Unit Unit F2 := ⟨.pure ((), ()), fun _ => (unif F2).map fun b => (b, b), Prod.snd⟩

/-- Bob tosses a coin and keeps it. -/
def keepsKey : Protocol Unit Unit Unit := ⟨.pure ((), ()), fun _ => (unif F2).map fun b => ((), b), fun _ => 0⟩

theorem sendsKey_works : Works m (fun _ => sendsKey) 0 where
  alice := (HasExponent.of_local (f := fun _ (_ : Unit) => ((), ()))).implemented
  bob := (Samples.step (.unif (X := fun _ => Unit) (Y := fun _ => F2)) fun _ _ b => (b, b)).implemented
  aliceBit := .of_local (f := fun _ (view : Unit × F2) => view.2)
  error := by
    have never : sendsKey.error = 0 := by simp [Protocol.error, sendsKey]
    exact never ▸ Asymptotics.superpolynomialDecay_zero _ _

theorem sendsKey_not_withstands (pos : 0 < σ) : ¬Withstands m sizes (fun _ => sendsKey) σ := by
  rintro ⟨ξ, positive, secure⟩
  have reads : HasExponent m 0 fun _ (transcript : Unit × F2) => .pure transcript.2 := .of_local
  obtain ⟨n, bound, half⟩ := ((secure _ (reads.hasCost pos)).frequently.and_eventually (eventually_half positive)).exists
  norm_num [Protocol.advantage, Protocol.session, sendsKey, Law.pr_pure] at bound
  linarith

theorem sendsKey_not_encryptsManyBits (pos : 0 < σ) : ¬EncryptsManyBits m sizes (fun _ => sendsKey) σ := by
  rintro ⟨small, positive, secure⟩
  obtain ⟨ζ, above, below⟩ := exists_rat_btwn (lt_min positive pos)
  obtain ⟨few, cheap⟩ := lt_min_iff.1 below
  have runs := (Param.size.floor_rpow (q := ζ) (by exact_mod_cast above.le)).mono (one_mul _).le
  let t (n : ℕ) := ⌊(n : ℝ) ^ (ζ : ℝ)⌋₊
  have compares : HasExponent m ζ fun n (p : (Unit × (Fin (t n) → F2)) × Str (t n)) =>
      .pure (if ∀ j, p.1.2 j = p.2 j then (1 : F2) else 0) := .of_local
  have often := ((secure ζ (by exact_mod_cast above) few).2 _ (compares.hasCost cheap)).frequently
  obtain ⟨n, bound, half, one⟩ := (often.and_eventually ((eventually_half above).and (eventually_ge_atTop 1))).exists
  let first : Fin (t n) := ⟨0, Nat.floor_pos.2 (Real.one_le_rpow (by exact_mod_cast one) above.le)⟩
  have accepts (μ : Law ((Unit × (Fin (t n) → F2)) × Str (t n))) :
      (μ.bind fun p => .pure (if ∀ j, p.1.2 j = p.2 j then (1 : F2) else 0)).pr (· = 1) = μ.pr fun p => ∀ j, p.1.2 j = p.2 j :=
    (Law.pr_map ..).trans (μ.pr_congr fun _ => by simp)
  have real : (sendsKey.sessions (t n)).pr (fun p => ∀ j, p.1.2 j = p.2 j) = 1 := by
    refine Law.pr_eq_one_iff.2 fun p mem j => ?_
    obtain ⟨runs, drawn, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨b, -, eq⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 drawn j)
    simp [← eq]
  have uniform :
      (((sendsKey.sessions (t n)).map Prod.fst).prod (unif (Str (t n)))).pr (fun p => ∀ j, p.1.2 j = p.2 j) ≤ 1 / 2 := by
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun view => (Law.pr_mono _ fun coins same => (same first).symm).trans_eq ?_
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif F2) first (· = view.2 first), pr_unif_eq]
    simp
  rw [Protocol.advantageOfMany, Cryptography.advantage, accepts, accepts] at bound
  linarith [(abs_lt.1 bound).2]

theorem keepsKey_withstands : Withstands m sizes (fun _ => keepsKey) σ := by
  refine ⟨1, one_pos, fun eve _ => ?_⟩
  have blind (n) : keepsKey.advantage (eve n) = 0 := by
    have other : ∀ a : F2, a = 1 ↔ ¬a = 0 := by decide
    simp [Protocol.advantage, Protocol.session, keepsKey, ex_unif_F2, other, Law.pr_not]
  have small : ∀ᶠ n : ℕ in atTop, |keepsKey.advantage (eve n)| < (n : ℝ) ^ (-(1 : ℝ)) :=
    (eventually_gt_atTop 0).mono fun n pos => by rw [blind, abs_zero]; positivity
  cases sizes
  exacts [small.frequently, small]

theorem keepsKey_not_works : ¬Works m (fun _ => keepsKey) ν := fun works => by
  have error : keepsKey.error = 1 / 2 := by
    simp [Protocol.error, keepsKey, Law.pr, ex_unif_F2]
  obtain ⟨n, small, large⟩ := ((works.error.abs_le_inv_pow 1).and (eventually_ge_atTop 3)).exists
  have : 1 / (n : ℝ) ^ 1 ≤ 1 / 3 := by rw [pow_one]; gcongr; exact_mod_cast large
  linarith [(abs_le.1 small).2]

/-- Whoever computes all the values inverts one of them. -/
theorem not_oneWay (lt : ω m < σ) : ¬OneWay m sizes triangleSum σ := by
  rintro ⟨ξ, pos, secure⟩
  have := two_le_ω m
  obtain ⟨w, above, below⟩ := exists_between lt
  have all := all_values above
  have := all.samples.input
  let Challenge (s) := Instance (Matrices (Nat.clog 2 s)) (Nat.clog 2 s) × 𝕂 (Nat.clog 2 s)
  have sums := all.call (a := w) fun s (p : Challenge s) => p.1.1
  have ideal : Computes m w fun s (p : Challenge s) => lookUp id (value (triangleSum s) p.1) p.2 :=
    sums.step fun _ p sums => lookUp id (fun i => p.1.2 i + sums i) p.2
  obtain ⟨inverter, δ, cost, small, close⟩ := ideal.samples.implemented
  have tiny : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ξ) + 1 / (n : ℝ) ^ 1 ≤ 1 := by clear * - pos; growth
  obtain ⟨s, bound, close, small, tiny⟩ := ((secure inverter (cost.hasCost below)).frequently.and_eventually
    (close.and (((small.add (negligible_slack large_side)).abs_le_inv_pow 1).and tiny))).exists
  have succeeds := le_inversion_lookUp (triangleSum s) Function.injective_id
  rw [show (Fintype.card (Str (Nat.clog 2 s)) : ℝ) / 2 ^ Nat.clog 2 s = 1 by simp] at succeeds
  have nearly : (inversion (triangleSum s) fun p => .pure (lookUp id (value (triangleSum s) p.1) p.2)) ≤
      inversion (triangleSum s) (inverter s) + δ s := by
    have shift {α : Type} (μ : Law α) (φ : α → ℝ) : μ.ex φ + δ s = μ.ex fun a => φ a + δ s := by
      rw [Law.ex_add, Law.ex_const]
    rw [inversion, inversion, shift]
    exact Law.ex_mono _ fun (I, i) => (close _).symm.pr_le _
  linarith [(abs_le.1 small).2, succeeds.trans nearly]

end TriangleKeys
