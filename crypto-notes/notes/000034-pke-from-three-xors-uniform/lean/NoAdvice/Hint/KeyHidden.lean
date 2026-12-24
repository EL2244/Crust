import NoAdvice.Inverter.HardParities

/-! # Parities that are hard to predict hide the key

A candidate key predicts one parity from another. If the candidate is wrong, the two errors are independent, so its
correlation is a square and cannot be negative. Hence a right candidate cannot be cancelled by wrong ones. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif

variable {r d : ℕ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2} {T : ℕ → ℕ}

/-- Whoever finds the key with probability p predicts a parity with correlation p times the bias of the noise. -/
theorem le_corr_of_key {R Z I : Type} [Fintype R] [Finite Z] [Nonempty Z] [Finite I]
    (A : (I → (R → Z) × F2) → R → Z → F2) (noise : 0 ≤ (unif N).ex fun n => F2.sign (ν n)) :
    ((unif N).ex fun n => F2.sign (ν n)) * ((unif ((R → Z → F2) × (I → (R → Z) × N))).pr
      fun ω => ∃ β, ∀ S, parity (A fun i => noisyParity ν ω.1 (ω.2 i)) S + parity ω.1 S = β) ≤
    corr (question (I := Option I) ν) answer fun y =>
      parity (A fun i => y.1 (some i)) y.2 + parity (A fun i => y.1 (some i)) (y.1 none).1 + (y.1 none).2 := by
  classical
  let σ : ((R → Z → F2) × (I → (R → Z) × N)) × ((R → Z) × (R → Z)) × N ≃ Practice R N (Option I) Z :=
    ⟨fun ω => (ω.1.1, fun o => o.elim (ω.2.1.2, ω.2.2) ω.1.2, ω.2.1.1),
      fun ω => ((ω.1, fun i => ω.2.1 (some i)), (ω.2.2, (ω.2.1 none).1), (ω.2.1 none).2), fun _ => rfl,
      fun _ => Prod.ext rfl (Prod.ext (funext fun o => by cases o <;> rfl) rfl)⟩
  rw [corr, ← law_bijective σ.bijective, Law.pr_eq, ← Law.ex_const_mul]
  refine le_of_le_of_eq (Law.ex_mono _ fun ω => ?_) (ex_unif_pair _).symm
  let err (S : R → Z) : F2 := parity (A fun i => noisyParity ν ω.1 (ω.2 i)) S + parity ω.1 S
  refine le_of_le_of_eq (b := (unif (((R → Z) × (R → Z)) × N)).ex fun w =>
    F2.sign (ν w.2) * (F2.sign (err w.1.1) * F2.sign (err w.1.2))) ?_ (congrArg _ (funext fun w => by
      simp only [← F2.sign_add]
      exact congrArg _ ((by decide : ∀ a b a' b' n : F2, n + (a + b + (a' + b')) = a + a' + (b' + n) + b) _ _ _ _ _)))
  rw [ex_unif_pair, Law.ex_comm]
  simp only [Law.ex_const_mul, ex_unif_pair]
  simp only [mul_comm (F2.sign _), Law.ex_const_mul]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ noise
  split_ifs with right
  · obtain ⟨β, const⟩ := right
    simp only [err, const, Law.ex_const, ← F2.sign_add, CharTwo.add_self_eq_zero, F2.sign_zero, le_refl]
  · exact mul_self_nonneg _

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {u : α → ℕ} {I Ξ : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)]
  [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]

/-- Samples can be dropped. -/
theorem ParitiesHard.fewer (h : ParitiesHard r ν d T) (hu : PTime e fun a => 2 ^ u a) (budget : WithinBudget T u)
    (hI : Listed e I) (few : ∀ a, Nat.card (I a) ≤ 2 ^ u a * 2 ^ (u a / d)) : HardToGuess e (fun a => 1 / 2 ^ (u a / d))
    (fun a (ω : Practice (Fin (r + 1)) N (I a) (ZMod (2 ^ u a))) => question ν ω) fun _ ω => answer ω := by
  have log : PTime e u := hu.log2.congr fun _ => Nat.log2_two_pow.symm
  obtain ⟨j, hj⟩ := hI.exists_embedding (.fin (hu.mulNat ((PTime.const 2).powNat (log.divNat (.const d))
    (hu.pbound.two_pow_of_le fun _ => Nat.div_le_self ..)))) (by simpa using few)
  have := hj.unlam
  refine (h e u hu budget).image (fun _ => by positivity) (fun a (_ : Unit) y => (fun i => y.1 (j a i), y.2))
    (fun _ _ => 0) fun a => ?_
  simp only [add_zero]
  exact (law_snd (Ξ := Unit) _).trans
    (law_comp (law_pair_unif law_id fun _ => law_pair_unif (law_restrict (j a).injective) fun _ => law_id)
      fun ω : Practice (Fin (r + 1)) N (I a) (ZMod (2 ^ u a)) => (question ν ω, answer ω))

/-- No algorithm finds a key with the same parities, up to a constant, with constant probability. -/
theorem ParitiesHard.key_hidden (h : ParitiesHard r ν d T) (pos : 0 < d)
    (noise : ((unif N).pr fun n => ν n = 1) < 1 / 2) (hT : Regime T) (hu : PTime e fun a => 2 ^ u a)
    (budget : WithinBudget T u) (hI : Listed e I) (few : ∀ a, Nat.card (I a) < 2 ^ u a * 2 ^ (u a / d)) (hΞ : Coins e Ξ)
    (A : ∀ a, Ξ a → (I a → (Fin (r + 1) → ZMod (2 ^ u a)) × F2) → Fin (r + 1) → ZMod (2 ^ u a) → F2)
    (hA : PTime (ext (ext e Ξ) fun p => I p.1 → (Fin (r + 1) → ZMod (2 ^ u p.1)) × F2) fun q => A q.1.1 q.1.2 q.2)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ a in findable e,
      ((unif (Ξ a × (Fin (r + 1) → ZMod (2 ^ u a) → F2) × (I a → (Fin (r + 1) → ZMod (2 ^ u a)) × N))).pr
        fun ω => ∃ β, ∀ S, parity (A a ω.1 fun i => noisyParity ν ω.2.1 (ω.2.2 i)) S + parity ω.2.1 S = β) ≤ c := by
  have bias : 0 < (unif N).ex fun n => F2.sign (ν n) := by
    have := (unif N).ex_sign_add ν fun _ => 0
    simp only [add_zero, (by decide : ∀ b : F2, b ≠ 0 ↔ b = 1)] at this
    linarith
  have room : 0 < ((unif N).ex fun n => F2.sign (ν n)) * (c / 4) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (((unif N).ex fun n => F2.sign (ν n)) * (c / 4)))
  have predicts := (h.fewer (e := ext e Ξ) (I := fun p => Option (I p.1)) hu.weaken (fun p => budget p.1) (by ptime)
    fun p => by have := Fintype.ofFinite (I p.1); simpa using Nat.succ_le_of_lt (few p.1)).test
    (fun p y => parity (A p.1 p.2 fun i => y.1 (some i)) y.2 + parity (A p.1 p.2 fun i => y.1 (some i)) (y.1 none).1 +
      (y.1 none).2) (by ptime [ptime_parity])
  have each : Negligible (ext e Ξ) fun p =>
      ((unif ((Fin (r + 1) → ZMod (2 ^ u p.1) → F2) × (I p.1 → (Fin (r + 1) → ZMod (2 ^ u p.1)) × N))).pr fun ω =>
        ∃ β, ∀ S, parity (A p.1 p.2 fun i => noisyParity ν ω.1 (ω.2 i)) S + parity ω.1 S = β) - c / 2 := by
    refine .of_eventually (((predicts.eventually_le_const room).and
      (WithinBudget.eventually_large (v := fun p : Σ a, Ξ a => u p.1) (fun p => budget p.1) hT _ (k * d))).mono
      fun p ⟨low, large⟩ => ?_)
    have lower := (le_corr_of_key (A p.1 p.2) bias.le).trans (le_abs_self _)
    have tiny : (1 / 2 ^ (u p.1 / d) : ℝ) ≤ ((unif N).ex fun n => F2.sign (ν n)) * (c / 4) := by
      have big : (k : ℝ) ≤
          2 ^ (u p.1 / d) := by exact_mod_cast ((Nat.le_div_iff_mul_le pos).2 large).trans Nat.lt_two_pow_self.le
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ room).1 (hk.le.trans big)
    exact sub_nonpos.2 (le_of_mul_le_mul_left (lower.trans (by linarith)) bias)
  refine ((each.ex hΞ fun p => (sub_le_self _ (by positivity)).trans (Law.pr_le_one ..)).eventually_le_const
    (half_pos hc)).mono fun a le => ?_
  rw [Law.ex_sub, Law.ex_const] at le
  rw [pr_unif_prod]
  exact (sub_le_iff_le_add.1 le).trans_eq (add_halves c)

end NoAdvice
