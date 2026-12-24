import WhiteBox.Separation.Advantage

/-!
# The primitives remain secure (Theorem 8.2(a))

Lemma 8.6 applies to each polynomial-query adversary, and there are only countably many of them.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter Shared

theorem negligible_sqrt {ε : ℕ → ℝ} (h : Negligible ε) : Negligible fun t => √(ε t) := negligible_def.2 fun c =>
  (h.abs_le_inv_pow (c * 2)).mono fun t small => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity), div_pow, one_pow, ← pow_mul]
    exact (le_abs_self _).trans small

/-- The output of an adversary has polynomial length. -/
theorem exists_output_bound {β : Type} [Coded β] (A : QueryAdversary ℕ β) :
    ∃ q, PolyBounded q ∧ ∀ t O, ∀ y ∈ (A.result O t).support, codeLength y ≤ q t := by
  obtain ⟨c, cost⟩ := A.cost
  refine ⟨fun t => (2 * t + 1 + 1) ^ c, by fun_prop, fun t O y hy => ?_⟩
  obtain ⟨ρ, hρ, rfl⟩ := Law.mem_support_map.1 hy
  have := cost t ρ (A.answers O (t, ρ) (A.rounds (t, ρ))) (mem_support_randomString.1 hρ) (by simp)
  rw [codeLength_nat] at this
  exact (Nat.le_add_left ..).trans this

namespace Helper
variable {Cell : Type} [Coded Cell] (h : Helper Cell)

/-- An adversary that is given a string of length `2t` is a stable experiment. -/
theorem exists_stable_on_images {β : Type} [Coded β] (A : QueryAdversary (ℕ × BitString) β) :
    ∃ K, PolyBounded K ∧ ∀ t, ∃ X : BitString → Experiment Cell β, (∀ y, h.Stable (X y) (K t)) ∧
      ∀ y, y.length = 2 * t → ∀ Γ B, A.result (both Γ B) (t, y) = X y Γ B := by
  obtain ⟨K, hK, stable⟩ := h.exists_stable A (n := fun t => 10 * t + 3) (by fun_prop)
  refine ⟨K, hK, fun t => ?_⟩
  obtain ⟨X, stable, same⟩ := stable t
  exact ⟨fun y => X (t, y), fun _ => stable _, fun y length => same _ <| by
    have := codeLength_string_le y
    rw [codeLength_pair, codeLength_nat]
    omega⟩

theorem length_image (H : Point → Bool) {t : ℕ} {x : BitString} (hx : x ∈ (randomString t).support) :
    (gamma H (.f x)).length = 2 * t := mem_support_randomString.1 hx ▸ (obfuscationOracle H).length_f x

theorem inversion_negligible (A : QueryAdversary (ℕ × BitString) BitString) :
    h.NegligibleOnAverage fun t Γ B => inversion t Γ fun y => A.result (both Γ B) (t, y) where
  isLocallyConstant t := isLocallyConstant_ex (.const (randomString t)) fun x =>
    have image := isLocallyConstant_answer (Cell := Cell) (.f x)
    isLocallyConstant_pr (isLocallyConstant_result A (image.comp (t, ·))) fun x' =>
      (isLocallyConstant_answer (.f x')).comp₂ image Eq
  small := by
    obtain ⟨K, hK, stable⟩ := h.exists_stable_on_images A
    refine ⟨_, Negligible.inv_two_pow.poly_mul (m := fun t => 2 * K t + 2 * t + 3) (by fun_prop), fun t => ?_⟩
    obtain ⟨X, stable, same⟩ := stable t
    refine (h.mean_inversion_le t stable).mono fun N => le_trans (Law.ex_mono _ fun H => Law.ex_mono _ fun B => ?_)
    exact ((abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)).trans
      (Law.ex_congr_support _ fun x hx => by simp only [same _ (length_image H hx)])).le

theorem gap_negligible (D : QueryAdversary (ℕ × BitString) Bool) :
    h.NegligibleOnAverage fun t Γ B => gap t Γ fun y => D.result (both Γ B) (t, y) where
  isLocallyConstant t := .sub
    (isLocallyConstant_ex (.const (randomString t)) fun x =>
      (isLocallyConstant_result D ((isLocallyConstant_answer (.f x)).comp (t, ·))).comp (·.pr (· = true)))
    (isLocallyConstant_ex (.const (randomString (2 * t))) fun y =>
      (isLocallyConstant_result D (.const (t, y))).comp (·.pr (· = true)))
  small := by
    obtain ⟨K, hK, stable⟩ := h.exists_stable_on_images D
    refine ⟨_, negligible_sqrt (Negligible.inv_two_pow.poly_mul (m := fun t => 6 * K t + 2 * t + 2) (by fun_prop)),
      fun t => ?_⟩
    obtain ⟨X, stable, same⟩ := stable t
    filter_upwards [h.mean_gap_sq_le t stable] with N square
    rw [mean_eq_world]
    refine (Law.ex_abs_le_sqrt_ex_sq ..).trans (Real.sqrt_le_sqrt (le_of_eq_of_le ?_ square))
    exact (hashLaw N).ex_congr fun H => (h.law N _).ex_congr fun B => congrArg₂ (fun a b : ℝ => (a - b) ^ 2)
      (Law.ex_congr_support _ fun x hx => by simp only [same _ (length_image H hx)])
      (Law.ex_congr_support _ fun y hy => by simp only [same _ (mem_support_randomString.1 hy)])

theorem isLocallyConstant_payoff (t : ℕ) {choose : Oracles Cell → Law Choice}
    {guess : Oracles Cell → BitString → BitString → Law Bool} (first : IsLocallyConstant choose)
    (second : ∀ state x, IsLocallyConstant (guess · state x)) :
    IsLocallyConstant fun w => payoff t w.1 (choose w) (guess w) := by
  refine isLocallyConstant_ex first fun s => ?_
  have runs (C : OracleCircuit) : IsLocallyConstant fun w : Oracles Cell => C.run w.1 :=
    DependsOn.isLocallyConstant (fun _ _ => C.run_congr) (Query.finite_size_le _) isLocallyConstant_answer
  have gains : IsLocallyConstant fun w : Oracles Cell => gain t w.1 (guess w) s :=
    isLocallyConstant_ex (.const (unif Bool)) fun β => isLocallyConstant_ex (.const (randomString t)) fun r =>
      ((isLocallyConstant_answer (Cell := Cell) (.obf (encode (Choice.circuit s β)) r)).select
        (fun x w => guess w s.2.2 x) (second s.2.2)).comp (·.ex (reward β))
  classical exact ((runs s.1).comp₂ (runs s.2.1) Eq).comp₂ gains fun same gain => if _ ∧ same then gain else 0

/-- The input of the second stage is short. -/
theorem codeLength_challenge_le (H : Point → Bool) {t q : ℕ} {s : Choice} (β : Bool) {r : BitString}
    (short : codeLength s.1 + codeLength s.2.1 + codeLength s.2.2 < q) (hr : r ∈ (randomString t).support) :
    codeLength (t, s.2.2, gamma H (.obf (encode (s.circuit β)) r)) ≤ 4 * q + 18 * t + 8 := by
  have chosen : (encode (Choice.circuit s β)).length ≤ codeLength s.1 + codeLength s.2.1 := by
    cases β
    exacts [Nat.le_add_right .., Nat.le_add_left ..]
  have challenge : (gamma H _).length = _ := (obfuscationOracle H).length_obf (encode (Choice.circuit s β)) r
  have := codeLength_string_le (gamma H (.obf (encode (Choice.circuit s β)) r))
  rw [mem_support_randomString] at hr
  rw [codeLength_pair, codeLength_pair, codeLength_nat]
  omega

theorem payoff_negligible (choose : QueryAdversary ℕ Choice) (guess : QueryAdversary (ℕ × BitString × BitString) Bool) :
    h.NegligibleOnAverage fun t Γ B =>
      payoff t Γ (choose.result (both Γ B) t) fun state x => guess.result (both Γ B) (t, state, x) where
  isLocallyConstant t := isLocallyConstant_payoff t (isLocallyConstant_result choose (.const t))
    fun state x => isLocallyConstant_result guess (.const (t, state, x))
  small := by
    obtain ⟨q, hq, output⟩ := exists_output_bound choose
    have short (t O s) (hs : s ∈ (choose.result O t).support) :
        codeLength s.1 + codeLength s.2.1 + codeLength s.2.2 < q t := by
      have := output t O (s.1, s.2.1, s.2.2) hs
      rw [codeLength_pair, codeLength_pair] at this
      omega
    obtain ⟨K, hK, first⟩ := h.exists_stable choose (n := fun t => 2 * t + 1) (by fun_prop)
    obtain ⟨K', hK', second⟩ := h.exists_stable guess (n := fun t => 4 * q t + 18 * t + 8) (by fun_prop)
    refine ⟨_, (negligible_sqrt (Negligible.inv_two_pow.poly_mul (m := fun t => 4 * (3 * (K t + K' t) + q t + t + 1) + 1)
      (by fun_prop))).poly_mul hq, fun t => ?_⟩
    obtain ⟨X, first, chooses⟩ := first t
    obtain ⟨Y, second, guesses⟩ := second t
    have first : h.Stable (fun Γ B => choose.result (both Γ B) t) (K t) := by
      simpa only [chooses t (codeLength_nat t).le] using first t
    refine (h.mean_abs_payoff_le t (q := q t) (first.mono (Nat.le_add_right _ (K' t)))
      (fun state x => (second (t, state, x)).mono (Nat.le_add_left ..))
      fun Γ B s hs => by have := short t _ s hs; omega).mono
        fun N => le_of_eq_of_le (Law.ex_congr _ fun H => Law.ex_congr _ fun B => congrArg abs ?_)
    refine Law.ex_congr_support _ fun s hs => ?_
    congr 1
    exact Law.ex_congr _ fun β => Law.ex_congr_support _ fun r hr =>
      congrArg (Law.ex · _) (guesses _ (codeLength_challenge_le H β (short t _ s hs) hr) _ B)

/-- The second stage may also know the coins of the first. They are passed on as part of the state. -/
theorem payoff_with_memory_negligible (choose : QueryAdversary ℕ Choice)
    (guess : QueryAdversary (ℕ × BitString × BitString) Bool) :
    h.NegligibleOnAverage fun t Γ B => (randomString (choose.coins t)).ex fun ρ =>
      payoff t Γ (.pure (choose.run (both Γ B) (t, ρ))) fun state x => .pure (guess.runOn (both Γ B) ρ (t, state, x)) where
  isLocallyConstant t := by
    refine isLocallyConstant_ex (.const _) fun ρ => isLocallyConstant_payoff t ?_ fun state x => ?_ <;>
      simp only [QueryAdversary.runOn, ← run_decisionTree] <;>
      exact (isLocallyConstant_run _ isLocallyConstant_both).comp Law.pure
  small := by
    obtain ⟨q, hq, output⟩ := exists_output_bound choose
    have short (t O ρ) (hρ : ρ ∈ (randomString (choose.coins t)).support) : let s := choose.run O (t, ρ)
        codeLength s.1 + codeLength s.2.1 + codeLength s.2.2 < q t := by
      intro s
      have := output t O (s.1, s.2.1, s.2.2) (Law.mem_support_map.2 ⟨ρ, hρ, rfl⟩)
      rw [codeLength_pair, codeLength_pair] at this
      omega
    obtain ⟨K, hK, first⟩ := h.exists_stable_run choose (n := fun t => 2 * t + 1) (by fun_prop)
    obtain ⟨K', hK', second⟩ := h.exists_stable_run guess (n := fun t => 4 * q t + 18 * t + 8) (by fun_prop)
    refine ⟨_, (negligible_sqrt (Negligible.inv_two_pow.poly_mul (m := fun t => 4 * (3 * (K t + K' t) + q t + t + 1) + 1)
      (by fun_prop))).poly_mul hq, fun t => ?_⟩
    let keep (ρ : BitString) (s : Choice) : Choice := (s.1, s.2.1, encode (s.2.2, ρ))
    let unpacked (z : BitString) : BitString × BitString := Function.invFun encode z
    have unpacks (y : BitString × BitString) : unpacked (encode y) = y := Function.leftInverse_invFun encode_injective y
    refine (h.mean_abs_payoff_le t (q := q t) (K := K t + K' t)
      (choose := fun Γ B => (randomString (choose.coins t)).map fun ρ => keep ρ (choose.run (both Γ B) (t, ρ)))
      (guess := fun z x Γ B => .pure (guess.runOn
        (if codeLength (t, (unpacked z).1, x) ≤ 4 * q t + 18 * t + 8 then both Γ B else fun _ => false)
        (unpacked z).2 (t, (unpacked z).1, x)))
      (.coins _ (Y := fun ρ Γ B => .pure (keep ρ (choose.run (both Γ B) (t, ρ)))) fun ρ hρ =>
        ((first t t ρ (codeLength_nat t).le (mem_support_randomString.1 hρ)).map (keep ρ)).mono (Nat.le_add_right ..))
      (fun z x => ?_) fun Γ B s hs => ?_).mono
        fun N => le_of_eq_of_le (Law.ex_congr _ fun H => Law.ex_congr _ fun B => congrArg abs ?_)
    · by_cases fits : codeLength (t, (unpacked z).1, x) ≤ 4 * q t + 18 * t + 8 <;> simp only [fits, ite_true, ite_false]
      · exact (second t _ _ fits (by simp [bitsAt])).mono (Nat.le_add_left ..)
      · exact .const _
    · obtain ⟨ρ, hρ, rfl⟩ := Law.mem_support_map.1 hs
      exact lt_of_le_of_lt ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) (short t _ ρ hρ)
    · refine Law.ex_congr_support _ fun ρ hρ => ?_
      simp only [payoff, Law.ex_pure]
      congr 1
      refine Law.ex_congr _ fun β => Law.ex_congr_support _ fun r hr => ?_
      have fits := codeLength_challenge_le H β (short t (both (gamma H) B) ρ hρ) hr
      simp only [keep, unpacks]
      exact congrArg (fun O => (Law.pure (guess.runOn O ρ _)).ex _) (ite_eq_left fits).symm

/-- **Theorem 8.2(a).** Whatever insensitive helper is added, there are fixed oracles relative to which the primitives are
secure. They can be chosen so that countably many further quantities `φ i` are negligible, if these are negligible on
average. -/
theorem exists_oracles {I : Type} [Countable I] (φ : I → ℕ → Answers → (Cell → Oracle) → ℝ) :
    ∃ (Γ : ObfuscationOracle) (B : Cell → Oracle), Γ.Withstands (breakOracle B) ∧ Γ.IsPseudorandom (breakOracle B) ∧
      ∀ i, h.NegligibleOnAverage (φ i) → Negligible fun t => φ i t Γ.ask B := by
  obtain ⟨H, B, good⟩ := h.exists_negligible <| Sum.elim φ <|
    Sum.elim (fun (A : QueryAdversary _ _) t Γ B => inversion t Γ fun y => A.result (both Γ B) (t, y)) <|
    Sum.elim (fun (D : QueryAdversary _ _) t Γ B => gap t Γ fun y => D.result (both Γ B) (t, y)) <|
    Sum.elim (fun (A : QueryAdversary _ _ × QueryAdversary _ _) t Γ B =>
        payoff t Γ (A.1.result (both Γ B) t) fun state x => A.2.result (both Γ B) (t, state, x))
      fun (A : QueryAdversary ℕ Choice × QueryAdversary _ _) t Γ B => (randomString (A.1.coins t)).ex fun ρ =>
        payoff t Γ (.pure (A.1.run (both Γ B) (t, ρ))) fun state x => .pure (A.2.runOn (both Γ B) ρ (t, state, x))
  exact ⟨obfuscationOracle H, B,
    ⟨fun A => good (.inr (.inl A)) (h.inversion_negligible A),
      fun choose guess => good (.inr (.inr (.inr (.inl (choose, guess))))) (h.payoff_negligible choose guess),
      fun choose guess => good (.inr (.inr (.inr (.inr (choose, guess))))) (h.payoff_with_memory_negligible choose guess)⟩,
    fun D => good (.inr (.inr (.inl D))) (h.gap_negligible D), fun i => good (.inl i)⟩

end Helper
end WhiteBox.Separation
