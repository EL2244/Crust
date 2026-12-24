import PermutablePRP.Quantum.Generator.Fooling

/-!
# Goldreich–Levin for a test whose coins cannot be fixed

This is the one step that runs the attacker many times. A quantum test has no coins to fix, but we may imagine that it has been
run once on every input. The outcomes form a random table, to which the usual analysis applies. The decoder knows in advance
which few entries it will read, so it needs only these runs.
-/

noncomputable section
namespace PermutablePRP.BlackBox
open Complexity Cryptography Finset Function

variable {U V W Y Z Ω ι : Type} [Bits U] [Bits V] [Bits W] [Bits Y] [Bits Z] {D : Y → Law F2} {s t M ν : ℕ} {ε : ℝ}

/-- The probability that the test `D` accepts `y`. -/
def accepts (D : Y → Law F2) (y : Y) : ℝ := (D y).pr (· = 1)

/-- On each input, the random function `A` is computed from at most `t` independent runs of `D`. Circuits of size `t` write
the inputs of these runs and combine their outcomes. -/
def Consults (D : Y → Law F2) (A : Law (V → Z)) (t : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (ask : I → V → Y) (combine : (I → F2) → Z), Fintype.card I ≤ t ∧ (∀ i, HasCirc (ask i) t) ∧
    HasCirc combine t ∧ ∀ v, A.map (· v) = (Law.pi fun i => D (ask i v)).map combine

theorem Consults.const (z : Z) : Consults D (.pure fun _ : V => z) t :=
  ⟨Fin 0, inferInstance, Fin.elim0, fun _ => z, by simp, fun i => i.elim0, (IsProj.const z).hasCirc, fun _ => by simp⟩

theorem Consults.comp {A : Law (V → Z)} (h : Consults D A t) {before : U → V} {after : Z → W} (small : HasCirc before s)
    (free : IsProj after) : Consults D (A.map fun A u => after (A (before u))) (t + s) :=
  let ⟨I, _, ask, combine, few, asks, combines, eq⟩ := h
  ⟨I, inferInstance, fun i u => ask i (before u), fun b => after (combine b), by omega, fun i => (asks i).comp small,
    (free.comp_circ combines).mono (by omega), fun u => congrArg (·.map after) (eq (before u))⟩

variable [Fintype ι] [DecidableEq ι]

/-! ## One table -/

/-- The decoder's random vectors, and its guesses of their inner products with the hidden string. -/
abbrev Guesses (ι : Type) (ν : ℕ) : Type := ((ι → F2) × (Fin ν → ι → F2)) × F2 × (Fin ν → F2)

/-- A table that tells the inner product from a fresh bit has a column that predicts it. -/
theorem advantage_le_agreement (T : (ι → F2) → F2 → F2) (x : ι → F2) :
    |((unif (ι → F2)).pr fun r => T r (r ⬝ᵥ x) = 1) - (unif (ι → F2)).ex fun r => (unif F2).pr fun u => T r u = 1| ≤
      (unif F2).ex fun b => |agreement (T · b) x - 1 / 2| := by
  have point (d : F2 → F2) (b : F2) : (if d b = 1 then 1 else 0) - ((unif F2).pr fun u => d u = 1) =
      ((if d 1 = b then 1 else 0) - if d 0 = b then 1 else 0) / 2 := by
    rw [Law.pr_eq, ex_unif_F2]
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one (d 0) with e0 | e0 <;>
      rcases F2.eq_zero_or_one (d 1) with e1 | e1 <;> norm_num [e0, e1]
  rw [Law.pr_eq, ← Law.ex_sub, Law.ex_congr _ fun r => point (T r) (r ⬝ᵥ x), Law.ex_div_const, Law.ex_sub, ← Law.pr_eq,
    ← Law.pr_eq, abs_div, abs_two, ex_unif_F2, add_comm, abs_sub_comm (agreement (T · 0) x)]
  exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) zero_le_two

/-- A predictor is nearly useless, unless the decoder often finds the hidden string with its help. -/
theorem agreement_le_decoding (hM : 0 < M) (enough : Fintype.card ι * M ^ 2 ≤ 2 * 2 ^ ν) (P : (ι → F2) → F2) (x : ι → F2) :
    |agreement P x - 1 / 2| ≤ 1 / M + 2 * 2 ^ ν * (unif (Guesses ι ν)).pr fun a => glDecode P a.1 a.2 = x := by
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rcases le_total |agreement P x - 1 / 2| (1 / M) with small | large
  · exact le_add_of_le_of_nonneg small (mul_nonneg (by positivity) (Law.pr_nonneg _ _))
  have finds := le_pr_glDecode (ν := ν) (by positivity) large (by
    rw [show (2 * (1 / M) ^ 2 * 2 ^ ν : ℝ) = 2 * 2 ^ ν / M ^ 2 by field_simp, le_div_iff₀ (by positivity)]
    exact_mod_cast enough)
  rw [div_le_iff₀ (by positivity)] at finds
  linarith [abs_agreement_sub_le P x, one_div_pos.2 pos]

/-! ## The table of outcomes -/

/-- The decoder runs `D` once at each of the points that it reads. -/
theorem consults_decoder [Finite V] {f : (V × (ι → F2)) × F2 → Y} (hf : HasCirc f s) (few : 2 ^ ν ≤ Fintype.card ι * M ^ 2 + 1)
    (b : F2) (a : Guesses ι ν) :
    Consults D ((Law.pi fun w => D (f w)).map fun T v => glDecode (fun r => T ((v, r), b)) a.1 a.2)
      (s + glSize (Fintype.card ι) 0 M) := by
  let points := univ.image fun p : ι × (Fin ν → F2) => affinePoint p.2 a.1 + Pi.single p.1 1
  let point (i : ι) (c : Fin ν → F2) : points := ⟨_, mem_image_of_mem _ (mem_univ (i, c))⟩
  refine ⟨points, inferInstance, fun r v => f ((v, r), b), fun T i => majority fun c => T (point i c) + affinePoint c a.2,
    ?_, fun r => (hf.comp_proj (by fun_prop)).mono (by omega), ?_, fun v => ?_⟩
  · calc _ ≤ Fintype.card ι * 2 ^ ν := (Fintype.card_coe _).trans_le (card_image_le.trans (by simp))
      _ ≤ _ := (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left (glSize _ 0 M) s)
  · refine HasCirc.mono (s := glSize (Fintype.card ι) 0 M) (HasCirc.pi_const fun i => ?_) (by omega)
    exact hasCirc_majority_of (fun c => IsProj.op (· + ·) (IsProj.apply (point i c)) (.const _)) (by simpa using few)
  · rw [← Law.pi_map_comp (fun w => D (f w)) (e := fun r : points => ((v, r.val), b)) fun _ _ h => by simpa using h]
    rfl

variable {μ : Law Ω} {good : Ω → Prop} [DecidablePred good]

/-- **Goldreich–Levin.** Suppose that on the event `good`, consulting `D` does not help to find `x` from `v`. Then on this event
a random inner product of `x` may be replaced by a fresh bit. -/
theorem fools_dotProduct [Finite V] {v : Ω → V} {x : Ω → ι → F2} (hM : 0 < M)
    (hard : ∀ A : Law (V → ι → F2), Consults D A (s + glSize (Fintype.card ι) 0 M) →
      (A.ex fun A => μ.pr fun ω => good ω ∧ A (v ω) = x ω) ≤ ε) :
    Fools (accepts D) s (glError (Fintype.card ι) M ε) (μ.bind fun ω => law fun r : ι → F2 => ((v ω, r), r ⬝ᵥ x ω))
      (μ.bind fun ω => (unif (ι → F2)).bind fun r => law fun u : F2 => ((v ω, r), if good ω then u else r ⬝ᵥ x ω)) := by
  intro f hf
  obtain ⟨ν, enough, few⟩ : ∃ ν, Fintype.card ι * M ^ 2 ≤ 2 * 2 ^ ν ∧ 2 ^ ν ≤ Fintype.card ι * M ^ 2 + 1 :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le.trans_eq (pow_succ' 2 _), Nat.pow_log_le_add_one 2 _⟩
  let tables := Law.pi fun w => D (f w)
  have tabulate (π : Law ((V × (ι → F2)) × F2)) : (π.map f).ex (accepts D) = tables.ex fun T => π.pr (T · = 1) :=
    (π.ex_congr fun w => (Law.pr_pi_apply (fun w => D (f w)) w (· = 1)).symm).trans (Law.ex_comm _ _ _)
  let choices := (unif F2).prod (unif (Guesses ι ν))
  let Finds (T : (V × (ι → F2)) × F2 → F2) (ω : Ω) (c : F2 × Guesses ι ν) : Prop :=
    good ω ∧ glDecode (fun r => T ((v ω, r), c.1)) c.2.1 c.2.2 = x ω
  have rarely : (tables.ex fun T => μ.ex fun ω => choices.pr (Finds T ω)) ≤ ε :=
    (Law.ex_comm (tables.prod μ) choices fun p c => open Classical in if Finds p.1 p.2 c then 1 else 0).trans_le
      (choices.ex_le_const fun c => by
        rw [← Law.pr_eq]
        exact hard _ (consults_decoder hf few c.1 c.2)) |>.trans_eq' (by simp only [Law.pr_eq, Law.ex_prod])
  rw [tabulate, tabulate]
  refine (tables.abs_ex_sub_le fun T => μ.abs_ex_sub_le (e := fun ω => 1 / M + 2 * 2 ^ ν * choices.pr (Finds T ω))
    fun ω => ?_).trans ?_
  · change |((unif (ι → F2)).pr fun r => T ((v ω, r), r ⬝ᵥ x ω) = 1) -
      (unif (ι → F2)).ex fun r => (unif F2).pr fun u => T ((v ω, r), if good ω then u else r ⬝ᵥ x ω) = 1| ≤ _
    by_cases g : good ω
    · simp only [ite_eq_left g]
      refine (advantage_le_agreement (fun r b => T ((v ω, r), b)) (x ω)).trans
        ((Law.ex_mono _ fun b => agreement_le_decoding hM enough _ _).trans_eq ?_)
      simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, choices, Finds, Law.pr_prod, g, true_and]
    · simp [Finds, g, Law.pr_eq]
  · have nonneg : 0 ≤ tables.ex fun T => μ.ex fun ω => choices.pr (Finds T ω) :=
      Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, glError]
    gcongr
    exact_mod_cast few

/-- Bit number `j` is the inner product of the public row `R j` with the string `x j`. If the earlier bits do not reveal
`x i` on the event `good`, then bit number `i` may be replaced by a fresh one on this event. -/
theorem fools_next_dotProduct {L : ℕ} {x : Fin L → Ω → ι → F2} (i : Fin L) (hM : 0 < M)
    (hard : ∀ (R : Fin L → ι → F2) (A : Law (Str L → ι → F2)), Consults D A (s + glSize (Fintype.card ι) 0 M) →
      (A.ex fun A => μ.pr fun ω => good ω ∧ A (entriesBefore i fun j => R j ⬝ᵥ x j ω) = x i ω) ≤ ε) :
    Fools (accepts D) s (glError (Fintype.card ι) M ε)
      ((unif (Fin L → ι → F2)).bind fun R => μ.map fun ω => ((R, entriesBefore i fun j => R j ⬝ᵥ x j ω), R i ⬝ᵥ x i ω))
      ((unif (Fin L → ι → F2)).bind fun R => μ.bind fun ω => law fun u : F2 =>
        ((R, entriesBefore i fun j => R j ⬝ᵥ x j ω), if good ω then u else R i ⬝ᵥ x i ω)) := by
  conv_lhs => rw [Cryptography.unif_bind_update i]
  conv_rhs => rw [Cryptography.unif_bind_update i]
  refine Fools.bind _ fun R => ?_
  have earlier (r : ι → F2) (ω : Ω) :
      (entriesBefore i fun j => update R i r j ⬝ᵥ x j ω) = entriesBefore i fun j => R j ⬝ᵥ x j ω := by
    funext j
    simp only [entriesBefore, update_apply]
    grind
  simp only [earlier, update_self]
  convert (fools_dotProduct hM (hard R)).map_proj (g := fun p => ((update R i p.1.2, p.1.1), p.2)) (by fun_prop) using 1
  all_goals exact Law.bind_comm _ _ _

end PermutablePRP.BlackBox
