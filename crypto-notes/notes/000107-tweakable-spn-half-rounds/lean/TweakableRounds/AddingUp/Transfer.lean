import TweakableRounds.Extraction.Occurrence
import TweakableRounds.Entries

/-!
# From the backward phase to random functions

A pattern occurs in the backward phase at most 24/7 times as often as the random assignment solves it. Each solution is compared
with the gambler who bets on the constraint that it induces.
-/

noncomputable section
namespace TweakableRounds.Pattern
open Finset Function Equiv Setting

variable {τ : Setting} {o : Outcome τ} (P : Pattern τ) (h : History o)

/-- The probability that the pattern occurs, when the unknown entries and the restarts of `j` are drawn at random. -/
def occurrence : ℝ := τ.restarts.ex fun ω => h.fill.pr fun S => P.Occurs h S (P.pin h ω)

open Classical in
/-- The fortune of the gambler who bets on the assignment given by `f` and `ω`, if this is a solution. -/
def payoff (f : ℕ → τ.X → τ.X) (ω : τ.ι × ℕ → τ.State) : ℝ :=
  if P.Solution o.T o.S (P.assignment o.T f ω) then (P.constraint o.T f ω).fortune h else 0

/-- The function `f'` has all the values of `f` that the assignment uses. -/
def Alike (T : τ.Layers) (ω : τ.ι × ℕ → τ.State) (f f' : ℕ → τ.X → τ.X) : Prop :=
  ∀ i ∈ Icc 1 τ.r, ∀ b ∈ P.outputs (P.assignment T f ω) i, f' i b = f i b

variable {P h} {T : τ.Layers} {f f' : ℕ → τ.X → τ.X} {ω : τ.ι × ℕ → τ.State}

theorem payoff_nonneg : 0 ≤ P.payoff h f ω := by
  rw [payoff]
  split_ifs
  exacts [Constraint.fortune_nonneg _ _, le_rfl]

/-! ## An assignment depends only on the values that it uses -/

theorem Alike.same (alike : P.Alike T ω f f') : P.Same (P.assignment T f ω) (P.assignment T f' ω) := by
  intro ℓ hℓ i
  induction depth : τ.r - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro ge le
    rw [assignment.eq_1 P T f', assignment.eq_1 P T f]
    split_ifs with restarts hi <;> try rfl
    have le : i + 1 ≤ P.start ℓ := by
      by_cases uniform : ℓ ∈ P.Λ
      · exact lt_of_le_of_ne le fun e => restarts (.inr ⟨uniform, e⟩)
      · rwa [start, ite_eq_right uniform]
    rw [ih _ (by omega) (i + 1) rfl (by omega) le]
    refine congrArg _ (funext fun a => if_ctx_congr Iff.rfl (fun _ => rfl) fun new => ?_)
    exact alike _ (mem_Icc.2 ⟨i.succ_pos, hi⟩) _ (mem_outputs.2 ⟨new, ℓ, hℓ, by omega, le, a, rfl⟩)

theorem alike_equivalence : Equivalence (P.Alike T ω) where
  refl _ _ _ _ _ := rfl
  symm alike i hi b hb := (alike i hi b (alike.same.outputs_eq ▸ hb)).symm
  trans alike alike' i hi b hb := (alike' i hi b (alike.same.outputs_eq.symm ▸ hb)).trans (alike i hi b hb)

theorem Alike.payoff_le (alike : P.Alike o.T ω f f') (valid : P.Valid) : P.payoff h f ω ≤ P.payoff h f' ω := by
  have outputs : (P.constraint o.T f' ω).Z = (P.constraint o.T f ω).Z := alike.same.outputs_eq
  rw [payoff, Constraint.fortune]
  split_ifs with solution consistent <;> try exact payoff_nonneg
  have consistent' : (P.constraint o.T f' ω).Consistent h := by
    constructor <;> rw [outputs]
    · exact fun i hi => (consistent.extendable i hi).imp fun π => And.imp_right fun e b hb => (e b hb).trans (alike i hi b hb).symm
    · exact consistent.backward
    · exact consistent.states
  rw [payoff, ite_eq_left (solution.of_same valid alike.same), Constraint.fortune, ite_eq_left consistent', outputs]
  rfl

/-! ## The size of the constraint -/

theorem card_outputs_le (v : τ.ι → ℕ → τ.State) (i : ℕ) : #(P.outputs v i) ≤ τ.w * #P.J :=
  (card_le_card sdiff_subset).trans ((card_biUnion_blocks_le _ _).trans (Nat.mul_le_mul_left _ (card_filter_le _ _)))

namespace Valid

theorem card_J_le (valid : P.Valid) : #P.J ≤ τ.r + 2 := by
  have := P.card_J_le
  have := valid.one_le_c
  have := τ.one_le_r
  omega

/-- Equation (8.1). -/
theorem size_le (valid : P.Valid) : (P.constraint T f ω).size ≤ (τ.r - 1) * (τ.w * (τ.r + 2)) := by
  have none : P.outputs (P.assignment T f ω) 1 = ∅ := eq_empty_of_forall_notMem fun b hb => by
    obtain ⟨-, _, -, lt, -⟩ := mem_outputs.1 hb
    exact not_le.2 lt valid.one_le_c
  rw [Constraint.size, ← sum_erase (a := 1) _ (congrArg card none)]
  exact (sum_le_sum fun i _ => (card_outputs_le _ i).trans (Nat.mul_le_mul_left _ valid.card_J_le)).trans
    (by simp [card_erase_of_mem, τ.one_le_r])

theorem card_Λ_le (valid : P.Valid) : #P.Λ ≤ τ.r + 1 := by
  have := (card_le_card valid.Λ_subset).trans_eq (card_erase_of_mem j_mem_J)
  have := valid.card_J_le
  omega

theorem small (valid : P.Valid) : (P.constraint T f ω).Small where
  card_le i := (card_outputs_le _ i).trans (Nat.mul_le_mul_left _ (card_le_univ _))
  size_le := valid.size_le.trans <| by
    obtain ⟨s, e⟩ := Nat.exists_eq_add_of_le τ.one_le_r
    rw [e, Nat.add_sub_cancel_left]
    linarith [Nat.zero_le (s * τ.w), Nat.zero_le τ.w]

end Valid

/-- Equation (10.1): all the factors 1 - ε and 1 - 2ε together cost only a constant. -/
theorem le_loss (τ : Setting) : 7 / 16 ≤
    (1 - 2 * τ.ε) ^ ((τ.r - 1) * (τ.w * (τ.r + 2))) * ((1 - τ.ε) * (1 - 2 * τ.ε)) ^ (τ.r + 1) * (1 - τ.ε) ^ (τ.r + 1) := by
  have pos := τ.one_sub_two_ε_pos
  calc _ ≤ 1 + ((τ.r - 1) * (τ.w * (τ.r + 2)) + 2 * (τ.r + 1) : ℕ) * -(2 * τ.ε) := by
        push_cast [Nat.cast_sub τ.one_le_r]
        linarith [τ.ε_small, mul_nonneg (sq_nonneg (τ.r - 3 : ℝ)) (mul_nonneg (Nat.cast_nonneg τ.w) τ.ε_nonneg),
          mul_le_mul_of_nonneg_left (Nat.one_le_cast (α := ℝ).2 τ.one_le_w)
            (mul_nonneg (by positivity : (0 : ℝ) ≤ τ.r + 1) τ.ε_nonneg)]
    _ ≤ _ := one_add_mul_le_pow (by linarith) _
    _ ≤ _ := by
        rw [← sub_eq_add_neg, pow_add, pow_mul _ 2, mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (pow_pos pos _).le
        linarith [mul_nonneg pos.le (sq_nonneg τ.ε)]

/-! ## The comparison -/

/-- The unknown entries of an S-box take prescribed values hardly more often than those of a random function do. -/
theorem pr_prescribed_le {C : Constraint τ} (small : C.Small) (consistent : C.Consistent h) {i : ℕ} (hi : i ∈ Icc 1 τ.r) :
    ((extension (h.known i) (h.S i)).pr fun π => ∀ b ∈ C.Z i, π.symm b = C.input i b) ≤
      τ.α ^ #(C.Z i ∩ h.known i) / τ.α ^ #(C.Z i) := by
  obtain ⟨σ, known, prescribed⟩ := consistent.extendable i hi
  have falling (k : ℕ) (hk : k ≤ τ.w * τ.q) : τ.α ^ k ≤ (τ.N - #(h.known i)).descFactorial k := by
    have size : (#(h.known i) : ℝ) ≤ τ.p + τ.w * τ.q :=
      mod_cast card_used_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_univ _)) _)
    have hk : (k : ℝ) ≤ τ.p + τ.w * τ.q := mod_cast le_add_left hk
    exact pow_le_descFactorial_sub τ.α_pos.le (by rw [α]; linarith [τ.entries_le])
  have event (π : Perm τ.X) : (∀ b ∈ C.Z i, π.symm b = C.input i b) ↔ AgreeOn (C.Z i) σ π :=
    forall₂_congr fun b hb => by rw [prescribed b hb]
  rw [← known.extension_eq, Law.pr_congr _ event, pr_extension_agreeOn, ← card_sdiff_add_card_inter (C.Z i) (h.known i), pow_add,
    div_mul_cancel_right₀ (pow_pos τ.α_pos _).ne', ← one_div]
  exact one_div_le_one_div_of_le (pow_pos τ.α_pos _) (falling _ ((card_le_card sdiff_subset).trans (small.card_le i)))

/-- Compare the S-boxes with random functions, for fixed states `ω`. -/
theorem Valid.pr_occurs_le (valid : P.Valid) (h : History o) (ω : τ.ι × ℕ → τ.State) :
    h.fill.pr (P.Occurs h · ω) ≤
      (τ.functions.ex fun f => P.payoff h f ω) / ((1 - 2 * τ.ε) ^ ((τ.r - 1) * (τ.w * (τ.r + 2))) * τ.ρ ^ #P.Λ) := by
  have pos (z : ℕ) := mul_pos (pow_pos τ.one_sub_two_ε_pos z) (pow_pos τ.ρ_pos #P.Λ)
  rw [← Law.ex_div_const]
  refine le_trans (h.fill.pr_mono fun S occurs => ⟨S, occurs, rfl⟩) <|
    pr_le_ex_of_views (ν := h.fill.map fun S i => ⇑(S i).symm) (E := fun f => ∃ S, P.Occurs h S ω ∧ (fun i => ⇑(S i).symm) = f)
      (alike_equivalence (P := P) (T := o.T) (ω := ω)) (fun _ => div_nonneg payoff_nonneg (pos _).le)
      (fun f f' alike => by rw [le_antisymm (alike.payoff_le valid) ((alike_equivalence.symm alike).payoff_le valid)]) ?_
  rintro f - ⟨S, ⟨solution, consistent, done⟩, e⟩
  rw [e] at solution consistent
  set C := P.constraint o.T f ω
  have real : (h.fill.map fun S i => ⇑(S i).symm).pr (P.Alike o.T ω f) ≤
      τ.α ^ (∑ i ∈ Icc 1 τ.r, #(C.Z i ∩ h.known i)) / τ.α ^ C.size := by
    rw [Constraint.size, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
    exact (pr_independent_forall fun i (π : Perm τ.X) => ∀ b ∈ C.Z i, π.symm b = C.input i b).trans_le
      (prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun i => pr_prescribed_le valid.small consistent)
  have ideal : τ.functions.pr (P.Alike o.T ω f) = (1 / τ.N) ^ C.size := by
    rw [Constraint.size, ← prod_pow_eq_pow_sum]
    refine (pr_independent_forall fun i (g : τ.X → τ.X) => ∀ b ∈ C.Z i, g b = f i b).trans (prod_congr rfl fun i _ => ?_)
    simpa [N] using pr_fun_forall_eq (Subtype.val_injective (p := (· ∈ C.Z i))) fun b => f i b
  rw [ideal, payoff, ite_eq_left solution, Constraint.fortune, ite_eq_left consistent, inter_eq_left.2 (show C.Λ ⊆ h.done from done),
    show C.Λ = P.Λ from rfl, mul_div_mul_right _ _ (pow_pos τ.ρ_pos _).ne', one_div_pow, one_div_mul_eq_div, div_div]
  refine real.trans (div_le_div_of_nonneg_left (pow_pos τ.α_pos _).le
    (mul_pos (pow_pos τ.one_sub_two_ε_pos _) (pow_pos τ.N_pos _)) ?_)
  rw [α, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one τ.one_sub_two_ε_pos.le (by linarith [τ.ε_nonneg]) valid.size_le)
    (pow_pos τ.N_pos _).le

/-- Compare also the states of the queries in `Λ` with uniform states. -/
theorem Valid.occurrence_le (valid : P.Valid) (h : History o) :
    P.occurrence h / (1 - τ.ε) ^ (τ.r + 1) ≤ 16 / 7 * τ.functions.ex fun f => τ.restarts.ex fun ω => P.payoff h f ω := by
  have nonneg : 0 ≤ P.occurrence h := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have entries := (τ.restarts.ex_mono fun ω => valid.pr_occurs_le h (P.pin h ω))
  rw [← occurrence, Law.ex_div_const, le_div_iff₀ (mul_pos (pow_pos τ.one_sub_two_ε_pos _) (pow_pos τ.ρ_pos _))] at entries
  have states := prod_mass_mul_ex_le (s := univ ×ˢ Icc 1 τ.r) (μ := fun _ => unif τ.State) (A := P.Λ.image fun ℓ => (ℓ, P.start ℓ))
    (image_subset_iff.2 fun ℓ _ => by simp [valid.start_le, valid.one_le_c.trans (valid.c_le_start ℓ)]) (fun z => h.state z.1 z.2)
    (φ := fun ω => τ.functions.ex fun f => P.payoff h f ω) fun _ => Law.ex_nonneg _ _ fun _ => payoff_nonneg
  have pinned (z : τ.ι × ℕ) : (z ∈ P.Λ.image fun ℓ => (ℓ, P.start ℓ)) ↔ z.1 ∈ P.Λ ∧ z.2 = P.start z.1 := by
    rw [mem_image]
    exact ⟨fun ⟨ℓ, hℓ, e⟩ => e ▸ ⟨hℓ, rfl⟩, fun ⟨hℓ, e⟩ => ⟨_, hℓ, Prod.ext rfl e.symm⟩⟩
  unfold piecewise at states
  simp only [pinned, mass_unif, τ.card_state, prod_const] at states
  rw [card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1] at states
  have both := ((mul_le_mul_of_nonneg_left entries (pow_pos (one_div_pos.2 (pow_pos τ.N_pos τ.w)) #P.Λ).le).trans states).trans_eq
    (τ.restarts.ex_comm _ _)
  have fewer : ((1 - τ.ε) * (1 - 2 * τ.ε)) ^ (τ.r + 1) ≤ (1 / (τ.N : ℝ) ^ τ.w) ^ #P.Λ * τ.ρ ^ #P.Λ := by
    rw [← mul_pow, ρ, one_div_mul_eq_div, mul_div_cancel_right₀ _ (pow_pos τ.N_pos _).ne']
    exact pow_le_pow_of_le_one (mul_pos τ.one_sub_ε_pos τ.one_sub_two_ε_pos).le
      (mul_le_one₀ (sub_le_self _ τ.ε_nonneg) τ.one_sub_two_ε_pos.le (by linarith [τ.ε_nonneg])) valid.card_Λ_le
  have loss := le_loss τ
  have positive := pow_pos τ.one_sub_two_ε_pos ((τ.r - 1) * (τ.w * (τ.r + 2)))
  generalize (1 - 2 * τ.ε) ^ ((τ.r - 1) * (τ.w * (τ.r + 2))) = a at *
  generalize ((1 - τ.ε) * (1 - 2 * τ.ε)) ^ (τ.r + 1) = b at *
  have : P.occurrence h / (1 - τ.ε) ^ (τ.r + 1) ≤ 16 / 7 * (P.occurrence h * a * b) := by
    rw [div_le_iff₀ (pow_pos τ.one_sub_ε_pos _)]
    linarith [mul_le_mul_of_nonneg_left loss nonneg]
  linarith [mul_le_mul_of_nonneg_left fewer (mul_nonneg nonneg positive.le)]

/-- At any stage of the backward phase, a pattern occurs at most a constant times as often as the random assignment solves it. -/
theorem Valid.mean_occurrence_le (valid : P.Valid) (o : Outcome τ) {k : ℕ} (hk : k ≤ τ.q) :
    (o.mean k fun h => P.occurrence h / (1 - τ.ε) ^ (τ.r + 1)) ≤ 24 / 7 * P.chance o.T o.S := by
  classical
  refine (Outcome.mean_mono hk fun h _ _ => valid.occurrence_le h).trans ?_
  have each (f ω) : o.mean k (P.payoff · f ω) ≤ 3 / 2 * if P.Solution o.T o.S (P.assignment o.T f ω) then 1 else 0 := by
    unfold payoff
    split_ifs
    · simpa using valid.small.mean_fortune_le o hk
    · simpa using (Outcome.mean_const_mul (o := o) (k := k) 0 fun _ => 0).le
  have all := τ.functions.ex_mono fun f => τ.restarts.ex_mono (each f)
  simp only [Law.ex_const_mul, ← Law.pr_eq, ← Outcome.mean_ex] at all
  rw [Outcome.mean_const_mul, chance]
  linarith

end TweakableRounds.Pattern
