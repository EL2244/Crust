import AESIndependence.Rounds.Probabilities
import OptimalRounds.FourWords.ThreeSteps
import OptimalRounds.General.Transition

/-!
# Four rounds have norm at most `5.2 / √q` (Theorem 9.1(a))

Keep the words in place and rotate the gate instead. Run backwards, four rounds are then the gates `σ₂`, `σ₁`, `σ₄`,
`σ₃` with keys around them. Each gate comes with its two random steps. The steps of the outer gates are moved to the
middle, where they become the groups of `three_steps`.

The paper carries the error of the first slide and turn into Step 1. Here it is split off first. The two parts of the
vector are orthogonal, so their errors `e` and `5 e` combine to `√26 e`.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv
open scoped RealInnerProductSpace

variable {F : Type} [Field F] [CharP F 2]

variable (F) in
/-- The rotation of the words that undoes the one in a round. -/
abbrev rotate : Perm (Block F) := permuteWords F (Equiv.addRight 1)

theorem round_inv : (fourWordRound F)⁻¹ = gate F 0 * rotate F := by
  ext x k
  fin_cases k
  exacts [(CharTwo.sub_eq_add _ _).trans (congrArg _ (one_mul _).symm), rfl, rfl, rfl]

variable [Fintype F] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : OrthRep (Perm (Block F)) E} {f : E}

variable (ρ) in
/-- The gate `σⱼ`, followed by a uniform key. -/
def keyedGate (j : Fin 4) : E →ₗ[ℝ] E := ρ.avg (translations _) ∘ₗ ρ (gate F j)

omit [CharP F 2] in
theorem norm_keyedGate_le (j : Fin 4) (f : E) : ‖keyedGate ρ j f‖ ≤ ‖f‖ :=
  ((ρ.isProjection _).norm_le _).trans_eq (ρ.norm_map _ f)

omit [CharP F 2] in
theorem keyed_keyedGate (j : Fin 4) (f : E) : ρ.Fixed (translations _) (keyedGate ρ j f) := ρ.fixed_avg _ _

theorem keyedGate_eq (j : Fin 4) (keyed : ρ.Fixed (translations _) f) :
    keyedGate ρ j f = ρ (gate F j) (ρ.avg (U F j) f) :=
  key_after_gate j keyed

/-- The steps of the gate `σ₂` turn those of `σ₁`. So these two gates leave little that `A` does not fix. -/
theorem first_two_gates (keyed : ρ.Fixed (translations _) f) (hU : ρ.Fixed (U F 2) f) (zero : ρ.avg (A F) f = 0) :
    ‖keyedGate ρ 1 f‖ ≤ e F * ‖f‖ := by
  have turned : Spans (shear 2 (· 0)) (root F 1 2) (root F 1 2 ⊔ root F 1 0) := spans_Tv fun a c => by compute_words
  have unturned : Spans (shear 2 (· 0)) (root F 1 3) (root F 1 3 ⊔ root F 1 1) := spans_Tv fun a c => by compute_words
  have spans : Spans (shear 2 (· 0)) (U F 1) (A F) := by
    convert turned.sup unturned using 1
    exacts [U_eq 1, eq_of_forall_ge_iff fun H => by simp [adding_le_iff]; grind]
  rw [keyedGate_eq 1 keyed, ρ.norm_map]
  exact spans.norm_avg_le adding_abelian (fun c => hU.mono (root_le_adding 2 0) _ (shear_mem c)) zero

/-- Moved back through the gate `σ₄`, the two steps of `σ₃` become `x₃ += c x₁` and the non-linear step `D`. -/
theorem last_two_gates (keyed : ρ.Fixed (translations _) f) :
    ‖keyedGate ρ 3 (keyedGate ρ 0 f)‖ = ‖ρ.avg (D F) (ρ.avg (root F 3 1) (ρ.avg (U F 0) f))‖ := by
  have unmoved : root F 3 1 = after (gate F 0) (root F 3 1) :=
    Subgroup.ext fun _ => (mem_after_Tv fun c => by compute_words).symm
  have moved : D F ⊔ root F 3 1 = after (gate F 0) (U F 3) := by rw [D_eq_after, unmoved, ← after_sup, U_eq]; rfl
  rw [keyedGate_eq 3 (keyed_keyedGate 0 f), keyedGate_eq 0 keyed, ← ρ.map_avg_after (gate F 0), ρ.norm_map, ρ.norm_map,
    ← moved, ρ.avg_sup commuting_same_target.normalizes]

variable [DecidableEq F]

/-- On the part that `A` fixes, the gate `σ₁` turns the step `x₂ += c x₃` into `Z`, and the three steps apply. -/
theorem last_three_gates (small : e F ≤ 1 / 128) (keyed : ρ.Fixed (translations _) f) (hU : ρ.Fixed (U F 2) f)
    (hA : ρ.Fixed (A F) f) (bias : ρ.avg (alternatingGroup _) f = 0) :
    ‖keyedGate ρ 3 (keyedGate ρ 0 (keyedGate ρ 1 f))‖ ≤ 5 * e F * ‖f‖ := by
  have idle : keyedGate ρ 1 f = ρ (gate F 1) f := by
    rw [keyedGate_eq 1 keyed, U_eq, (hA.mono (sup_le (root_le_adding 1 (1 + 1)) (root_le_adding 1 (1 + 2)))).avg_eq]
  have still_A : ρ.Fixed (A F) (ρ (gate F 1) f) := by
    rw [← ρ.avg_eq_self_iff, ρ.avg_map_comm (Tv_normalizes_adding (shear_mem 1)), hA.avg_eq]
  have now_Z : ρ.Fixed (Z F) (ρ (gate F 1) f) :=
    (hU.mono (root_le_adding 2 3)).map fun z hz => by simpa only [gate_inv] using mem_after.1 hz
  rw [last_two_gates (keyed_keyedGate 1 f), idle, ← ρ.norm_map (gate F 1) f]
  exact three_steps small (idle ▸ keyed_keyedGate 1 f) still_A now_Z (avg_alternating_map bias)

/-- The four gates with their keys, in any representation. -/
theorem four_gates (small : e F ≤ 1 / 128) (keyed : ρ.Fixed (translations _) f)
    (bias : ρ.avg (alternatingGroup _) f = 0) :
    ‖keyedGate ρ 3 (keyedGate ρ 0 (keyedGate ρ 1 (keyedGate ρ 2 f)))‖ ≤ 5.2 * e F * ‖f‖ := by
  have hT := keyed_keyedGate (ρ := ρ) 2 f
  have hU : ρ.Fixed (U F 2) (keyedGate ρ 2 f) := by
    rw [keyedGate_eq 2 keyed, ← ρ.avg_map_comm (Tv_normalizes_adding (shear_mem 1))]
    exact ρ.fixed_avg _ _
  set g := keyedGate ρ 2 f
  -- Split `g` into the part that `A` fixes and the rest. The keys and `U₂` fix both parts.
  have hT' : ρ.Fixed (translations _) (ρ.avg (A F) g) := fixed_avg_of_normalizes hT adding_normalizes_translations
  have hU' : ρ.Fixed (U F 2) (ρ.avg (A F) g) :=
    hU.avg ((U_eq 2).trans_le (sup_le (root_normalizes_adding 2 3) (root_normalizes_adding 2 0)))
  have fixed_part := last_three_gates small hT' hU' (ρ.fixed_avg _ g)
    (avg_alternating_avg (avg_alternating_avg (avg_alternating_map bias)))
  have other_part := (norm_keyedGate_le (ρ := ρ) 3 _).trans <| (norm_keyedGate_le (ρ := ρ) 0 _).trans <|
    first_two_gates (hT.sub hT') (hU.sub hU') (ρ.avg_sub_avg _ g)
  have combined : 5 * ‖ρ.avg (A F) g‖ + ‖g - ρ.avg (A F) g‖ ≤ 5.2 * ‖g‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
      nlinarith [(ρ.isProjection (A F)).sq_norm_sub g, sq_nonneg ‖g‖,
        sq_nonneg (‖ρ.avg (A F) g‖ - 5 * ‖g - ρ.avg (A F) g‖)]
  have := e_nonneg (F := F)
  calc ‖keyedGate ρ 3 (keyedGate ρ 0 (keyedGate ρ 1 g))‖
    _ ≤ 5 * e F * ‖ρ.avg (A F) g‖ + e F * ‖g - ρ.avg (A F) g‖ := by
      simpa only [← map_add, add_sub_cancel] using norm_add_le_of_le fixed_part other_part
    _ ≤ 5.2 * e F * ‖g‖ := by linarith [mul_le_mul_of_nonneg_left combined this]
    _ ≤ 5.2 * e F * ‖f‖ := by gcongr; exact norm_keyedGate_le 2 f

/-- Four rounds of the inverse cipher are the four gates, up to rotations of the words. -/
theorem four_rounds_backwards {t : ℕ} (small : e F ≤ 1 / 128) {f : TupleSpace (Block F) t}
    (bias : (tuples _ t).avg (alternatingGroup _) f = 0) : ‖cipherOp t (fourWordRound F)⁻¹ 4 f‖ ≤ 5.2 * e F * ‖f‖ := by
  let ρ := tuples (Block F) t
  let turn := ρ (rotate F)
  have past_key (f) : turn (keyAverage _ t f) = keyAverage _ t (turn f) :=
    (ρ.avg_map_comm (adding_normalizes_translations (permuteWords_mem_SL _)) f).symm
  have past_gate (j f) : turn (keyedGate ρ j f) = keyedGate ρ (j + 1) (turn f) := by
    have : rotate F * gate F j = gate F (j + 1) * rotate F := by simp [permuteWords_mul_shear, add_right_comm j 2 1]
    exact (past_key _).trans (congrArg _ (by rw [← ρ.mul_apply, this, ρ.mul_apply]))
  have one_round (r) :
      cipherOp t (fourWordRound F)⁻¹ (r + 1) f = keyedGate ρ 0 (turn (cipherOp t (fourWordRound F)⁻¹ r f)) := by
    rw [cipherOp_succ, round_inv]; rfl
  have unrolled : cipherOp t (fourWordRound F)⁻¹ 4 f =
      turn (keyedGate ρ 3 (keyedGate ρ 0 (keyedGate ρ 1 (keyedGate ρ 2 (keyAverage _ t (turn (turn (turn f)))))))) := by
    simp only [one_round, cipherOp_zero, past_gate, past_key, Fin.reduceAdd]
  have := e_nonneg (F := F)
  rw [unrolled, ρ.norm_map]
  refine (four_gates small (ρ.fixed_avg _ _) <|
    avg_alternating_avg (avg_alternating_map (avg_alternating_map (avg_alternating_map bias)))).trans ?_
  gcongr
  exact ((ρ.isProjection _).norm_le _).trans (by simp only [OrthRep.norm_map, le_rfl])

omit [DecidableEq F] in
/-- **Theorem 9.1(a).** An operator has the same norm as its adjoint. -/
theorem four_rounds {t : ℕ} (small : e F ≤ 1 / 128) (ht : t + 2 ≤ Fintype.card (Block F)) :
    ShrinksBias (fourWordCipher F 4) t (5.2 * e F) := by
  classical
  refine (shrinksBias_iterated_iff (fourWordRound F) 4).2 fun f hf => ?_
  have back := four_rounds_backwards small (IsBias.avg_alternating (cipherOp_mem_biases (fourWordRound F) 4 hf) ht)
  have := e_nonneg (F := F)
  refine le_of_sq_le_mul (by positivity) ?_
  rw [← real_inner_self_eq_norm_sq, inner_cipherOp]
  exact (real_inner_le_norm _ _).trans (by linarith [mul_le_mul_of_nonneg_left back (norm_nonneg f)])

end OptimalRounds.FourWords
