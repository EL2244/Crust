import PlantedClique.TensorPca.Security.HiddenSpikes

/-!
# In a null run, Bob's reply can be drawn last

In a null run, Alice's direction is independent of the first two messages. So her shortened vector `F c` has the same
law whatever Bob has replied, and given his direction the turns are independent of his reply. We draw the turns first,
with any fixed `F`. Then we redraw Bob's direction, and let him reply with the new one. His spikes are now the random
spikes of `HiddenSpikes`.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {Ω C : Type} [MeasurableSpace Ω] {k m n t : ℕ} {s : ℝ} {F : Wide n t}

/-- A null conversation in which Bob's reply is still missing. -/
structure Unanswered (n t : ℕ) (C : Type) where
  /-- Alice's first message. -/
  Y : Matrix (Fin (n ^ (t + 1))) C ℝ
  /-- Bob's direction. -/
  d : Vec n t
  /-- The messages of the turns. -/
  bases : Bases n t
  /-- Alice's last number. -/
  α : ℝ

namespace Unanswered

instance : MeasurableSpace (Unanswered n t C) := .comap (fun ω => (ω.Y, ω.d, ω.bases, ω.α)) inferInstance

private theorem fields : Measurable fun ω : Unanswered n t C => (ω.Y, ω.d, ω.bases, ω.α) := comap_measurable _

@[fun_prop] theorem measurable_Y : Measurable fun ω : Unanswered n t C => ω.Y := fields.fst
@[fun_prop] theorem measurable_d : Measurable fun ω : Unanswered n t C => ω.d := fields.snd.fst
@[fun_prop] theorem measurable_bases : Measurable fun ω : Unanswered n t C => ω.bases := fields.snd.snd.fst
@[fun_prop] theorem measurable_α : Measurable fun ω : Unanswered n t C => ω.α := fields.snd.snd.snd

@[fun_prop] theorem measurable_mk {Y : Ω → Matrix (Fin (n ^ (t + 1))) C ℝ} {d : Ω → Vec n t} {Us : Ω → Bases n t}
    {α : Ω → ℝ} (hY : Measurable Y) (hd : Measurable d) (hU : Measurable Us) (hα : Measurable α) :
    Measurable fun ω => mk (Y ω) (d ω) (Us ω) (α ω) :=
  measurable_comap_iff.2 (hY.prodMk (hd.prodMk (hU.prodMk hα)))

/-- Bob's last number. -/
def β (ω : Unanswered n t C) : ℝ := ω.d ⬝ᵥ ω.bases.line

@[fun_prop] theorem measurable_β : Measurable (β : Unanswered n t C → _) := by unfold β; fun_prop

/-- The outcome in which Bob replies with `X`. -/
abbrev outcome (ω : Unanswered n t C) (X : Wide n t) : Outcome n t C := ⟨ω.Y, X, ω.bases, ω.α, ω.β⟩

end Unanswered

/-! ## The conversation without the reply -/

/-- The turns that follow the message `Y`, if Alice shortens her direction by a fixed `F`. -/
private def afterMessage (F : Wide n t) (Y : Matrix (Fin (n ^ (t + 1))) C ℝ) : Random (Unanswered n t C) :=
  (sphere _).bind fun d => (talk F d).map fun (Us, c) => ⟨Y, d, Us, (F *ᵥ c) ⬝ᵥ Us.line⟩

@[fun_prop] private theorem measurable_afterMessage (F : Wide n t) : Measurable (afterMessage (C := C) F) := by
  unfold afterMessage; fun_prop

/-- The same, with Alice's direction drawn first. -/
private theorem afterMessage_eq (Y : Matrix (Fin (n ^ (t + 1))) C ℝ) : afterMessage F Y = (sphere _).bind fun c =>
    ((sphere _).bind fun d => (turns (F *ᵥ c) d).map fun Us => (Us, d)).map fun (Us, d) =>
      ⟨Y, d, Us, (F *ᵥ c) ⬝ᵥ Us.line⟩ := by
  simp only [afterMessage, talk]
  flatten
  exact Random.bind_comm _ _

/-- Alice's shortened vector is not zero, because its first entry is not. -/
private theorem ae_shortened_ne_zero [NeZero n] (hF : F * Fᵀ = 1) : ∀ᵐ c ∂(sphere _).toMeasure, F *ᵥ c ≠ 0 := by
  have row : l2Norm (Fᵀ *ᵥ Pi.single 0 1) = 1 := (l2Norm_isometry_mulVec (V := Fᵀ) hF _).trans (by simp)
  exact (ae_sphere_dotProduct_ne_zero (ne_zero_of_unit row)).mono fun c entry zero =>
    entry (by rw [adjoint_dotProduct, zero, dotProduct_zero])

variable [Fintype C]

variable (C) in
/-- The law of a null conversation without the reply. The fixed matrix `F` stands in for the polar factor. -/
def unanswered (F : Wide n t) : Random (Unanswered n t C) := (gaussianMatrix _ C).bind (afterMessage F)

theorem ae_unanswered [NeZero n] (hF : F * Fᵀ = 1) :
    ∀ᵐ ω ∂(unanswered C F).toMeasure, l2Norm ω.d = 1 ∧ ω.bases.Orthonormal :=
  Random.ae_bind <| ae_of_all _ fun _ => Random.ae_bind <| ae_sphere.mono fun _ hd =>
    Random.ae_map_of ((ae_talk hF hd).mono fun _ ⟨_, orthonormal, _⟩ => ⟨hd, orthonormal⟩)

/-- The number `w = √M α β` is at most 1 on average. -/
theorem unanswered_product [NeZero n] (hF : F * Fᵀ = 1) :
    (unanswered C F).MeanLE (fun ω => √((n : ℝ) ^ (t + 1)) * (ω.α * ω.β)) 1 :=
  .bind_const <| ae_of_all _ fun _ => .bind_const (ae_sphere.mono fun _ hd => .map (talk_product hF hd))

/-! ## Drawing the reply last -/

/-- Bob's reply to the first message of `ω`, with the strength `s`, the direction `d` and the tensor `ψ`. -/
abbrev Unanswered.answer (ω : Unanswered n t C) (s : ℝ) (d : Vec n t) (ψ : C → ℝ) : Random (Wide n t) :=
  withNoise (s • vecMulVec d (ω.Y *ᵥ ψ))

/-- A null conversation, with Bob's reply drawn after the turns. -/
private theorem reply_last [NeZero n] (hF : F * Fᵀ = 1) (ψ : C → ℝ) :
    conversation n t s 0 ψ = (unanswered C F).bind fun ω => (ω.answer s ω.d ψ).map fun X => ω.outcome X := by
  have noise (c : Vec n (t + 1)) : withNoise (√((n : ℝ) ^ (t + 1)) • vecMulVec c (0 : C → ℝ)) = gaussianMatrix _ C := by
    simp [withNoise, show vecMulVec c (0 : C → ℝ) = 0 from Matrix.ext fun _ _ => mul_zero _]
  simp only [conversation, noise, unanswered, Unanswered.answer, Unanswered.outcome, Unanswered.β]
  unfold afterMessage talk
  flatten
  -- Alice's direction can wait for her message, for Bob's direction and for his reply.
  refine (Random.bind_comm _ _).trans (Random.bind_congr _ fun Y => ?_)
  refine (Random.bind_comm _ _).trans (Random.bind_congr _ fun d => (Random.bind_comm _ _).trans ?_)
  -- Shortening it by `F` gives the same law as shortening it by the polar factor of the reply.
  refine (Random.bind_congr_ae <| (ae_withNoise _).mono fun X hX =>
    Random.bind_of_map_eq (spherical_sphere.map_mulVec_congr hX hF)
      fun x => (turns x d).bind fun Us => .pure (Outcome.mk Y X Us (x ⬝ᵥ Us.line) (d ⬝ᵥ Us.line))).trans ?_
  -- Now no other draw depends on the reply, so it can wait in turn.
  exact (Random.bind_comm _ _).trans (Random.bind_congr _ fun c => Random.bind_comm _ _)

/-- **Lemma 14.8(b).** A null conversation, with Bob's reply drawn last and from a redrawn direction. -/
theorem null_conversation [NeZero n] (hF : F * Fᵀ = 1) (ψ : C → ℝ) : conversation n t s 0 ψ
    = (unanswered C F).bind fun ω => (redraw ω.bases ω.d).bind fun d => (ω.answer s d ψ).map fun X => ω.outcome X :=
  calc _ = (unanswered C F).bind fun ω => (redraw ω.bases ω.d).bind fun d =>
          (ω.answer s d ψ).map fun X => Outcome.mk ω.Y X ω.bases ω.α (d ⬝ᵥ ω.bases.line) := by
        -- Given Alice's direction, Bob's can be redrawn.
        rw [reply_last hF, unanswered, Random.bind_bind _, Random.bind_bind _]
        refine Random.bind_congr _ fun Y => ?_
        rw [afterMessage_eq, Random.bind_bind _, Random.bind_bind _]
        refine Random.bind_congr_ae ((ae_shortened_ne_zero hF).mono fun c nonzero => ?_)
        conv_lhs => rw [redraw_bob nonzero]
        flatten
        rfl
    _ = _ := by
        -- This does not change his last number.
        refine Random.bind_congr_ae ((ae_unanswered hF).mono fun ω ⟨_, orthonormal⟩ => ?_)
        exact Random.bind_congr_ae ((orthonormal.ae_redraw ω.d).mono fun d ⟨_, same⟩ => by rw [same]; rfl)

/-- Fresh directions and a signal for Bob, given the conversations `ω`. -/
abbrev bobUnknowns (H : Network k) (ω : Fin k → Unanswered n t (Triple m)) :=
  unknowns H m (fun u => (ω u).bases) fun u => (ω u).d

/-- The mean of `f` if Bob draws these, and answers the conversations `ω` with the strength `s` and the signs `σ`. -/
def answeredMean (H : Network k) (s : ℝ) (f : (Fin k → Outcome n t (Triple m)) → ℝ)
    (ω : Fin k → Unanswered n t (Triple m)) (σ : Fin k → Bool) : ℝ :=
  (bobUnknowns H ω).ex fun (d, ψ) =>
    (Random.pi fun u => (ω u).answer s (d u) (sgn (σ u) • ψ u)).ex fun X => f fun u => (ω u).outcome (X u)

section

variable (H : Network k) {f : (Fin k → Outcome n t (Triple m)) → ℝ} {B : ℝ}

@[fun_prop] theorem measurable_answeredMean (hf : Measurable f) (σ : Fin k → Bool) :
    Measurable fun ω => answeredMean H s f ω σ := by
  unfold answeredMean; fun_prop

theorem abs_answeredMean_le (bounded : ∀ o, |f o| ≤ B) (ω σ) : |answeredMean H s f ω σ| ≤ B :=
  Random.abs_ex_le_const _ fun _ => Random.abs_ex_le_const _ fun _ => bounded _

/-- A mean over a null run, with Bob's signal, his directions and his replies drawn last. -/
theorem ex_replies_last [NeZero n] (hF : F * Fᵀ = 1) (hf : Measurable f) (bounded : ∀ o, |f o| ≤ B)
    (σ : Fin k → Bool) : ((signal H m).ex fun ψ => (Random.pi fun u => conversation n t s 0 (sgn (σ u) • ψ u)).ex f)
      = ((unanswered _ F).iid (Fin k)).ex fun ω => answeredMean H s f ω σ := by
  have split {α : Type} [MeasurableSpace α] (μ : Random α) (K) (hK : Measurable K) :=
    μ.ex_bind_of_bounded (f := K) bounded hK hf
  -- Make each of the three draws at all nodes before the next.
  simp (disch := fun_prop) only [null_conversation hF, Random.pi_bind, Random.pi_map, split, Random.ex_map]
  -- Then let the signal wait for the first of them, and draw it together with the directions.
  refine (Random.ex_comm_of_le (integrable_const B) (ae_of_all _ fun _ _ => ?_)).trans
    (Random.ex_congr _ fun ω => Eq.symm (Random.ex_prod_symm (.of_bounded (C := B) (by fun_prop) fun _ => ?_)))
  · exact Random.abs_ex_le_const _ fun _ => Random.abs_ex_le_const _ fun _ => bounded _
  · exact Random.abs_ex_le_const _ fun _ => bounded _

end

/-! ## The other messages are typical -/

/-- The norm of Alice's first message is at most `n` times the amplitude of Bob's spike, which comes to `n ^ (3/4) √M`.
And the turns hide Bob's direction. -/
abbrev Unanswered.Typical (ω : Unanswered n (turnCount k) (Triple (side k n))) : Prop :=
  ω.Y.opNorm ≤ n * amplitude k n (turnCount k) ∧ Hides ω.bases ω.d

/-- The first condition rarely fails, since a Gaussian matrix of side `M` has the norm `O(√M)`. -/
private theorem message_is_short (k A : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    ((gaussianMatrix (Fin (n ^ (turnCount k + 1))) (Triple (side k n))).pr fun Y =>
      n * amplitude k n (turnCount k) < Y.opNorm) ≤ 1 / (n : ℝ) ^ A := by
  have estimates : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 20 * √(√n) ≤ n ∧ Real.exp (-n) ≤ 1 / (n : ℝ) ^ A := by growth
  filter_upwards [estimates] with n ⟨hn, room, negligible⟩
  have : NeZero n := ⟨by omega⟩
  have rare := pr_opNorm_gaussianMatrix_le (Fin (n ^ (turnCount k + 1))) (Triple (side k n))
    (by rw [card_cells, Fintype.card_fin])
  rw [Fintype.card_fin, Nat.cast_pow, sqrt_rows] at rare
  have generous := calc
    20 * sqrtM k n = 20 * √(√n) * amplitude k n (turnCount k) := by rw [sqrtM, amplitude, threshold_side]; ring
    _ ≤ n * amplitude k n (turnCount k) := by gcongr
  calc _ ≤ Real.exp (-(n : ℝ) ^ (turnCount k + 1)) := (Random.pr_mono _ fun Y => generous.trans_lt).trans rare
    _ ≤ Real.exp (-n) := by gcongr; exact le_self_pow₀ (one_le_cast n) (Nat.succ_ne_zero _)
    _ ≤ _ := negligible

/-- The second rarely fails by Lemma 14.8(c). So a conversation is typical, except with a probability that is below
every power of `1 / n`. -/
theorem unanswered_typical (k A : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, ∀ F : Wide n (turnCount k), F * Fᵀ = 1 →
    ((unanswered (Triple (side k n)) F).pr fun ω => ¬ω.Typical) ≤ 1 / (n : ℝ) ^ A := by
  have both : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ (A + 1) + 1 / (n : ℝ) ^ (A + 1) ≤ 1 / (n : ℝ) ^ A := by growth
  filter_upwards [message_is_short k (A + 1), bob_is_hidden (turnCount k) (A + 1), both, eventually_neZero]
    with n short hidden both _ F hF
  have given (Y) (usual : ¬n * amplitude k n (turnCount k) < opNorm Y) :
      ((afterMessage F Y).pr fun ω => ¬ω.Typical) ≤ 1 / (n : ℝ) ^ (A + 1) := by
    rw [afterMessage_eq]
    refine Random.pr_bind_le ((ae_shortened_ne_zero hF).mono fun c nonzero => (Random.pr_map _).trans_le ?_)
    simpa only [Unanswered.Typical, not_lt.1 usual, true_and] using hidden _ nonzero
  exact (Random.pr_bind_le_add _ (by positivity) (ae_of_all _ given)).trans ((add_le_add short le_rfl).trans both)

end PlantedClique.Pca
