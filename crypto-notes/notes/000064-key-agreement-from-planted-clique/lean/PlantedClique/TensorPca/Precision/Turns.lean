import PlantedClique.TensorPca.Precision.Stability

/-!
# The turns in finite precision

Suppose that all messages so far are roundings of the exact ones. Then the next message is computed with an error far
below its own mesh, so it too is nearly always a rounding of the exact one. The hypothesis of this induction is
`Tracks`, and its result is `Tracks.close`.

The speaker has to normalize a vector, and at the end each party needs the sign of a number. None of these is too small,
because the vectors only get shorter while their inner product stays the same.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix Rounded

variable {Ω : Type} [MeasurableSpace Ω] {n t w S : ℕ} {Λ δ : ℝ}

/-! ## The rounding of the exact turns -/

/-- The exact messages of the turns, rounded. -/
def roundBases (w : ℕ) : ∀ {t}, Bases n t → Law (Turns (Sent n w) t)
  | 0, _ => .pure ()
  | t + 1, Us => (roundedMatrix ((t + 1) * w) Us.head).prod (roundBases w Us.tail)

@[fun_prop] theorem measurable_roundBases (w : ℕ) : Measurable (roundBases w : Bases n t → _) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact measurable_law_prod (by fun_prop) (ih.fun_comp Bases.measurable_tail)

/-- With `t` turns to go, let the next speaker end with the number `α` and the listener with `β`. These are their signs,
with that of the party who speaks last in the first place, as in `Rounded.turns`. -/
def lastSigns (t : ℕ) (α β : ℝ) : Law (Bool × Bool) := .pure (Prod.swap^[t] (0 ≤ β, 0 ≤ α))

theorem lastSigns_of_odd (odd : t % 2 = 1) (α β : ℝ) : lastSigns t α β = .pure (decide (0 ≤ α), decide (0 ≤ β)) := by
  rw [lastSigns, Function.Involutive.iterate_odd Prod.swap_swap (Nat.odd_iff.2 odd), Prod.swap]

@[fun_prop] theorem measurable_lastSigns {α β : Ω → ℝ} (hα : Measurable α) (hβ : Measurable β) :
    Measurable fun ω => lastSigns t (α ω) (β ω) :=
  (measurable_of_finite fun signs : Bool × Bool => Law.pure (Prod.swap^[t] signs)).comp (by fun_prop)

/-- What the turns in finite precision should give: the rounded messages of the exact turns between a speaker with `x`
and a listener with `y`, and the signs of their last numbers. -/
def idealTurns (w : ℕ) (x y : Vec n t) : Law (Turns (Sent n w) t × Bool × Bool) :=
  (turns x y).mixture fun Us => (roundBases w Us).prod (lastSigns t (x ⬝ᵥ Us.line) (y ⬝ᵥ Us.line))

@[fun_prop] theorem measurable_idealTurns {x y : Ω → Vec n t} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ω => idealTurns w (x ω) (y ω) := by
  unfold idealTurns; fun_prop

/-- Putting one more message in front of a transcript. -/
def prependBasis (Z : Sent n w t) (later : Law (Turns (Sent n w) t × Bool × Bool)) :
    Law (Turns (Sent n w) (t + 1) × Bool × Bool) :=
  later.map fun r => ((Z, r.1), r.2)

/-- The turns in finite precision are one announcement, followed by the other turns with the roles changed. -/
theorem Rounded.turns_succ (σ : State (Sent n w) (Held n S) (t + 1)) : Rounded.turns n w S (t + 1) σ =
    (speak n w S t σ.1 σ.2.1).bind fun s => prependBasis s.1 (Rounded.turns n w S t (s.1, σ.2.2, s.2)) := rfl

/-- So are the rounded exact turns, but there the parties go on with the exact basis. -/
theorem idealTurns_succ (x y : Vec n (t + 1)) : idealTurns w x y = (announce (Fin (n ^ t)) x).mixture fun U =>
    (roundedMatrix ((t + 1) * w) U).bind fun Z => prependBasis Z (idealTurns w (Uᵀ *ᵥ y) (Uᵀ *ᵥ x)) := by
  simp only [idealTurns, prependBasis, turns]
  rw [Random.bind_mixture _]
  refine congrArg _ (funext fun U => ?_)
  simp (disch := fun_prop) only [← Random.mixture_map]
  rw [Random.map_mixture _, ← Random.mixture_comm _ _]
  simp only [adjoint_dotProduct]
  rfl

/-! ## What holds between two turns -/

/-- In the exact run the last basis was `B`, the listener holds `y`, and the speaker has yet to project `x` onto `B`.
The state `σ` agrees with these to the precision of the last message. The parties' exact vectors have length at most 1,
and their inner product is not tiny. -/
structure Tracks (Λ : ℝ) (B : Basis n t) (x : Vec n (t + 1)) (y : Vec n t) (σ : State (Sent n w) (Held n S) t) :
    Prop where
  basis : NearMatrix Λ ((t + 1) * w) 1 B (mat (entries σ.1))
  speaker : NearVector Λ ((t + 1) * w) 0 x (entries σ.2.1)
  listener : NearVector Λ ((t + 1) * w) 0 y (entries σ.2.2)
  speaker_short : l2Norm (Bᵀ *ᵥ x) ≤ 1
  listener_short : l2Norm y ≤ 1
  innerProduct : Λ⁻¹ ≤ |(Bᵀ *ᵥ x) ⬝ᵥ y|

/-- A turn makes no vector longer. -/
private theorem l2Norm_projection_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (Z : Matrix I J ℝ) {x : I → ℝ}
    (short : l2Norm x ≤ 1) : l2Norm ((polar Z)ᵀ *ᵥ x) ≤ 1 :=
  (opNorm_le_one_iff.1 ((opNorm_transpose _).trans_le (opNorm_polar_le Z)) x).trans short

/-- A turn keeps the inner product. -/
theorem dotProduct_announced {x : Vec n (t + 1)} {o : Vec n t} (hx : l2Norm (unit x) = 1) (ho : l2Norm o = 1)
    (G : Basis n t) (y : Vec n (t + 1)) :
    ((polar (spanning (unit x) o G))ᵀ *ᵥ y) ⬝ᵥ ((polar (spanning (unit x) o G))ᵀ *ᵥ x) = x ⬝ᵥ y := by
  obtain ⟨forth, back⟩ := polar_spanning hx ho G
  generalize polar (spanning (unit x) o G) = U at forth back
  rw [adjoint_dotProduct, ← l2Norm_smul_unit x, mulVec_smul, mulVec_smul, back, forth, dotProduct_comm]

namespace Tracks

variable {B : Basis n t} {x : Vec n (t + 1)} {y : Vec n t} {σ : State (Sent n w) (Held n S) t}

/-- A state whose basis is the rounding of an exact polar factor. -/
theorem of_polar {Z : Basis n t} (mem : σ.1 ∈ (roundedMatrix ((t + 1) * w) (polar Z)).support)
    (speaker : NearVector Λ ((t + 1) * w) 0 x (entries σ.2.1))
    (listener : NearVector Λ ((t + 1) * w) 0 y (entries σ.2.2)) (speaker_short : l2Norm x ≤ 1)
    (listener_short : l2Norm y ≤ 1) (large : Λ⁻¹ ≤ |((polar Z)ᵀ *ᵥ x) ⬝ᵥ y|) : Tracks Λ (polar Z) x y σ :=
  ⟨.of_rounded (k := 0) speaker.few listener.few
    (fun i j => (norm_apply_le_opNorm _ i j).trans (by simpa using opNorm_polar_le Z)) mem,
    speaker, listener, l2Norm_projection_le Z speaker_short, listener_short, large⟩

/-- By the Cauchy–Schwarz inequality, neither vector is tiny. -/
theorem speaker_long (h : Tracks Λ B x y σ) : Λ⁻¹ ≤ l2Norm (Bᵀ *ᵥ x) :=
  (h.innerProduct.trans (abs_dotProduct_le _ _)).trans (mul_le_of_le_one_right (l2Norm_nonneg _) h.listener_short)

theorem listener_long (h : Tracks Λ B x y σ) : Λ⁻¹ ≤ l2Norm y :=
  (h.innerProduct.trans (abs_dotProduct_le _ _)).trans (mul_le_of_le_one_left (l2Norm_nonneg _) h.speaker_short)

theorem speaker_direction (h : Tracks Λ B x y σ) (ample : Ample Λ w) : l2Norm (unit (Bᵀ *ᵥ x)) = 1 :=
  l2Norm_unit (l2Norm_pos.1 ((inv_pos.2 (by linarith [ample.large])).trans_le h.speaker_long))

end Tracks

/-! ## The induction -/

private theorem close_bind_of_support {X Y : Type} {μ : Law Y} {ν : Law X} {f : X → Law Y}
    (h : ∀ x ∈ ν.support, Close δ μ (f x)) : Close δ μ (ν.bind f) := by
  simpa only [Law.bind_const] using Close.bind_support ν h

/-- When no turn is left, both parties find the right signs. -/
theorem Tracks.turns_zero {B : Basis n 0} {x : Vec n 1} {y : Vec n 0} {σ : State (Sent n w) (Held n S) 0}
    (h : Tracks Λ B x y σ) (ample : Ample Λ w) (fine : w ≤ S) :
    Rounded.turns n w S 0 σ = idealTurns w (Bᵀ *ᵥ x) y := by
  have single (v : Vec n 0) : l2Norm v = |∑ i, v i| :=
    (by simp [l2Norm_real, Real.sqrt_sq_eq_abs] : ∀ v : Fin 1 → ℝ, l2Norm v = |∑ i, v i|) v
  have first : Rounded.sign S (∑ i, entries σ.2.2 i) = .pure (decide (0 ≤ ∑ i, y i)) :=
    h.listener.sum.sign (h.listener_long.trans_eq (single _)) ample (by omega) (by omega)
  have second :
      Rounded.sign S (∑ i, ((mat (entries σ.1))ᵀ *ᵥ entries σ.2.1) i) = .pure (decide (0 ≤ ∑ i, (Bᵀ *ᵥ x) i)) :=
    (h.basis.transpose.mulVec h.speaker).sum.sign (h.speaker_long.trans_eq (single _)) ample (by omega) (by omega)
  simp only [idealTurns, turns]
  rw [Random.pure_mixture _]
  simp only [Rounded.turns, takeTurns, Law.pure_bind, Bases.line, dotProduct, mul_one, first, second]
  rfl

section

variable {B : Basis n (t + 1)} {x : Vec n (t + 2)} {y : Vec n (t + 1)} {σ : State (Sent n w) (Held n S) (t + 1)}

/-- If the speaker sends a rounding `Z` of the exact basis `U`, and keeps a vector `x'` that is nearly right, then the
next state agrees with the exact one to `w` places fewer. -/
theorem Tracks.next (h : Tracks Λ B x y σ) (ample : Ample Λ w) {o : Vec n t} {G U : Basis n t} (ho : l2Norm o = 1)
    (hU : U = polar (spanning (unit (Bᵀ *ᵥ x)) o G)) {Z : Sent n w t} {x' : Held n S t}
    (sent : Z ∈ (roundedMatrix ((t + 1) * w) U).support)
    (kept : NearVector Λ ((t + 2) * w) 97 (Uᵀ *ᵥ Bᵀ *ᵥ x) (entries x')) :
    Tracks Λ U y (Uᵀ *ᵥ Bᵀ *ᵥ x) (Z, σ.2.2, x') := by
  subst hU
  have coarser : (t + 1) * w + w ≤ (t + 2) * w := (add_one_mul _ w).ge
  have short := l2Norm_projection_le (spanning (unit (Bᵀ *ᵥ x)) o G) h.speaker_short
  refine .of_polar sent (h.listener.coarsen h.listener_short ample coarser) (kept.coarsen short ample coarser)
    h.listener_short short ?_
  rw [dotProduct_announced (h.speaker_direction ample) ho]
  exact h.innerProduct

/-- One more turn adds at most `5 δ` to the statistical distance. -/
theorem Tracks.close_succ (h : Tracks Λ B x y σ) {T : ℕ} (stable : Stable n T Λ δ) (ample : Ample Λ w)
    (fine : (t + 2) * w ≤ S) {ε : ℝ} (nonneg : 0 ≤ ε)
    (later : ∀ {B : Basis n t} {x y} {σ : State (Sent n w) (Held n S) t}, Tracks Λ B x y σ →
      Close ε (idealTurns w (Bᵀ *ᵥ x) y) (Rounded.turns n w S t σ)) :
    Close (ε + 5 * δ) (idealTurns w (Bᵀ *ᵥ x) y) (Rounded.turns n w S (t + 1) σ) := by
  have large := ample.large
  have := stable.nonneg ample
  have : NeZero n := ⟨stable.pos.ne'⟩
  have near_v : NearVector Λ ((t + 2) * w) 3 (Bᵀ *ᵥ x) _ := h.basis.transpose.mulVec h.speaker
  have columns : Fintype.card (Fin (n ^ t)) ≤ Λ := (Nat.cast_le.2 (card_le_card_succ n t)).trans near_v.few
  rw [idealTurns_succ, Rounded.turns_succ]
  simp (disch := fun_prop) only [announce, prependBasis, Random.bind_mixture, Random.map_mixture, speak,
    Rounded.announce, Law.prod, Law.bind_bind, Law.map_bind]
  -- The speaker's coins `o` and `G` are roundings of the exact coins, and these give a well-conditioned matrix.
  refine ((coupled_sphere large columns fine).close (δ' := Λ⁻¹ + δ + (ε + Λ⁻¹)) (by positivity)
    fun o o' ⟨ho, near_o⟩ => ?_).mono (by linarith [stable.small])
  have likely := stable.turn t _ o (h.speaker_direction ample) ho
  refine ((coupled_gaussianMatrix large near_v.few columns fine).and likely).close (by positivity)
    fun G G' ⟨near_G, conditioned⟩ => ?_
  -- So the new basis is nearly right, and we may suppose that a rounding of the exact one is sent.
  have near_U : NearMatrix Λ ((t + 2) * w) 55 (polar (spanning (unit (Bᵀ *ᵥ x)) o G)) (Rounded.basis _ o' G') :=
    ((near_v.unit h.speaker_long fine).spanning near_o near_G).polar (by simpa using conditioned)
  refine near_U.send ample (by linarith) fun Z sent => close_bind_of_support fun x' kept => ?_
  -- Then the later turns start from a state that agrees with the exact one.
  exact (later (h.next ample ho rfl sent ((near_U.transpose.mulVec near_v).rounded kept fine).mono)).map _

end

/-- The turns in finite precision are close to a rounding of the exact turns. -/
theorem Tracks.close {B : Basis n t} {x : Vec n (t + 1)} {y : Vec n t} {σ : State (Sent n w) (Held n S) t}
    (h : Tracks Λ B x y σ) {T : ℕ} (stable : Stable n T Λ δ) (ample : Ample Λ w) (fine : (t + 1) * w ≤ S) :
    Close (5 * t * δ) (idealTurns w (Bᵀ *ᵥ x) y) (Rounded.turns n w S t σ) := by
  have nonneg := stable.nonneg ample
  induction t with
  | zero => exact .of_eq (h.turns_zero ample (by omega)).symm (by simp)
  | succ t ih =>
    refine (h.close_succ stable ample fine (ε := 5 * t * δ) (by positivity) fun next => ih next (by linarith)).mono ?_
    push_cast
    linarith

end PlantedClique.Pca
