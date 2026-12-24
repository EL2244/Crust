import PlantedClique.TensorPca.Turns.Announcing
import PlantedClique.TensorPca.Turns.Blocks

/-!
# The turns, read backwards (Lemma 14.8(a) and (b))

We follow one party, whose vector has a uniform direction, and fix the other party's vector. In each turn we may draw
the message and the block norm first, then the shorter vector, which again has a uniform direction, and only then the
longer one. So the direction that the longer vector has in the block is drawn last, and no message depends on it.

The paper speaks of conditional laws. We say instead that drawing these directions again leaves the joint law unchanged,
which means the same and needs no conditioning on events of probability 0.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {n t : ℕ}

/-! ## The messages, together with one party's vector -/

/-- The party has a uniform vector of length `r` and speaks next. The other party holds `y`. -/
def speaking (r : ℝ) (y : Vec n t) : Random (Bases n t × Vec n t) :=
  (shell _ r).bind fun x => (turns x y).map fun Us => (Us, x)

/-- The same, when the other party speaks next. -/
def listening (r : ℝ) (y : Vec n t) : Random (Bases n t × Vec n t) :=
  (shell _ r).bind fun x => (turns y x).map fun Us => (Us, x)

/-- The same, when the other party has just announced `U`, and `y` is its vector in that basis. -/
def hearing (U : Basis n t) (r : ℝ) (y : Vec n t) : Random (Bases n (t + 1) × Vec n (t + 1)) :=
  (shell _ r).bind fun x => (turns (Uᵀ *ᵥ x) y).map fun Us => (.cons U Us, x)

/-- One step back: put `U` before the messages, and add to the vector a fresh part in the block, as long as that of
`x`. -/
def prepend (U : Basis n t) (x : Vec n (t + 1)) (later : Random (Bases n t × Vec n t)) :
    Random (Bases n (t + 1) × Vec n (t + 1)) :=
  later.bind fun p => (lift U x p.2).map fun z => (.cons U p.1, z)

section

variable {U : Ω → Basis n t} {r : Ω → ℝ} {x : Ω → Vec n (t + 1)} {y : Ω → Vec n t}

@[fun_prop] theorem measurable_speaking (hr : Measurable r) (hy : Measurable y) :
    Measurable fun ω => speaking (r ω) (y ω) := by
  unfold speaking; fun_prop

@[fun_prop] theorem measurable_listening (hr : Measurable r) (hy : Measurable y) :
    Measurable fun ω => listening (r ω) (y ω) := by
  unfold listening; fun_prop

@[fun_prop] theorem measurable_hearing (hU : Measurable U) (hr : Measurable r) (hy : Measurable y) :
    Measurable fun ω => hearing (U ω) (r ω) (y ω) := by
  unfold hearing; fun_prop

@[fun_prop] theorem measurable_prepend {later : Ω → Random (Bases n t × Vec n t)} (hU : Measurable U)
    (hx : Measurable x) (h : Measurable later) : Measurable fun ω => prepend (U ω) (x ω) (later ω) := by
  unfold prepend; fun_prop

end

variable {U : Basis n t} {r : ℝ}

theorem card_le_card_succ (n t : ℕ) [NeZero n] : Fintype.card (Fin (n ^ t)) ≤ Fintype.card (Fin (n ^ (t + 1))) := by
  simpa using Nat.pow_le_pow_right (NeZero.pos n) t.le_succ

/-! ## One turn backwards -/

/-- A speaker's message is a uniform frame, and the speaker's vector has nothing in the block. -/
theorem speaking_succ [NeZero n] (pos : 0 < r) (y : Vec n (t + 1)) :
    speaking r y = (frame _ _).bind fun U => prepend U 0 (listening r (Uᵀ *ᵥ y)) := by
  have empty (U : Basis n t) (x' : Vec n t) : lift U 0 x' = .pure (U *ᵥ x') := by
    simp only [lift, outside, mulVec_zero, sub_zero, l2Norm_zero, zero_smul, add_zero]
    flatten
  let later (x : Vec n (t + 1)) (U : Basis n t) := (turns (Uᵀ *ᵥ y) (Uᵀ *ᵥ x)).map fun Us => (Bases.cons U Us, x)
  calc speaking r y = (shell _ r).bind fun x => (announce _ x).bind fun U => later x U := by
        simp only [speaking, turns, later]
        flatten
    _ = (frame _ _).bind fun U => (shell _ r).bind fun x' => later (U *ᵥ x') U :=
        shell_bind_announce (card_le_card_succ n t) pos later (by fun_prop)
    _ = _ := by
        refine Random.bind_congr_ae ((ae_frame (card_le_card_succ n t)).mono fun U hU => ?_)
        simp only [later, prepend, listening, empty, transpose_orthonormal_mulVec hU]
        flatten

/-- A listener's vector has no influence on the message. -/
theorem listening_succ (r : ℝ) (y : Vec n (t + 1)) :
    listening r y = (announce _ y).bind fun U => hearing U r (Uᵀ *ᵥ y) := by
  simp only [listening, turns, hearing]
  flatten
  rw [Random.bind_comm _ _]

/-- Given its length, the listener's projection has a uniform direction, and so has the part in the block. -/
theorem hearing_eq (hU : Uᵀ * U = 1) (r : ℝ) (y : Vec n t) :
    hearing U r y = (shell _ r).bind fun x => prepend U x (speaking (l2Norm (Uᵀ *ᵥ x)) y) := by
  -- The later turns see only the projection `x'`, so they can come before the part in the block.
  have swap (x : Vec n (t + 1)) (x' : Vec n t) :
      ((lift U x x').bind fun z => (turns (Uᵀ *ᵥ z) y).map fun Us => (Bases.cons U Us, z))
        = (turns x' y).bind fun Us => (lift U x x').map fun z => (Bases.cons U Us, z) := by
    flatten
    rw [(turns x' y).bind_comm _]
    exact Random.bind_congr_ae ((ae_lift hU x x').mono fun z ⟨inside, _⟩ => by rw [inside])
  calc hearing U r y = (shell _ r).bind fun x => (shell _ (l2Norm (Uᵀ *ᵥ x))).bind fun x' =>
        (lift U x x').bind fun z => (turns (Uᵀ *ᵥ z) y).map fun Us => (Bases.cons U Us, z) := by
        conv_lhs => rw [hearing, ← bind_lift_of_spherical (spherical_shell r) hU]
        flatten
    _ = _ := by
        simp only [swap, prepend, speaking]
        flatten

/-! ## No projection vanishes -/

/-- The party's own vector survives the other's turn. -/
theorem ae_shell_projection_pos [NeZero n] (hU : Uᵀ * U = 1) (pos : 0 < r) :
    ∀ᵐ x ∂(shell _ r).toMeasure, 0 < l2Norm (Uᵀ *ᵥ x) := by
  have column : U *ᵥ Pi.single 0 1 ≠ 0 := ne_zero_of_unit (by rw [l2Norm_isometry_mulVec hU]; simp)
  rw [shell, Random.ae_map]
  filter_upwards [ae_sphere_dotProduct_ne_zero column] with x meets
  rw [dotProduct_comm, ← adjoint_dotProduct] at meets
  rw [mulVec_smul, l2Norm_pos]
  exact smul_ne_zero pos.ne' fun zero => meets (by rw [zero, zero_dotProduct])

/-- The other's vector survives the party's turn. -/
theorem ae_frame_projection_ne_zero [NeZero n] {y : Vec n (t + 1)} (nonzero : y ≠ 0) :
    ∀ᵐ U : Basis n t ∂(frame _ _).toMeasure, Uᵀ * U = 1 ∧ Uᵀ *ᵥ y ≠ 0 := by
  have meets := ae_sphere_dotProduct_ne_zero nonzero
  simp only [ne_eq] at meets
  rw [← frame_map_mulVec (card_le_card_succ n t) (o := Pi.single 0 1) (by simp), Random.ae_map] at meets
  filter_upwards [ae_frame (card_le_card_succ n t), meets] with U hU meets
  exact ⟨hU, fun zero => meets (by rw [← adjoint_dotProduct, zero, zero_dotProduct])⟩

/-- The other's vector survives the other's own turn. -/
theorem ae_announce_projection_ne_zero [NeZero n] {y : Vec n (t + 1)} (nonzero : y ≠ 0) :
    ∀ᵐ U : Basis n t ∂(announce _ y).toMeasure, Uᵀ * U = 1 ∧ Uᵀ *ᵥ y ≠ 0 :=
  (ae_announce (card_le_card_succ n t) nonzero).mono fun U ⟨hU, contains⟩ =>
    ⟨hU, fun zero => nonzero (by rw [← contains, zero, mulVec_zero])⟩

/-! ## The directions in the blocks stay secret -/

/-- Redrawing the vector leaves the joint law unchanged. In other words: given the messages, the last number and the
block norms, the directions in the blocks are independent and uniform. -/
def Redrawable (μ : Random (Bases n t × Vec n t)) : Prop :=
  (μ.bind fun p => (redraw p.1 p.2).map fun x => (p.1, x)) = μ

/-- A mixture of such laws is one too. -/
theorem Redrawable.bind {ν : Random Ω} {μ : Ω → Random (Bases n t × Vec n t)}
    (each : ∀ᵐ ω ∂ν.toMeasure, Redrawable (μ ω)) (hμ : Measurable μ := by fun_prop) : Redrawable (ν.bind μ) := by
  rw [Redrawable, Random.bind_bind]
  exact Random.bind_congr_ae each

/-- The part in the first block is fresh already. So to redraw a lift is to lift the redrawn shorter vector. -/
theorem lift_bind_redraw (hU : Uᵀ * U = 1) (x : Vec n (t + 1)) (Us : Bases n t) (x' : Vec n t) :
    ((lift U x x').bind fun z => redraw (.cons U Us) z) = (redraw Us x').bind fun x'' => lift U x x'' := by
  rw [← Random.bind_const (lift U x x') ((redraw Us x').bind _)]
  refine Random.bind_congr_ae ((ae_lift hU x x').mono fun z ⟨inside, rest⟩ => ?_)
  simp only [redraw, Bases.head_cons, Bases.tail_cons, lift, inside, rest]

/-- So the property survives a step back. -/
theorem Redrawable.prepend {later : Random (Bases n t × Vec n t)} (h : Redrawable later) (hU : Uᵀ * U = 1)
    (x : Vec n (t + 1)) : Redrawable (prepend U x later) := by
  rw [Redrawable]
  calc _ = later.bind fun p =>
        ((lift U x p.2).bind fun z => redraw (.cons U p.1) z).map fun z => (Bases.cons U p.1, z) := by
        rw [Pca.prepend]
        flatten
    _ = Pca.prepend U x (later.bind fun p => (redraw p.1 p.2).map fun x' => (p.1, x')) := by
        simp only [lift_bind_redraw hU, Pca.prepend]
        flatten
    _ = Pca.prepend U x later := congrArg _ h

/-- The listener's step of the induction. -/
theorem redrawable_hearing [NeZero n] {y : Vec n t} (later : ∀ r, 0 < r → Redrawable (speaking r y)) (hU : Uᵀ * U = 1)
    (pos : 0 < r) : Redrawable (hearing U r y) := by
  rw [hearing_eq hU]
  exact .bind ((ae_shell_projection_pos hU pos).mono fun x pos => (later _ pos).prepend hU x)

/-- **Lemma 14.8(a) and (b),** for either role. -/
theorem redrawable [NeZero n] {y : Vec n t} (nonzero : y ≠ 0) (pos : 0 < r) :
    Redrawable (speaking r y) ∧ Redrawable (listening r y) := by
  induction t generalizing r with
  | zero =>
    have nothing (μ : Random (Bases n 0 × Vec n 0)) : Redrawable μ := by
      simp only [Redrawable, redraw]
      flatten
      exact μ.bind_pure
    exact ⟨nothing _, nothing _⟩
  | succ t ih =>
    rw [speaking_succ pos, listening_succ]
    refine ⟨.bind ?speaker, .bind ?listener⟩
    case speaker =>
      filter_upwards [ae_frame_projection_ne_zero nonzero] with U ⟨hU, survives⟩
      exact (ih survives pos).2.prepend hU 0
    case listener =>
      filter_upwards [ae_announce_projection_ne_zero nonzero] with U ⟨hU, survives⟩
      exact redrawable_hearing (fun _ pos => (ih survives pos).1) hU pos

end PlantedClique.Pca
