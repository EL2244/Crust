import BackdooredHashes.Simulator

/-!
# The ideal world, step by step

At any moment of the ideal experiment, the simulator has a state `σ`, and the distinguisher has read a set `S` of the
free positions. The random oracle is known on `S` and on the fixed positions, where it agrees with a table `z`, and it
is still uniform elsewhere. We define the probability of acceptance from such a moment on, and compute it one step at a
time.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Function

theorem BitSimulator.accepts_mem {I τ : Type} (S : BitSimulator I τ) (z : I → Bit) (d : BitTest I) (σ : τ) :
    0 ≤ S.accepts z d σ ∧ S.accepts z d σ ≤ 1 := by
  induction d generalizing σ with
  | ret b => cases b <;> simp [BitSimulator.accepts]
  | ask query k ih =>
    obtain j | f := query
    · exact ih _ σ
    · exact ⟨Law.ex_nonneg _ _ fun _ => (ih _ _).1, Law.ex_le_const _ fun _ => (ih _ _).2⟩

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Lazy sampling -/

/-- The table `z`, with its bits in `R` drawn afresh. -/
def resample (R : Finset I) (z : I → Bit) : Law (I → Bit) := Law.pi fun i => if i ∈ R then unif Bit else Law.pure (z i)

theorem ex_resample_known {R : Finset I} {j : I} (h : j ∉ R) (z : I → Bit) (φ : Bit → (I → Bit) → ℝ) :
    ((resample R z).ex fun z' => φ (z' j) z') = (resample R z).ex (φ (z j)) :=
  Law.ex_congr_support _ fun z' hz' => by rw [show z' j = z j by simpa [h] using Law.mem_support_pi.1 hz' j]

theorem ex_resample_fresh {R : Finset I} {j : I} (h : j ∈ R) (z : I → Bit) (φ : Bit → (I → Bit) → ℝ) :
    ((resample R z).ex fun z' => φ (z' j) z') =
        (unif Bit).ex fun b => (resample (R.erase j) (update z j b)).ex (φ b) := by
  have before : resample R z = (resample R z).bind fun z' => (unif Bit).map (update z' j) := by
    rw [resample, ← Law.pi_update]
    exact congrArg _ (funext fun i => by by_cases e : i = j <;> simp [e, h])
  have after (b) : resample (R.erase j) (update z j b) =
      (resample R z).bind fun z' => (Law.pure b).map (update z' j) := by
    rw [resample, resample, ← Law.pi_update]
    exact congrArg _ (funext fun i => by by_cases e : i = j <;> simp [e])
  conv_lhs => rw [before]
  simp only [after, Law.ex_bind, Law.ex_map, Law.ex_pure, update_self]
  exact Law.ex_comm _ _ _

/-! ## The probability of acceptance -/

variable (P : Parameters) (d : BitTest I) (σ : State I) (S : Finset I) (z : I → Bit)

/-- The probability of acceptance in the ideal world, if the simulator finishes its chain reaction from the state `σ`,
and the distinguisher then goes on as `d`. -/
def ideal : ℝ := (resample (σ.U \ S) z).ex fun z => (settle P σ).ex fun A => (simulator P).accepts z d (A.run z)

theorem ideal_nonneg : 0 ≤ ideal P d σ S z :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (BitSimulator.accepts_mem ..).1

theorem ideal_le_one : ideal P d σ S z ≤ 1 :=
  Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (BitSimulator.accepts_mem ..).2

theorem next_initial : (initial P : State I).next P = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun j h => ?_
  have high := (State.of_next_eq_some h).2.2
  simp only [initial, extrinsic_unif, max_self] at high
  linarith [P.θ_pos]

theorem ideal_initial :
    ideal P d (initial P) ∅ z = (unif (I → Bit)).ex fun z => (simulator P).accepts z d (initial P) := by
  rw [ideal, settle_of_none (next_initial P), unif_fun]
  simp [resample, initial]

variable {P σ S} {j : I} (k : Bit → BitTest I)

/-! ### Within a round -/

theorem ex_settle (h : σ.next P = some j) (φ : State I → ℝ) : ((settle P σ).ex fun A => φ (A.run z)) =
    (σ.choice P j (z j)).ex fun s => (settle P (σ.fix j s)).ex fun A => φ (A.run z) := by
  rw [settle_of_some h]
  exact Law.ex_pi_apply (fun b => (σ.choice P j b).bind fun s => settle P (σ.fix j s)) (z j) fun A => φ (A.run z)

/-- At a position that has not been read, the simulator finds a uniform bit. -/
theorem ideal_fix_unread (h : σ.next P = some j) (unread : j ∉ S) : ideal P d σ S z =
    (unif Bit).ex fun b => (σ.choice P j b).ex fun s => ideal P d (σ.fix j s) S (update z j b) := by
  simp only [ideal, ex_settle _ h]
  rw [ex_resample_fresh (Finset.mem_sdiff.2 ⟨State.mem_of_next h, unread⟩) z fun b z =>
    (σ.choice P j b).ex fun s => (settle P (σ.fix j s)).ex fun A => (simulator P).accepts z d (A.run z),
    ← Finset.erase_sdiff_comm]
  exact Law.ex_congr _ fun b => Law.ex_comm _ _ _

/-- At a position that has been read, it finds what the distinguisher found. -/
theorem ideal_fix_read (h : σ.next P = some j) (read : j ∈ S) :
    ideal P d σ S z = (σ.choice P j (z j)).ex fun s => ideal P d (σ.fix j s) (S.erase j) z := by
  have same : σ.U \ S = σ.U.erase j \ S.erase j := by grind
  simp only [ideal, ex_settle _ h]
  rw [ex_resample_known (j := j) (by simp [read]) z fun b z =>
    (σ.choice P j b).ex fun s => (settle P (σ.fix j s)).ex fun A => (simulator P).accepts z d (A.run z), same]
  exact Law.ex_comm _ _ _

/-! ### Between rounds -/

theorem ideal_of_none (h : σ.next P = none) :
    ideal P d σ S z = (resample (σ.U \ S) z).ex fun z => (simulator P).accepts z d σ := by
  rw [ideal, settle_of_none h]; rfl

theorem ideal_ret (h : σ.next P = none) (b : Bool) : ideal P (.ret b) σ S z = if b then 1 else 0 :=
  (ideal_of_none _ z h).trans (Law.ex_const _ _)

theorem ideal_read_known (h : σ.next P = none) (known : j ∉ σ.U \ S) :
    ideal P (.ask (.inl j) k) σ S z = ideal P (k (z j)) σ S z := by
  simp only [ideal_of_none _ _ h]
  exact ex_resample_known known z fun b z => (simulator P).accepts z (k b) σ

theorem ideal_read_fresh (h : σ.next P = none) (fresh : j ∈ σ.U \ S) :
    ideal P (.ask (.inl j) k) σ S z = (unif Bit).ex fun b => ideal P (k b) σ (insert j S) (update z j b) := by
  simp only [ideal_of_none _ _ h, Finset.sdiff_insert]
  exact ex_resample_fresh fresh z fun b z => (simulator P).accepts z (k b) σ

theorem ideal_question (h : σ.next P = none) (f : Question I) :
    ideal P (.ask (.inr f) k) σ S z = (σ.answer f).ex fun a => ideal P (k a.1) a.2 S z := by
  have round (z) : (simulator P).accepts z (.ask (.inr f) k) σ =
      (σ.answer f).ex fun a => (settle P a.2).ex fun A => (simulator P).accepts z (k a.1) (A.run z) := by
    simp [BitSimulator.accepts, simulator]
  simp only [ideal_of_none _ _ h, round]
  rw [Law.ex_comm]
  cases f <;> rfl

end BackdooredHashes
