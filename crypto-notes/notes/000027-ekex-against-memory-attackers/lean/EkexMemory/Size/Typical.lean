import EkexMemory.Size.Rounds
import EkexMemory.Run.Model
import EkexMemory.Run.Turns

/-! # Almost every batch has a short encoding

The encoding needs the codes of the rounds to be in general position, and those of the final phase to have the expected dimensions. The first
holds almost always, as in eKEX, because every code of a run is almost uniform. The second follows from the first. -/

noncomputable section
namespace EkexMemory.Parameters
open Matrix Finset EKEX EKEX.Run EKEX.Schedule
variable (P : Parameters)

/-- The samples are syndromes for a code of the right dimension. -/
def ShortSamples (y : Fin P.samples → Sample (P.n P.last)) : Prop :=
  ∃ s : Finset (Twelve (P.n P.last)), #s ≤ P.schedule.hullDim P.last + 4 ∧ ∀ i ∉ s, ∀ k, (y k).2.1 i = 0

/-- The messages of one run have the form that the encoding expects. -/
structure TypicalView (v : P.View) : Prop where
  past : P.schedule.TypicalPast P.last v.1
  offer : P.schedule.HasBody P.last v.2.1.1 v.2.1.2.code
  answer : v.2.2.1.code.dim = P.schedule.codeDim P.last
  cosets : v.2.2.2.1.code.dim = P.schedule.hullDim P.last + 4
  samples : P.ShortSamples v.2.2.2.2.1

/-- All runs do, and in each round Alice's bodies lie on her polynomials. -/
def TypicalBatch (v : Fin P.runs → P.View) : Prop :=
  (P.schedule.Interpolated P.degree P.last (fun i => (v i).1) ∧ ∀ k, OnPolynomial (P.degree P.last) fun i => (v i).2.1.1 k) ∧
    ∀ i, P.TypicalView (v i)

/-- Bob's negations are signed permutations, so they keep a code uniform. -/
theorem isometric (bob : BobSecrets P.last) : P.schedule.Isometric bob.script := fun r => by
  obtain ⟨s, turn⟩ : ∃ s, bob.script.turn r = reflections s := ⟨_, rfl⟩
  rw [turn, wideTurn_reflections]
  exact codeLaw_signed ..

theorem framed_batch {B} (mem : B ∈ P.protocol.batch.support) (i : Fin P.runs) : FramedPast P.schedule P.last (B.messages i).1 := by
  iterate 3 replace ⟨_, _, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨s, rounds, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 mem
  exact framedPast_rounds _ _ _ _ _ s rounds i

theorem dim_pushed {I J : Type} [Fintype I] [Fintype J] {L : (I → 𝔽) →ₗ[𝔽] J → 𝔽} (injective : Function.Injective L) (C : Code 53 I) :
    (push L C).dim + Fintype.card I = C.dim + Fintype.card J := by
  have same : C.dual.dim = LinearCode.dim (Submodule.map L C.dual) := (Submodule.equivMapOfInjective L injective C.dual).finrank_eq
  have := LinearCode.dim_add_dim_dual (Submodule.map L C.dual)
  have := C.dim_add_dim_dual
  unfold push; omega

theorem masks_injective {I : Type} (g : Signed I) : Function.Injective (signed (p := 53) g) := fun y z same =>
  g.1.surjective.injective_comp_right (funext fun i =>
    (sign_twice (g.2 i) _).symm.trans ((congrArg _ (congrFun same i)).trans (sign_twice (g.2 i) _)))

theorem dim_answer {n : ℕ} {s C w} {A : Answer n} (mem : A ∈ (answerLaw (reflections s) C w).support) : A.1.dim = C.dim := by
  obtain ⟨w', -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨π, rfl⟩ := mem_support_law.1 mem
  refine Nat.add_right_cancel ((dim_pushed (fun y z same => ?_) _).trans (dim_pushed (masks_injective _) C))
  have value : reflections s *ᵥ (y ∘ Sum.inl) = reflections s *ᵥ (z ∘ Sum.inl) := congrArg (· ∘ Sum.inl) same
  rw [reflections_eq_signed, reflections_eq_signed] at value
  exact funext (Sum.rec (congrFun (masks_injective _ value)) fun k => congrFun same (.inr k))

theorem dim_finalCode {n : ℕ} {a w X} {A : Answer n} (mem : X ∈ (finalCode a w A).support) : X.dim + A.1.dim = 12 + n := by
  simp only [finalCode, extended, Law.map_bind, Law.mem_support_bind, mem_support_law] at mem
  obtain ⟨f, -, π, rfl⟩ := mem
  have first : (lengthen A.1.dual f).dim + _ = _ := dim_pushed (L := extend f) (fun _ _ h => congrArg (· ∘ Sum.inr) h) A.1.dual
  have second : ((lengthen A.1.dual f).restrict (arrangement a)).dim = (lengthen A.1.dual f).dim :=
    (LinearEquiv.funCongrLeft 𝔽 𝔽 (arrangement a)).finrank_map_eq _
  generalize after (Fin 12) (carrying π A.2 w) = g
  have third := dim_pushed (masks_injective g) ((lengthen A.1.dual f).restrict (arrangement a))
  have duals := A.1.dim_add_dim_dual
  simp only [Fintype.card_sum, Fintype.card_fin] at first third duals
  omega

variable {P}

/-- The codes of the final phase always have the right dimensions. -/
theorem Valid.dims_final (valid : P.Valid) {C s w a w' X} {A : Answer (P.n P.last)} (charted : P.schedule.Charted (p := 53) P.last C)
    (answered : A ∈ (answerLaw (reflections s) C w).support) (final : X ∈ (finalCode a w' A).support) :
    A.1.dim = P.schedule.codeDim P.last ∧ X.dim = P.schedule.hullDim P.last + 4 := by
  have offer := (valid.schedule.2.1 _ le_rfl).dim_eq charted
  have answer := dim_answer answered
  have cosets := dim_finalCode final
  have short := A.1.dim_le_card
  have := valid.high
  simp only [hullDim, codeDim, Schedule.length, Fintype.card_sum, Fintype.card_fin] at offer answer cosets short ⊢
  omega

theorem typical_viewOf {t : P.Answered} {X v w talk keep} {noise y : Fin P.samples → _} (past : P.schedule.TypicalPast P.last t.1.1.1)
    (body : P.schedule.HasBody P.last t.1.1.2 t.1.2.1) (dims : t.2.1.dim = P.schedule.codeDim P.last ∧ LinearCode.dim X = P.schedule.hullDim P.last + 4) :
    P.TypicalView (viewOf t X v w (fun i => opened X w (noise i) (y i)) talk keep) := by
  refine ⟨past, body, dims.1, dims.2, _, ((card_pivots X).trans dims.2).le, fun j nonpivot k => ?_⟩
  simp only [viewOf, sampleOf, opened]
  rw [mulVec, (isEchelon_echelon X).row_eq_zero (i := j) (by simpa using nonpivot)]
  exact zero_dotProduct _

/-- The final phase never spoils a typical run. -/
theorem Valid.typical_finish (valid : P.Valid) {story c} {s : P.schedule.Stage P.last 53} (past : P.schedule.TypicalPast P.last s.1.1)
    (body : P.schedule.HasBody P.last s.1.2 s.2.1) {v} (mem : v ∈ ((P.realPlan story c).finish s).support) : P.TypicalView v := by
  rw [Plan.finish, Law.mem_support_map, ite_eq_right (c := (P.realPlan story c).ideal) Bool.false_ne_true, realCodes] at mem
  obtain ⟨t, mem, shown⟩ := mem
  obtain ⟨A, answered, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨X, final, codes⟩ := Law.mem_support_map.1 mem
  rw [← shown, ← codes]
  exact typical_viewOf past body (valid.dims_final ⟨_, body⟩ answered final)

/-- **Almost every batch is typical,** since each of its runs is, taken alone. -/
theorem Valid.pr_atypical (valid : P.Valid) (middles : ∀ r < P.last, (P.schedule.middle r).Sized 0) (possible : ∃ a, P.AlmostBalanced a)
    (room : 0 < P.degree 0 ∧ P.runs / 2 + P.imbalance < P.degree 1) : (P.protocol.batch.pr fun B => ¬P.TypicalBatch B.messages) ≤ 1 / 2 ^ 80 := by
  classical
  refine (congrArg (Law.pr · fun y => ¬P.TypicalBatch y.1) valid.batch_eq).trans_le ?_
  refine Law.ex_le_const_support (uniformOn _) fun a balanced => Law.ex_le_const_support (Law.pi _) fun x real => ?_
  have balanced := (mem_support_uniformOn (possible.imp fun a => (valid.balanced_iff a).2)).1 balanced
  choose story c bit e using fun i => of_planLaw (Law.mem_support_pi.1 real i)
  obtain rfl := funext e
  let σ (i) := P.realScripts (story i)
  have hV : P.runs ≤ 53 * 53 := valid.few.trans (by omega)
  have few (r) : #{i | (σ i).1.relays (r + 1)} < P.degree (r + 1) := by
    rw [valid.same]
    refine ((card_le_card fun i mem => ?_).trans (balanced false (!(P.last - (r + 1)).bodd))).trans_lt room.2
    exact mem_filter.2 ⟨mem_univ i, rfl, bit i ▸ Bool.eq_not_of_ne (Ne.symm (((story i).relays_iff _).1 (mem_filter.1 mem).2))⟩
  let Bad (s : P.schedule.Stage P.last 53) := ¬P.schedule.TypicalPast P.last s.1.1 ∨ ¬P.schedule.HasBody P.last s.1.2 s.2.1
  have each (i) : ((P.schedule.assemble P.degree P.last fun i => .inl (σ i)).pr fun s => Bad (s i)) ≤ 2 ^ 17 * slip := by
    rw [assemble_isolate (i := i) hV _ _ rfl fun r _ => ?_]
    · simp only [Law.pr_bind, Law.pr_map, Function.update_self]
      refine le_trans (Law.ex_congr _ fun s => Law.ex_const ..).le ((Law.pr_or_le ..).trans ?_)
      have rounds : (P.last : ℝ) ≤ 127 := by exact_mod_cast valid.schedule.1
      linarith [valid.schedule.pr_atypicalPast (σ := σ i) (r := P.last) (P.isometric _) middles le_rfl, slip_pos,
        valid.schedule.pr_bodiless (σ := σ i) (r := P.last) (P.isometric _) le_rfl, mul_le_mul_of_nonneg_right rounds slip_pos.le]
    · rcases r with _ | r
      exacts [⟨∅, room.1, fun j _ _ => ⟨_, rfl, .inl rfl⟩⟩, ⟨_, few r, fun j _ h => ⟨_, rfl, .inr (by simpa using h)⟩⟩]
  have runs : (P.runs : ℝ) ≤ 400 := by exact_mod_cast valid.few
  refine le_trans ?_ ((Law.pr_exists_le_card_mul_const _ each).trans (by rw [Fintype.card_fin, slip]; linarith))
  rw [Law.pr_eq (P.schedule.assemble ..)]
  refine Law.ex_mono_support (P.schedule.assemble ..) fun s mem => ?_
  split_ifs with bad
  · exact Law.pr_le_one (Law.pi _) fun v => ¬P.TypicalBatch v
  simp only [Bad, not_exists, not_or, not_not] at bad
  refine ((Law.pr_eq_zero_iff (μ := Law.pi _) (E := fun v => ¬P.TypicalBatch v)).2 fun v hv => not_not.2 ?_).le
  have finished (i) : v i ∈ ((P.realPlan (story i) (c i)).finish (s i)).support := Law.mem_support_pi.1 hv i
  have polynomials := interpolated_assemble hV σ (fun r => (few r).le) _ s mem
  simp only [← Plan.sent_of_finish _ (finished _)] at polynomials
  exact ⟨polynomials, fun i => valid.typical_finish (bad i).1 (bad i).2 (finished i)⟩

end EkexMemory.Parameters
