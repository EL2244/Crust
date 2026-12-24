import EKEX.Size.Typical
import EKEX.Run.Model

/-! # Almost every batch has a short encoding -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule Finset
variable (P : Parameters)

/-- The samples are syndromes for a code of the right dimension. -/
def ShortSamples (y : Fin P.samples → Sample (P.n P.last)) : Prop :=
  ∃ s : Finset (Final (P.n P.last)), #s ≤ P.schedule.hullDim P.last + 2 ∧ ∀ i ∉ s, ∀ k, (y k).1 i = 0

structure TypicalView (v : P.View) : Prop where
  past : P.schedule.TypicalPast P.last v.1
  offer : P.schedule.HasBody P.last v.2.1.1 v.2.1.2.code
  cosets : v.2.2.1.code.dim = P.schedule.hullDim P.last + 2
  samples : P.ShortSamples v.2.2.2.1

def TypicalHalf (v : Fin P.V → P.View) : Prop :=
  (P.schedule.Interpolated P.degree P.last (fun i => (v i).1) ∧ ∀ k, OnPolynomial (P.degree P.last) fun i => (v i).2.1.1 k) ∧
    ∀ i, P.TypicalView (v i)

theorem isometric (bob : Secrets P.last) : P.schedule.Isometric bob.bobScript := fun r => by
  obtain ⟨s, turn⟩ : ∃ s, bob.bobScript.turn r = (sign s : F) • 1 :=
    ⟨¬bob.Leads (P.last - r), by by_cases h : bob.Leads (P.last - r) <;> simp [Secrets.bobScript, h]⟩
  have : P.schedule.wideTurn r (bob.bobScript.turn r) = signed (1, signsAfter _ (signsAfter _ (Sum.elim (fun _ => s) fun _ => false))) := by
    refine LinearMap.ext fun z => funext ?_
    rintro (_ | _ | _ | _) <;> simp [turn, wideTurn, signsAfter]
  rw [this]
  exact codeLaw_signed ..

variable {P} (valid : P.Valid) (middles : ∀ r < P.last, (P.schedule.middle r).Sized 0)
  (room : 0 < P.degree 0 ∧ P.V / 2 + P.imbalance < P.degree 1)
include valid

theorem Valid.dim_finalCode {b w w' C X} (charted : P.schedule.Charted (p := 37) P.last C) (mem : X ∈ (finalCode b w w' C).support) :
    X.dim = P.schedule.hullDim P.last + 2 := by
  simp only [finalCode, extended, Law.map_bind, Law.mem_support_bind, mem_support_law] at mem
  obtain ⟨f, -, π, rfl⟩ := mem
  have pushed {I J : Type} [Fintype I] [Fintype J] {L : (I → F) →ₗ[F] J → F} (inj : Function.Injective L) (C : Code 37 I) :
      (push L C).dim + Fintype.card I = C.dim + Fintype.card J := by
    have same : C.dual.dim = LinearCode.dim (Submodule.map L C.dual) := (Submodule.equivMapOfInjective L inj C.dual).finrank_eq
    have := LinearCode.dim_add_dim_dual (Submodule.map L C.dual)
    have := C.dim_add_dim_dual
    unfold push; omega
  have first : (lengthen C.dual f).dim + _ = _ := pushed (L := extend f) (fun _ _ h => congrArg (· ∘ Sum.inr) h) C.dual
  have second : ((lengthen C.dual f).restrict (arrangement b)).dim = (lengthen C.dual f).dim :=
    (LinearEquiv.funCongrLeft F F (arrangement b)).finrank_map_eq _
  generalize after (Fin 6) (carrying π w w') = g
  have third := pushed (L := signed g) (fun y z h => g.1.surjective.injective_comp_right (funext fun i =>
    (sign_twice (g.2 i) _).symm.trans ((congrArg _ (congrFun h i)).trans (sign_twice (g.2 i) _)))) ((lengthen C.dual f).restrict (arrangement b))
  have dim := (valid.schedule.2.1 _ le_rfl).dim_eq charted
  have duals := C.dim_add_dim_dual
  have := valid.high
  simp only [hullDim, Schedule.length, Fintype.card_sum, Fintype.card_fin] at first third dim duals ⊢
  omega

include middles room

theorem Valid.pr_atypicalHalf : (P.halfBatch.pr fun runs => ¬P.TypicalHalf fun i => (runs i).1) ≤ 1 / 2 ^ 90 := by
  classical
  rw [P.halfBatch_eq valid.rounds valid.exists_balanced]
  refine Law.ex_le_const_support (uniformOn _) fun a balanced => Law.ex_le_const_support (Law.pi _) fun x real => ?_
  choose A bob c e using fun i => of_planLaw (Law.mem_support_pi.1 real i)
  obtain rfl := funext e
  let σ (i) := P.realScripts (a i, A i) (bob i)
  have hV : P.V ≤ 37 * 37 := valid.few.trans (by omega)
  have few (r) : #{i | (σ i).1.relays (r + 1)} < P.degree (r + 1) := by
    have near := abs_le.1 ((mem_support_uniformOn valid.exists_balanced).1 balanced)
    have total := card_filter_add_card_filter_not (s := univ) fun i => a i = true
    rw [card_univ, Fintype.card_fin] at total
    rw [valid.same]
    rcases Nat.mod_two_eq_zero_or_one (P.last - (r + 1)) with h | h
    · rw [filter_congr (p := fun i => (σ i).1.relays (r + 1)) (q := fun i => a i = true) fun i _ =>
        (P.relays_iff (a i, A i) (r + 1)).trans (by cases a i <;> simp [h])]
      omega
    · rw [filter_congr (p := fun i => (σ i).1.relays (r + 1)) (q := fun i => ¬a i = true) fun i _ =>
        (P.relays_iff (a i, A i) (r + 1)).trans (by cases a i <;> simp [h])]
      omega
  let Bad (s : P.schedule.Stage P.last 37) := ¬P.schedule.TypicalPast P.last s.1.1 ∨ ¬P.schedule.HasBody P.last s.1.2 s.2.1
  have each (i) : ((P.schedule.assemble P.degree P.last fun i => .inl (σ i)).pr fun s => Bad (s i)) ≤ 2 ^ 17 * slip := by
    rw [assemble_isolate (i := i) hV _ _ rfl fun r _ => ?_]
    · simp only [Law.pr_bind, Law.pr_map, Function.update_self]
      refine le_trans (Law.ex_congr _ fun s => Law.ex_const ..).le ((Law.pr_or_le ..).trans ?_)
      have rounds : (P.last : ℝ) ≤ 127 := by exact_mod_cast valid.schedule.1
      linarith [valid.schedule.pr_atypicalPast (σ := σ i) (r := P.last) (P.isometric _) middles le_rfl, slip_pos,
        valid.schedule.pr_bodiless (σ := σ i) (r := P.last) (P.isometric _) le_rfl, mul_le_mul_of_nonneg_right rounds slip_pos.le]
    · rcases r with _ | r
      exacts [⟨∅, room.1, fun j _ _ => ⟨_, rfl, .inl rfl⟩⟩, ⟨_, few r, fun j _ h => ⟨_, rfl, .inr (by simpa using h)⟩⟩]
  have runs : (P.V : ℝ) ≤ 304 := by exact_mod_cast valid.few
  refine le_trans ?_ ((Law.pr_exists_le_card_mul_const _ each).trans (by rw [Fintype.card_fin, slip]; linarith))
  rw [Law.pr_eq (P.schedule.assemble ..)]
  refine Law.ex_mono_support (P.schedule.assemble ..) fun s mem => ?_
  split_ifs with bad
  · exact Law.pr_le_one (Law.pi _) fun v => ¬P.TypicalHalf v
  simp only [Bad, not_exists, not_or, not_not] at bad
  refine ((Law.pr_eq_zero_iff (μ := Law.pi _) (E := fun v => ¬P.TypicalHalf v)).2 fun v hv => not_not.2 ?_).le
  choose X drawn e using fun i => Law.mem_support_map.1 (Law.mem_support_pi.1 hv i)
  obtain rfl := funext e
  refine ⟨interpolated_assemble hV σ (fun r => (few r).le) _ s mem, fun i => ?_⟩
  have dim := valid.dim_finalCode ⟨_, (bad i).2⟩ (drawn i)
  exact ⟨(bad i).1, (bad i).2, dim, _, ((card_pivots (X i)).trans dim).le, fun j hj k =>
    (congrArg (· ⬝ᵥ _) ((isEchelon_echelon (X i)).row_eq_zero (i := j) (by simpa using hj))).trans (zero_dotProduct _)⟩

theorem Valid.pr_atypicalBatch (swap : Bool) :
    ((P.protocol swap).batch.pr fun B => ∃ g, ¬P.TypicalHalf fun i => B.messages (P.run g i)) ≤ 1 / 2 ^ 80 := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ 90) fun g => ?_).trans (by norm_num)
  simp only [Law.pr_map, modNat_run, divNat_run]
  exact (Law.pr_pi_apply (fun _ => P.halfBatch) g fun runs => ¬P.TypicalHalf fun i => (runs i).1).trans_le (valid.pr_atypicalHalf middles room)

end EKEX.Parameters
