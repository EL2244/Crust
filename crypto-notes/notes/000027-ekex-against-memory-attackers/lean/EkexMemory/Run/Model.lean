import EkexMemory.Run.Verdicts

/-! # The runs of the variant, as the direct product theorem sees them -/

noncomputable section
namespace EkexMemory
open EKEX EKEX.Run Finset Function

/-- To draw a story is to draw both parties' secrets. -/
theorem stories_secrets (last : ℕ) (a : Bool) :
    ((stories last a).map fun s => (s.alice, s.bob)) = (AliceSecrets.draw last a).prod (unif (BobSecrets last)) := by
  let e : (Fin 8 → Bool) × (Fin 8 → Fin (last + 2) → 𝔽) ≃ BobSecrets last := (Equiv.arrowProdEquivProdArrow ..).symm
  refine Law.ext' fun φ => (Law.ex_congr (unif _) fun b => ex_unif_pair _).trans ((Law.ex_comm ..).trans ?_)
  refine Law.ex_congr (unif _) fun c => ?_
  exact (ex_unif_pair fun x => φ (⟨a, c.1, c.2.1, c.2.2⟩, e x)).symm.trans (ex_unif_equiv e fun s => φ (⟨a, c.1, c.2.1, c.2.2⟩, s))

namespace Parameters
variable (P : Parameters)

/-- The parameters are in the range of the proof. -/
structure Valid : Prop where
  schedule : P.schedule.Valid
  rounds : 0 < P.last
  low : P.excess 0 < 0
  high : 4 ≤ P.excess P.last
  samples : P.samples ≤ 2 ^ 16
  short : P.n P.last ≤ 6000
  even : P.runs % 2 = 0
  few : P.runs ≤ 400
  same : ∀ r, P.degree (r + 1) = P.degree 1
  agrees : 1 / 2 ≤ P.strategy.agrees
  quiet : 1 / 2 ≤ P.quiet

/-- There is one half-batch. -/
def layout : Layout P.runs where
  half _ := false
  size := P.runs
  card_half _ := by simp
  most := P.runs / 2 + P.imbalance
  firstDegree := P.degree 0
  degree := P.degree 1

/-- An ideal run shows the tale of an independent bit. -/
def idealLaw : Law P.Plan := (unif Bool).bind fun a => (tales P.strategy P.last a).bind fun t => P.quietLaw.bind (P.idealPlan t)

variable {P}

/-- The plan has Alice relay only in rounds in which she would with the bit `a`. -/
def Plan.Fits (x : P.Plan) (a : Bool) : Prop := ∀ r, x.scripts.1.relays r → Relays P.last a r

theorem of_stories {a s} (h : s ∈ (stories P.last a).support) : s.a = a := by
  obtain ⟨b, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨c, rfl⟩ := mem_support_law.1 h
  rfl

theorem of_planLaw {a x} (h : x ∈ (P.planLaw a).support) : ∃ s c, s.a = a ∧ x = P.realPlan s c := by
  obtain ⟨s, hs, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 h
  exact ⟨s, c, of_stories hs, rfl⟩

variable (valid : P.Valid)
include valid

theorem Valid.assemble_update (d : Fin P.runs → P.Plan ⊕ P.View) (fixed a i)
    (plans : ∀ j, j ≠ i → j ∉ fixed → ∃ y, d j = .inl y ∧ y.Fits (a j)) (room : P.layout.Room fixed a i) (x : P.Plan) :
    P.assemble (update d i (.inl x)) = x.alone.bind fun v => P.assemble (update d i (.inr v)) := by
  refine P.assemble_update (valid.few.trans (by decide)) d i x ?_
  rintro (_ | r)
  · exact ⟨fixed, room.first, fun j ne free => (plans j ne free).imp fun _ h => ⟨h.1, .inl rfl⟩⟩
  rw [valid.same]
  refine ⟨_, room.later (!(P.last - (r + 1)).bodd), fun j ne free => ?_⟩
  replace free : j ∉ fixed ∧ a j = (P.last - (r + 1)).bodd := by simpa [layout, ne] using free
  exact (plans j ne free.1).imp fun y h => ⟨h.1, .inr (Bool.eq_false_of_ne_true fun relays => h.2 _ relays free.2.symm)⟩

theorem Valid.balanced_iff (a : Fin P.runs → Bool) : P.layout.Balanced a ↔ P.AlmostBalanced a := by
  have total := card_filter_add_card_filter_not (s := univ) fun i => a i = true
  have := valid.even
  simp only [Layout.Balanced, layout, Bool.forall_bool, AlmostBalanced, abs_le, Bool.not_eq_true, card_univ, Fintype.card_fin,
    true_and, Bool.false_eq_true, false_and, filter_false, card_empty] at total ⊢
  omega

/-- A real batch is assembled from independent plans, which settle the verdicts and Bob's string. -/
theorem Valid.batch_eq :
    (P.protocol.batch.map fun B => (B.messages, B.bobString, B.kept, fun i => B.bobString i != B.aliceString i)) =
      (uniformOn P.layout.Balanced).bind fun a => (Law.pi fun i => P.planLaw (a i)).bind fun x =>
        (P.assemble fun i => .inl (x i)).map fun m => (m, fun i => (x i).guess.getD false,
          fun i => decide ((x i).verdict ≠ .discarded), fun i => decide ((x i).verdict = .disagreeing)) := by
  rw [funext fun a => propext (valid.balanced_iff a)]
  refine Law.ext' fun φ => Law.ex_congr (uniformOn P.AlmostBalanced) fun a => ?_
  let ψ (y : Fin P.runs → P.View × Option Bool) := φ (fun i => (y i).1, fun i => (y i).2.isSome && (y i).2.getD false,
    fun i => (y i).2.isSome, fun i => ((y i).2.isSome && (y i).2.getD false) != ((y i).2.isSome && a i))
  let Ψ (s : Fin P.runs → AliceSecrets P.last × BobSecrets P.last) :=
    ((P.schedule.rounds P.degree (fun i => (s i).1.script) (fun i => (s i).2.script) P.last).bind fun state =>
      Law.pi fun i => (P.finalPhase (s i).1 (s i).2 (state i).offer.2).map fun f => (((state i).past, (state i).offer, f.1), f.2)).ex ψ
  have secrets := congrArg (fun μ => (Law.pi μ).ex Ψ) (funext fun i => stories_secrets P.last (a i))
  simp only [Law.pi_map, Law.pi_prod, ← unif_pi] at secrets
  refine Eq.trans (by simp only [Ψ, Law.pi_map]; rfl) (secrets.symm.trans ?_)
  simp only [Law.ex_map, Ψ, P.play_eq valid.rounds]
  simp only [planLaw, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr_support _ fun s hs => Law.ex_congr _ fun c => Law.ex_congr _ fun v => congrArg φ ?_
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;>
    simp only [ne_eq, Plan.verdict_discarded, Plan.verdict_disagreeing, realPlan, of_stories (Law.mem_support_pi.1 hs i)] <;>
    rcases (c i).2.2 with _ | _ | _ <;> cases a i <;> simp

/-- The runs of a batch. -/
def Valid.model : RunModel P.protocol where
  toLayout := P.layout
  View := P.View
  Plan := P.Plan
  alone := Plan.alone
  Fits := Plan.Fits
  assemble := P.assemble
  assemble_update d fixed a i plans room x _ _ := valid.assemble_update d fixed a i plans room x
  plan := P.planLaw
  plan_fits a x h r := by obtain ⟨s, c, rfl, rfl⟩ := of_planLaw h; exact (s.relays_iff r).1
  verdict := Plan.verdict
  keyBit _ x := x.guess.getD false
  keyBit_hidden i a x h hidden := by
    rw [(x.verdict_hidden.1 hidden).2]
    obtain ⟨s, c, rfl, rfl⟩ := of_planLaw h
    rfl
  ideal := P.idealLaw
  ideal_fits a x h r := by
    obtain ⟨_, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨t, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨d, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨blind, rfl⟩ := mem_support_law.1 h
    exact nofun
  batch_eq := valid.batch_eq

theorem Valid.agrees_pos : 0 < P.strategy.agrees := by linarith [valid.agrees]

theorem Valid.quiet_pos : 0 < P.quiet := by linarith [valid.quiet]

theorem Valid.hidden_eq (a : Bool) :
    valid.model.hidden a = (tales P.strategy P.last a).bind fun t => P.quietLaw.map (P.agreeingPlan t) :=
  P.planLaw_hidden valid.rounds (mul_pos valid.agrees_pos valid.quiet_pos) a

end Parameters
end EkexMemory
