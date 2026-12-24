import EvaluationWithoutOT.Learner.Process.Stages
import EvaluationWithoutOT.Learner.Process.Luck
import EvaluationWithoutOT.Learner.Crossing

/-!
# The law of a stage

A good state of the process is a `Pairing` of two logs. So every stage has the product property, and at every stage luck
is rare.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs V Msg : Type} (E : Setting Addr Req Ans Obs) (D : Dialogue (Query Req) (Answer Ans) V Msg)
  (X : Stage Addr Req Ans Obs V Msg)

def world : Law (World Addr V) := E.μ.prod D.starts

def IsGood (ω : World Addr V) : Prop := E.Good (X ω).σ.marks (X ω).log ω.1

/-- The record, whether the state is good, and the two sides. -/
def summary (ω : World Addr V) : Views (Record Msg Obs × Prop) (Side Req Ans V) := (((X ω).σ, IsGood E X ω), (X ω).side)

def stateLaw : Law (Views (Record Msg Obs × Prop) (Side Req Ans V)) := (world E D).map (summary E X)

/-- A party's items of the kind `I` that are not public. -/
def hidden (I : Log Req Ans → Set Item) (z : Record Msg Obs × Prop) (a : Side Req Ans V) : Set Item :=
  {x | x ∈ I a.log ∧ ¬E.Public z.1.marks x}

/-- In the good states, Eve cannot name a private item of the kind `I` with probability above `ε`. -/
abbrev NothingHeavy (I : Log Req Ans → Set Item) (ε : ℝ) : Prop := Light (stateLaw E D X) (·.2) (hidden E I) ε

/-- In the good states, the two sides are within `δ` of being independent given the record. -/
abbrev Independent (δ : ℝ) : Prop := Decoupled (stateLaw E D X) (·.2) δ

variable {E D X} {i m : ℕ} {ω₀ : World Addr V}

namespace Valid

theorem sights_iff (h : Valid E X i m) (O : Tables Addr) :
    (X ω₀).σ.sights = (X ω₀).σ.marks.tails.map (E.see O) ↔ E.SameSights (X ω₀).σ.marks ω₀.1 O := by
  rw [(h.agrees ω₀ alice).sights, eq_comm]
  simp [SameSights, List.mem_tails]

/-- The logs of a good state form a pairing. -/
theorem exists_pairing (h : Valid E X i m) (good₀ : IsGood E X ω₀) {ω : World Addr V} (good : IsGood E X ω)
    (same : (X ω).σ = (X ω₀).σ) : ∃ P : Pairing E (X ω₀).σ.marks ω₀.1, P.log = (X ω).log := by
  rw [IsGood, same] at good
  have occurs (p) : Occurs E (X ω₀).σ.marks ω₀.1 p ((X ω).log p) ω.1 :=
    { sights := (h.sights_iff _).1 (same ▸ (h.agrees ω p).sights)
      fits := (h.agrees ω p).fits
      before := same ▸ h.before ω p
      owns := good.owns p
      clear := good.unambiguous p
      others := fun pk a own key has => (good.separate_other p).known has ((good.owns _).owned pk a own key) }
  exact ⟨⟨(X ω).log, fun _ => ω.1, occurs, good.separate,
    (Good.unambiguous good₀ alice).mono (List.suffix_refl _) fun _ => Or.inl⟩, rfl⟩

/-- Consider the good state that takes the side of each party `p` from the world `f p`. It occurs exactly when its two
logs occur together and the parties start as in those worlds. -/
theorem summary_eq_iff (h : Valid E X i m) (f : Party → World Addr V) (same : ∀ p, (X (f p)).σ = (X ω₀).σ)
    (P : Pairing E (X ω₀).σ.marks ω₀.1) (logs : ∀ p, P.log p = (X (f p)).log p) (ω : World Addr V) :
    summary E X ω = (((X ω₀).σ, True), fun p => (X (f p)).side p) ↔
      P.Happens ω.1 ∧ ω.2 = ((f alice).2.1, (f bob).2.2) := by
  refine ⟨fun e => ?_, fun ⟨⟨sights, fits, good⟩, starts⟩ => ?_⟩
  · simp only [summary, Prod.mk.injEq, eq_iff_iff, iff_true] at e
    obtain ⟨⟨σ, good⟩, side⟩ := e
    have agrees (p) : Agrees E (X ω₀).σ p ((X (f p)).side p) ω := by simpa only [σ, side] using h.agrees ω p
    have start (p) := (agrees p).start.trans (h.agrees (f p) p).start.symm
    refine ⟨⟨(h.sights_iff _).1 (agrees alice).sights, fun p => logs p ▸ (agrees p).fits, ?_⟩,
      Prod.ext (start alice) (start bob)⟩
    rwa [IsGood, σ, show (X ω).log = P.log from funext fun p => by rw [logs, State.log, side]] at good
  · have state := h.rectangle f ω (fun p p' => (same p).trans (same p').symm) fun p =>
      ⟨Eq.trans (by rw [starts]; cases p <;> rfl) (h.agrees (f p) p).start, same p ▸ (h.sights_iff _).2 sights,
        (congrArg (E.Fits · ω.1) (logs p)).mp (fits p)⟩
    have σ := (state alice).1.trans (same _)
    refine Prod.ext (Prod.ext σ (eq_true ?_)) (funext fun p => (state p).2)
    show E.Good _ _ _
    rwa [σ, show (X ω).log = P.log from funext fun p => by rw [logs, State.log, (state p).2]]

/-- The probability of that state, together with any event `B` about the tables. -/
theorem pr_state (h : Valid E X i m) (f : Party → World Addr V) (same : ∀ p, (X (f p)).σ = (X ω₀).σ)
    (P : Pairing E (X ω₀).σ.marks ω₀.1) (logs : ∀ p, P.log p = (X (f p)).log p) (B : Tables Addr → Prop) :
    ((world E D).pr fun ω => summary E X ω = (((X ω₀).σ, True), fun p => (X (f p)).side p) ∧ B ω.1) =
      (E.μ.pr fun O => P.Happens O ∧ B O) * ((D.start alice).mass (f alice).2.1 * (D.start bob).mass (f bob).2.2) := by
  refine Eq.trans ?_ ((Law.pr_prod_and E.μ D.starts _ (· = ((f alice).2.1, (f bob).2.2))).trans
    (congrArg _ (Law.mass_prod ..)))
  exact Law.pr_congr _ fun ω => (and_congr_left' (h.summary_eq_iff f same P logs ω)).trans and_right_comm

/-- The probability of Alice's side from `ω` together with Bob's from `ω'`. -/
theorem mass_cross (h : Valid E X i m) {ω ω' : World Addr V} (good : IsGood E X ω) (same : (X ω).σ = (X ω₀).σ)
    (same' : (X ω').σ = (X ω₀).σ) (P : Pairing E (X ω₀).σ.marks ω₀.1) (hers : P.log alice = (X ω).log alice)
    (his : P.log bob = (X ω').log bob) :
    (stateLaw E D X).mass (cross (summary E X ω) (summary E X ω')) =
      E.μ.pr P.Happens * ((D.start alice).mass ω.2.1 * (D.start bob).mass ω'.2.2) := by
  have state := h.pr_state (D := D) (cond · ω' ω) (Bool.forall_bool.2 ⟨same, same'⟩) P
    (Bool.forall_bool.2 ⟨hers, his⟩) fun _ => True
  rw [show cross (summary E X ω) (summary E X ω') = (((X ω₀).σ, True), fun p => (X (cond p ω' ω)).side p) from
    Prod.ext (Prod.ext same (eq_true good)) (funext (Bool.forall_bool.2 ⟨rfl, rfl⟩))]
  simpa only [stateLaw, Law.mass_map, and_true, Bool.cond_true, Bool.cond_false] using state

/-- **Every stage has the product property.** -/
theorem productProperty (h : Valid E X i m) : ProductProperty (stateLaw E D X) (·.2) (hidden E E.fine) := by
  rintro x hx y hy same good ⟨apart, apart'⟩
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hx
  obtain ⟨ω', -, rfl⟩ := Law.mem_support_map.1 hy
  have σ : (X ω').σ = (X ω).σ := (congrArg Prod.fst same).symm
  have good' : IsGood E X ω' := (congrArg Prod.snd same).mp good
  -- The two states are pairings, and so are the two crossed states.
  obtain ⟨P, logs⟩ := h.exists_pairing good good rfl
  obtain ⟨P', logs'⟩ := h.exists_pairing good good' σ
  have separate : E.Separate (X ω).σ.marks (P.log alice) (P'.log bob) := by
    rw [logs, logs']
    exact fun x a b => by_contra fun no => apart x ⟨a, no⟩ ⟨b, no⟩
  have separate' : E.Separate (X ω).σ.marks (P'.log alice) (P.log bob) := by
    rw [logs, logs', ← σ]
    exact fun x a b => by_contra fun no => apart' x ⟨a, no⟩ ⟨b, no⟩
  conv_lhs => rw [← cross_self (summary E X ω), ← cross_self (summary E X ω')]
  rw [h.mass_cross (ω := ω) good rfl rfl P (congrFun logs _) (congrFun logs _),
    h.mass_cross good' σ σ P' (congrFun logs' _) (congrFun logs' _),
    h.mass_cross (ω := ω) good rfl σ (P.cross P' separate) (congrFun logs _) (congrFun logs' _),
    h.mass_cross good' σ rfl (P'.cross P separate') (congrFun logs' _) (congrFun logs _),
    mul_mul_mul_comm, P.pr_happens_cross P' (h.small ω) separate separate']
  ring

/-- **With no heavy fine item, the views are nearly independent.** -/
theorem independent (h : Valid E X i m) {ε : ℝ} (light : NothingHeavy E D X E.fine ε) :
    Independent E D X (2 * (E.N * ε)) := by
  refine h.productProperty.decoupled (fun x hx p => ?_) light
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hx
  exact (h.few modest_fine ω p).mono (fun _ => And.left) le_rfl

/-- **Luck is rare,** however the item is chosen from the state. -/
theorem pr_lucky_le (h : Valid E X i m) (room : E.Room m) (item : State Req Ans Obs V Msg → Item)
    (small : ∀ st, (item st).Small E.s E.t) :
    ((world E D).pr fun ω => IsGood E X ω ∧ E.Lucky (X ω).σ.marks (X ω).log ω.1 (item (X ω))) ≤ E.luck := by
  -- We condition on the state.
  refine pr_le_of_fibers _ (summary E X) (by unfold luck; positivity) fun ω ⟨good, _⟩ => ?_
  obtain ⟨P, logs⟩ := h.exists_pairing good good rfl
  have state := h.pr_state (D := D) (fun _ => ω) (fun _ => rfl) P (congrFun logs)
  rw [show (((X ω).σ, True), fun p => (X ω).side p) = summary E X ω from
    Prod.ext (Prod.ext rfl (eq_true good).symm) rfl] at state
  have total := state fun _ => True
  simp only [and_true] at total
  have rare := P.pr_lucky_le (h.small ω) (fun p => logs ▸ h.few modest_coarse ω p) (room.mono (h.marks ω)) (small (X ω))
  rw [total, ← mul_assoc]
  refine le_trans (Law.pr_mono _ fun ω' ⟨same, _, lucky⟩ => ⟨same, ?_⟩)
    ((state fun O => E.Lucky (X ω).σ.marks P.log O (item (X ω))).trans_le
      (mul_le_mul_of_nonneg_right rare (mul_nonneg (Law.mass_nonneg ..) (Law.mass_nonneg ..))))
  rw [logs]
  rwa [show X ω' = X ω from congrArg (fun x => State.mk x.1.1 x.2) same] at lucky

end Valid
end EvaluationWithoutOT.Process
