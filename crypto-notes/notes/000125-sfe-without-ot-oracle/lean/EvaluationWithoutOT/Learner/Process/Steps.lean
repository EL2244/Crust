import EvaluationWithoutOT.Learner.Process.Laws
import EvaluationWithoutOT.Learner.Process.Clean

/-!
# Each step rarely fails (Lemmas 7.6 and 9.2)

The process *fails* when its state is not clean or is not that of the real execution. We bound by how much one step can
raise the probability of failure, when nothing is heavy.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs V Msg : Type} (E : Setting Addr Req Ans Obs) (D : Dialogue (Query Req) (Answer Ans) V Msg)
  (X : Stage Addr Req Ans Obs V Msg)

/-- The state is clean, and is that of the real execution after `i` moves. -/
structure OnTrack (i : ℕ) (ω : World Addr V) : Prop where
  clean : Clean E (X ω).σ.marks (X ω).log ω.1
  real : D.run (oracle E.S ω.1) ω.2 i = ⟨(X ω).σ.messages, fun p => ((X ω).side p).memory, asked (X ω).log⟩

def failure (i : ℕ) : ℝ := (world E D).pr fun ω => ¬OnTrack E D X i ω

variable {E D X} {X' : Stage Addr Req Ans Obs V Msg} {i i' m : ℕ} {δ : ℝ}

theorem Valid.isGood (h : Valid E X i m) {ω : World Addr V} (track : OnTrack E D X i ω) : IsGood E X ω :=
  track.clean.good (h.before ω) (h.small ω)

theorem pr_collision_le : ((world E D).pr fun ω => ¬∀ κ ≤ E.s, CollisionFree E.S ω.1 κ) ≤ E.luck := by
  rw [world, Law.pr_prod']
  exact Law.ex_le_const _ fun _ => E.pr_collision_le

theorem failure_start : failure E D (start E) 0 ≤ E.luck :=
  le_trans (Law.pr_mono_support _ fun _ mem failed free => failed ⟨.start (Law.mem_support_prod.1 mem).1 free, rfl⟩)
    pr_collision_le

/-- The union bound for a step that can fail in three ways. -/
theorem failure_le {A B C : World Addr V → Prop} {a b c : ℝ} (ha : (world E D).pr A ≤ a) (hb : (world E D).pr B ≤ b)
    (hc : (world E D).pr C ≤ c) (h : ∀ ω, OnTrack E D X i ω → ¬A ω → ¬B ω → ¬C ω → OnTrack E D X' i' ω) :
    failure E D X' i' ≤ failure E D X i + (a + b + c) := by
  refine le_trans (Law.pr_le_add _ fun ω failed => ?_) (add_le_add le_rfl
    ((Law.pr_or_le ..).trans (add_le_add ((Law.pr_or_le ..).trans (add_le_add ha hb)) hc)))
  by_contra! ⟨track, ⟨noA, noB⟩, noC⟩
  exact failed (h ω track noA noB noC)

/-! ## A move -/

/-- A query may meet a private fine item of the other party (event 1) or a coarse one (event 4), or it may be lucky. -/
theorem failure_move (h : Valid E X i m) (room : E.Room m) (allowed : ∀ l v, E.Allowed (D.ask l v))
    (independent : Independent E D X δ) {ε θ : ℝ} (fine : NothingHeavy E D X E.fine ε)
    (coarse : NothingHeavy E D X E.coarse θ) :
    failure E D (move E D (D.mover i) X) (i + 1) ≤
      failure E D X i + ((E.perQuery * ε + δ) + (E.perQuery * θ + δ) + E.luck) := by
  have hitFine := independent.pr_hit_le fine (fun z a => few_fineOf (allowed z.1.messages a.memory).small) (D.mover i)
  have hitCoarse :=
    independent.pr_hit_le coarse (fun z a => few_touches (allowed z.1.messages a.memory).small) (D.mover i)
  rw [stateLaw, Law.pr_map] at hitFine hitCoarse
  have lucky := h.pr_lucky_le (D := D) room (fun st => E.target (D.ask st.σ.messages (st.side (D.mover i)).memory))
    fun _ => target_small (allowed _ _).small
  refine failure_le hitFine hitCoarse lucky fun ω track noFine noCoarse unlucky => ?_
  -- Otherwise the pretended answer is true, and the state stays clean.
  have good := h.isGood track
  have missed (x a b) : E.Public (X ω).σ.marks x := by_contra fun no => noCoarse ⟨good, x, a, b, no⟩
  have truthful : (nextEntry E D (X ω).σ ((X ω).side (D.mover i)) ω.1).answer = _ :=
    answer_eq (log := (X ω).log) (fun p => (h.agrees ω p).fits) (allowed _ _) (not_and.1 unlucky good) missed
  refine ⟨track.clean.move mem_log_move truthful (fun x a b => by_contra fun no => noFine ⟨good, x, a, b, no⟩) missed,
    ?_⟩
  have length := D.length_messages (oracle E.S ω.1) ω.2 i
  rw [track.real] at length
  simp only [Dialogue.run, track.real, Dialogue.move, length, Dialogue.State.mk.injEq]
  refine ⟨by simp only [move, Side.add, truthful], funext fun p => ?_, funext fun p => ?_⟩ <;>
    by_cases e : p = D.mover i <;> simp [asked, State.log, move, Side.add, truthful, e]
  rfl

/-! ## A mark -/

/-- A mark that assigns no owners is harmless. -/
theorem failure_mark_fine (h : Valid E X i m) {rule : Record Msg Obs → Mark} (fine : ∀ σ pk, ¬(rule σ).item.Names pk) :
    failure E D (mark E X rule) i ≤ failure E D X i := by
  have names {M log O x} : E.Lucky M log O x → ∃ pk, x.Names pk
    | .stray names _ => ⟨_, names⟩
    | .guessed (H := H) _ _ => ⟨H.key false, rfl⟩
  exact Law.pr_mono _ fun ω => mt fun track => ⟨track.clean.mark (fun p => (h.agrees ω p).fits)
    (fun lucky => (names lucky).elim (fine _)) fun pk names => absurd names (fine _ _), track.real⟩

/-- **Event 6.** The owner of a public key is the party that is likelier to hold its secret key. The other party rarely
holds one, since the views are nearly independent and both holding one would be a collision. -/
theorem exists_owner (h : Valid E X i m) (independent : Independent E D X δ) {γ : ℝ} (nonneg : 0 ≤ γ)
    (root : E.luck + δ ≤ γ ^ 2) {item : Record Msg Obs → Item} (small : ∀ σ, (item σ).Small E.s E.t) (j : Role) :
    ∃ owner : Record Msg Obs → Party, ((world E D).pr fun ω => IsGood E X ω ∧
      ∃ pk, (item (X ω).σ).Names pk ∧ pk.role = j ∧ Holds E (X ω).σ.marks ((X ω).log !owner (X ω).σ) pk) ≤ γ := by
  obtain ⟨owner, bound⟩ := independent.exists_owner fun z a =>
    ∃ pk, (item z.1).Names pk ∧ pk.role = j ∧ Holds E z.1.marks a.log pk
  simp only [stateLaw, Law.pr_map, summary] at bound
  refine ⟨fun σ => owner (σ, True), le_trans (Law.pr_mono _ fun ω e => ⟨e.1, by rw [eq_true e.1]; exact e.2⟩)
    (le_of_pow_le_pow_left₀ two_ne_zero nonneg
      (bound.trans (le_trans (add_le_add (le_trans (Law.pr_mono _ ?_) pr_collision_le) le_rfl) root)))⟩
  rintro ω ⟨good, both⟩ free
  obtain ⟨pk, names, role, holds⟩ := both alice
  obtain ⟨pk', names', role', holds'⟩ := both bob
  obtain rfl := eq_of_names names names' (role.trans role'.symm)
  obtain ⟨a, key, has, hidden⟩ := (holds_iff (h.agrees ω _).fits).1 holds
  obtain ⟨b, key', has', -⟩ := (holds_iff (h.agrees ω _).fits).1 holds'
  obtain rfl := free _ (small_of_names (small _) names) pk.role pk.val a b key key'
  exact hidden ((Good.separate good).known has has')

/-- Any mark is harmless, unless it gets one of its two owners wrong or is lucky. -/
theorem failure_mark (h : Valid E X i m) (room : E.Room m) (independent : Independent E D X δ) {γ : ℝ} (nonneg : 0 ≤ γ)
    (root : E.luck + δ ≤ γ ^ 2) {item : Record Msg Obs → Item} (small : ∀ σ, (item σ).Small E.s E.t) :
    ∃ owner : Record Msg Obs → Role → Party,
      failure E D (mark E X fun σ => ⟨item σ, owner σ⟩) i ≤ failure E D X i + (γ + γ + E.luck) := by
  choose owner rare using exists_owner h independent nonneg root small
  refine ⟨fun σ j => owner j σ, failure_le (rare false) (rare true) (h.pr_lucky_le room (item ·.σ) fun _ => small _)
    fun ω track first second unlucky => ?_⟩
  have good := h.isGood track
  refine ⟨track.clean.mark (fun p => (h.agrees ω p).fits) (not_and.1 unlucky good) ?_, track.real⟩
  rintro ⟨κ, _ | _, v⟩ names holds
  exacts [first ⟨good, _, names, rfl, holds⟩, second ⟨good, _, names, rfl, holds⟩]

end EvaluationWithoutOT.Process
